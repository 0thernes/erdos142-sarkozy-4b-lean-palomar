module

public import Sarkozy.OddOrderFast
public import Sarkozy.OddEndpointCheck
public import Sarkozy.OddKernelSort

@[expose] public section
set_option backward.privateInPublic true

/-!
# Kernel checkers for the (19,23) linear-hull overlap outer schedule

This module extends the compressed odd order framework without modifying the
existing `(5,43)` order modules. It provides:
1. `strictPredecessors` / `fastStrictTargetCheck`: verifies every `diff19` edge
   (where the two base-19 low words differ) has `start k + width k ≤ start l`.
2. `FiberTree` + `primeLow23Fast`: verifies every intra-fiber `same19` edge
   satisfies both overlap inequalities
   `200 * start k + 187 * width k ≤ 200 * start l` and
   `200 * (start k + width k) ≤ 200 * start l + 11 * width l`.
3. `env19` checker + `primeLow19Fast`: verifies the global base-19 linear hull
   `2200 * (start k + width k) ≤ 2057 * D + 2600 * start l` across all
   `PrimeLowRelated 19 3` pairs using active boundary lists (`hiWords19 × loWords19`).
4. `adjacentLT` + `nodup_of_sort_adjacentLT`: fast Boolean proof of pairwise
   distinctness of packed low points.
-/

namespace Sarkozy.OddOrder

/-! ## Strict-different predecessor masks for coordinate 0 (`diff19`) -/

/-- Like `predecessors`, except equal low words (`e = 0` after all digits match)
contribute `0` rather than `G pre`. -/
def strictPredecessors (G : List ℤ → ℕ) (p : ℕ) : ℕ → ℤ → List ℤ → ℕ
  | 0, _, _ => 0
  | e + 1, b, pre =>
      maskUnion ((List.range p).map fun z =>
        if candidate p b z = b % (p : ℤ) then 0
        else G (pre ++ [candidate p b z])) |||
      strictPredecessors G p e (b / (p : ℤ)) (pre ++ [b % (p : ℤ)])

/-- Soundness of `strictPredecessors` for any two distinct canonical low words
`a ≠ b` in `[0, p^e)`. -/
theorem strictPredecessors_sound (G : List ℤ → ℕ) (p e : ℕ) (a b : ℤ)
    (pre : List ℤ) (i : ℕ) (hp : 0 < p)
    (ha : 0 ≤ a ∧ a < (p : ℤ) ^ e) (hb : 0 ≤ b ∧ b < (p : ℤ) ^ e)
    (hne : a ≠ b)
    (hc : sourceCovered G p e a pre i = true)
    (hr : PrimeLowFinite p e a b) :
    (strictPredecessors G p e b pre).testBit i = true := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  induction e generalizing a b pre with
  | zero =>
      simp only [pow_zero] at ha hb
      omega
  | succ e ih =>
      have hs := Bool.and_eq_true_iff.mp hc
      rw [strictPredecessors, Nat.testBit_or, Bool.or_eq_true]
      by_cases hab : a % (p : ℤ) = b % (p : ℤ)
      · right
        have hdiv_ne : a / (p : ℤ) ≠ b / (p : ℤ) := by
          intro heq
          exact hne (Int.ext_ediv_emod heq hab)
        have ht : PrimeLowFinite p e (a / (p : ℤ)) (b / (p : ℤ)) := by
          simpa only [PrimeLowFinite, if_pos hab] using hr
        apply ih (a / (p : ℤ)) (b / (p : ℤ)) (pre ++ [b % (p : ℤ)])
          (odd_tail_canonical (p : ℤ) a e hpz ha)
          (odd_tail_canonical (p : ℤ) b e hpz hb)
          hdiv_ne ?_ ht
        simpa only [hab] using hs.2
      · left
        have ht : FiniteSquareResidue p (b % (p : ℤ) - a % (p : ℤ)) := by
          simpa only [PrimeLowFinite, if_neg hab] using hr
        obtain ⟨z, hz⟩ := ht
        have hz' := candidate_eq_of_square p a b z.val hz
        have hne_cand : candidate p b z.val ≠ b % (p : ℤ) := by simpa only [hz'] using hab
        apply (testBit_maskUnion _ _).mpr
        refine ⟨G (pre ++ [candidate p b z.val]), ?_, ?_⟩
        · apply List.mem_map.mpr
          refine ⟨z.val, List.mem_range.mpr z.isLt, ?_⟩
          simp only [if_neg hne_cand]
        · simpa only [hz'] using hs.1

/-- Materialized-digit version of `strictPredecessors` for fast kernel reduction. -/
def fastStrictPredecessors (G : List ℤ → ℕ) (p : ℕ) : ℕ → ℤ → List ℤ → ℕ
  | 0, _, _ => 0
  | e + 1, b, pre =>
      withInt (b % (p : ℤ)) fun digit =>
        maskUnion ((List.range p).map fun z =>
          if candidate p digit z = digit then 0
          else G (pre ++ [candidate p digit z])) |||
        fastStrictPredecessors G p e (b / (p : ℤ)) (pre ++ [digit])

theorem fastStrictPredecessors_eq (G : List ℤ → ℕ) (p e : ℕ) (b : ℤ) (pre : List ℤ) :
    fastStrictPredecessors G p e b pre = strictPredecessors G p e b pre := by
  induction e generalizing b pre with
  | zero => rfl
  | succ e ih =>
      have hcand (z : ℕ) : candidate p (b % (p : ℤ)) z = candidate p b z := by
        unfold candidate
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      simp only [fastStrictPredecessors, withInt_eq, strictPredecessors, ih, hcand]

def strictTargetCheck (n p0 p1 e0 e1 : ℕ) (G0 G1 : List ℤ → ℕ) (E : MaskTree)
    (i : ℕ) (r : Entry) : Bool :=
  decide (r.2 ≤ n) &&
    ((decide (r.2 = 0) || decide (E.lookup (r.2 - 1) ≤ entryStart r)) &&
      belowOrSelf (strictPredecessors G0 p0 e0 (entryPoint r 0) [] &&&
        predecessors G1 p1 e1 (entryPoint r 1) []) r.2 i)

def fastStrictTargetCheck (n p0 p1 e0 e1 : ℕ) (G0 G1 : List ℤ → ℕ) (E : MaskTree)
    (i : ℕ) (r : Entry) : Bool :=
  decide (r.2 ≤ n) &&
    ((decide (r.2 = 0) || decide (E.lookup (r.2 - 1) ≤ entryStart r)) &&
      belowOrSelf (fastStrictPredecessors G0 p0 e0 (entryPoint r 0) [] &&&
        fastPredecessors G1 p1 e1 (entryPoint r 1) []) r.2 i)

theorem fastStrictTargetCheck_eq (n p0 p1 e0 e1 : ℕ) (G0 G1 : List ℤ → ℕ) (E : MaskTree) :
    fastStrictTargetCheck n p0 p1 e0 e1 G0 G1 E =
      strictTargetCheck n p0 p1 e0 e1 G0 G1 E := by
  funext i r
  simp only [fastStrictTargetCheck, strictTargetCheck, fastStrictPredecessors_eq,
    fastPredecessors_eq]

/-- Successful `strictTargetCheck` implies every semantic square edge whose
coordinate-0 low words differ (`point k 0 ≠ point l 0`) satisfies
`entryEnd k ≤ entryStart l`. -/
theorem interval_diff0_order_of_checked_rows
    (p0 p1 e0 e1 : ℕ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (rows : List Entry) (G0 G1 : List ℤ → ℕ) (E : MaskTree)
    (hbounds0 : ∀ k : Fin rows.length,
      0 ≤ entryPoint (rows.get k) 0 ∧ entryPoint (rows.get k) 0 < (p0 : ℤ) ^ e0)
    (hsource : allIndexed (sourceCheck p0 p1 e0 e1 G0 G1 E) 0 rows = true)
    (htarget : allIndexed (strictTargetCheck rows.length p0 p1 e0 e1 G0 G1 E) 0 rows = true)
    (hsorted : (rows.map entryEnd).IsChain (· ≤ ·)) :
    ∀ k l : Fin rows.length,
      entryPoint (rows.get k) 0 ≠ entryPoint (rows.get l) 0 →
      (∀ c : Fin 2, PrimeLowRelated (![p0, p1] c) (![e0, e1] c)
        (entryPoint (rows.get k) c) (entryPoint (rows.get l) c)) →
      entryEnd (rows.get k) ≤ entryStart (rows.get l) := by
  have hs (k : Fin rows.length) :
      sourceCovered G0 p0 e0 (entryPoint (rows.get k) 0) [] k.val = true ∧
      sourceCovered G1 p1 e1 (entryPoint (rows.get k) 1) [] k.val = true ∧
      E.lookup k.val = entryEnd (rows.get k) := by
    have h := allIndexed_sound _ 0 rows hsource k.val k.isLt
    simpa only [Nat.zero_add, List.get_eq_getElem, sourceCheck, Bool.and_eq_true,
      decide_eq_true_eq] using h
  have ht (k : Fin rows.length) :
      (rows.get k).2 ≤ rows.length ∧
      ((rows.get k).2 = 0 ∨ E.lookup ((rows.get k).2 - 1) ≤ entryStart (rows.get k)) ∧
      belowOrSelf (strictPredecessors G0 p0 e0 (entryPoint (rows.get k) 0) [] &&&
        predecessors G1 p1 e1 (entryPoint (rows.get k) 1) []) (rows.get k).2 k.val = true := by
    have h := allIndexed_sound _ 0 rows htarget k.val k.isLt
    simpa only [Nat.zero_add, List.get_eq_getElem, strictTargetCheck, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] using h
  have hm : Monotone (fun k : Fin rows.length => entryEnd (rows.get k)) := by
    apply monotone_iff_forall_lt.mpr
    intro a b hab
    have hp := List.isChain_iff_pairwise.mp hsorted
    have hlt := List.pairwise_iff_getElem.mp hp a.val b.val
      (by simpa using a.isLt) (by simpa using b.isLt) hab
    simpa using hlt
  intro k l hne0 hrel
  have hne : k ≠ l := fun h => hne0 (by rw [h])
  have hbit0 := strictPredecessors_sound G0 p0 e0
    (entryPoint (rows.get k) 0) (entryPoint (rows.get l) 0) [] k.val hp0
    (hbounds0 k) (hbounds0 l) hne0 (hs k).1
    ((primeLowFinite_iff p0 hp0 e0 _ _).mpr (hrel 0))
  have hbit1 := predecessors_sound G1 p1 e1
    (entryPoint (rows.get k) 1) (entryPoint (rows.get l) 1) [] k.val (hs k).2.1
    ((primeLowFinite_iff p1 hp1 e1 _ _).mpr (hrel 1))
  have hboth : (strictPredecessors G0 p0 e0 (entryPoint (rows.get l) 0) [] &&&
      predecessors G1 p1 e1 (entryPoint (rows.get l) 1) []).testBit k.val = true := by
    simp only [Nat.testBit_and, hbit0, hbit1, Bool.true_and]
  have hlt : k.val < (rows.get l).2 := by
    rcases belowOrSelf_sound _ _ _ _ (ht l).2.2 hboth with h | h
    · exact h
    · exact False.elim (hne (Fin.ext h))
  have hcut_le : (rows.get l).2 ≤ rows.length := (ht l).1
  have hne_zero : (rows.get l).2 ≠ 0 := by omega
  let prev : Fin rows.length := ⟨(rows.get l).2 - 1, by omega⟩
  have hk_le : k ≤ prev := by
    change k.val ≤ (rows.get l).2 - 1
    omega
  have hend_le : entryEnd (rows.get k) ≤ entryEnd (rows.get prev) := hm hk_le
  have heq : E.lookup ((rows.get l).2 - 1) = entryEnd (rows.get prev) := (hs prev).2.2
  have hcut_ok : E.lookup ((rows.get l).2 - 1) ≤ entryStart (rows.get l) :=
    (ht l).2.1.resolve_left hne_zero
  omega

/-! ## Fast Boolean `PrimeLowRelated` reflection for primes 19 and 23 -/

/-- Exact quadratic-residue test mod `p` using a finite loop. -/
def isQR (p r : ℕ) : Bool :=
  (List.range p).any (fun z => decide ((z * z) % p = r % p))

theorem isQR_of_finiteSquareResidue (p : ℕ) (hp : 0 < p) (a b : ℕ) (ha : a < p)
    (h : FiniteSquareResidue p ((b : ℤ) - (a : ℤ))) :
    isQR p ((b + p - a) % p) = true := by
  obtain ⟨z, hz⟩ := h
  rw [isQR, List.any_eq_true]
  refine ⟨z.val, List.mem_range.mpr z.isLt, decide_eq_true ?_⟩
  have hcast : ((b + p - a : ℕ) : ℤ) = (b : ℤ) + (p : ℤ) - (a : ℤ) := by omega
  have hd : (p : ℤ) ∣ (((z.val * z.val : ℕ) : ℤ) - ((b + p - a : ℕ) : ℤ)) := by
    obtain ⟨k, hk⟩ := hz
    refine ⟨-k - 1, ?_⟩
    rw [hcast]
    push_cast
    nlinarith [hk]
  have h1 : (((z.val * z.val : ℕ) : ℤ)) % (p : ℤ) = (((b + p - a : ℕ) : ℤ)) % (p : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
  have h2 : (((z.val * z.val) % p : ℕ) : ℤ) = ((((b + p - a) % p : ℕ) : ℤ)) := by
    simpa only [Int.natCast_emod] using h1
  have h3 : (z.val * z.val) % p = (b + p - a) % p := by exact_mod_cast h2
  rw [h3, Nat.mod_mod]

/-- Generic Boolean checker for `PrimeLowRelated p e a b` on natural numbers. -/
def primeLowBool (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | e + 1, a, b =>
      if (a % p == b % p) then primeLowBool p e (a / p) (b / p)
      else isQR p ((b % p + p - a % p) % p)

theorem primeLowBool_of_related (p : ℕ) (hp : 0 < p) (e a b : ℕ)
    (h : PrimeLowRelated (p : ℤ) e (a : ℤ) (b : ℤ)) :
    primeLowBool p e a b = true := by
  have hf := (primeLowFinite_iff p hp e (a : ℤ) (b : ℤ)).mpr h
  clear h
  induction e generalizing a b with
  | zero => rfl
  | succ e ih =>
      unfold primeLowBool
      have hmoda : (a : ℤ) % (p : ℤ) = ((a % p : ℕ) : ℤ) := (Int.natCast_emod a p).symm
      have hmodb : (b : ℤ) % (p : ℤ) = ((b % p : ℕ) : ℤ) := (Int.natCast_emod b p).symm
      have hdiva : (a : ℤ) / (p : ℤ) = ((a / p : ℕ) : ℤ) := (Int.natCast_ediv a p).symm
      have hdivb : (b : ℤ) / (p : ℤ) = ((b / p : ℕ) : ℤ) := (Int.natCast_ediv b p).symm
      by_cases hab : a % p = b % p
      · have habz : ((a % p : ℕ) : ℤ) = ((b % p : ℕ) : ℤ) := by exact_mod_cast hab
        simp only [PrimeLowFinite, hmoda, hmodb, habz, ↓reduceIte, hdiva, hdivb] at hf
        simp only [beq_iff_eq, hab, ↓reduceIte]
        exact ih (a / p) (b / p) hf
      · have habz : ((a % p : ℕ) : ℤ) ≠ ((b % p : ℕ) : ℤ) := by exact_mod_cast hab
        simp only [PrimeLowFinite, hmoda, hmodb, habz, ↓reduceIte] at hf
        simp only [beq_iff_eq, hab, ↓reduceIte]
        exact isQR_of_finiteSquareResidue p hp (a % p) (b % p) (Nat.mod_lt a hp) hf

/-- O(1) bitmask quadratic-residue test mod 19 (squares: 0,1,4,5,6,7,9,11,16,17). -/
def isQR19Fast (r : ℕ) : Bool := (0x30af3 : ℕ).testBit (r % 19)

/-- O(1) bitmask quadratic-residue test mod 23 (squares: 0,1,2,3,4,6,8,9,12,13,16,18). -/
def isQR23Fast (r : ℕ) : Bool := (0x5335f : ℕ).testBit (r % 23)

theorem isQR19Fast_eq (r : ℕ) : isQR19Fast r = isQR 19 r := by
  have hfin : ∀ x : Fin 19, (0x30af3 : ℕ).testBit x.val = isQR 19 x.val := by decide
  have h := hfin ⟨r % 19, Nat.mod_lt r (by decide)⟩
  simpa only [isQR19Fast, isQR, Nat.mod_mod] using h

theorem isQR23Fast_eq (r : ℕ) : isQR23Fast r = isQR 23 r := by
  have hfin : ∀ x : Fin 23, (0x5335f : ℕ).testBit x.val = isQR 23 x.val := by decide
  have h := hfin ⟨r % 23, Nat.mod_lt r (by decide)⟩
  simpa only [isQR23Fast, isQR, Nat.mod_mod] using h

/-- O(1) Boolean check for `PrimeLowRelated 23 2`. -/
def primeLow23Fast (a b : ℕ) : Bool :=
  if (a % 23 == b % 23) then
    if ((a / 23) % 23 == (b / 23) % 23) then true
    else isQR23Fast (((b / 23) % 23 + 23 - (a / 23) % 23) % 23)
  else isQR23Fast ((b % 23 + 23 - a % 23) % 23)

theorem primeLow23Fast_eq (a b : ℕ) : primeLow23Fast a b = primeLowBool 23 2 a b := by
  simp only [primeLow23Fast, primeLowBool, isQR23Fast_eq]

theorem primeLow23Fast_of_related (a b : ℕ)
    (h : PrimeLowRelated 23 2 (a : ℤ) (b : ℤ)) : primeLow23Fast a b = true := by
  rw [primeLow23Fast_eq]
  exact primeLowBool_of_related 23 (by decide) 2 a b h

/-- O(1) Boolean check for `PrimeLowRelated 19 3`. -/
def primeLow19Fast (a b : ℕ) : Bool :=
  if (a % 19 == b % 19) then
    if ((a / 19) % 19 == (b / 19) % 19) then
      if ((a / 19 / 19) % 19 == (b / 19 / 19) % 19) then true
      else isQR19Fast (((b / 19 / 19) % 19 + 19 - (a / 19 / 19) % 19) % 19)
    else isQR19Fast (((b / 19) % 19 + 19 - (a / 19) % 19) % 19)
  else isQR19Fast ((b % 19 + 19 - a % 19) % 19)

theorem primeLow19Fast_eq (a b : ℕ) : primeLow19Fast a b = primeLowBool 19 3 a b := by
  simp only [primeLow19Fast, primeLowBool, isQR19Fast_eq]

theorem primeLow19Fast_of_related (a b : ℕ)
    (h : PrimeLowRelated 19 3 (a : ℤ) (b : ℤ)) : primeLow19Fast a b = true := by
  rw [primeLow19Fast_eq]
  exact primeLowBool_of_related 19 (by decide) 3 a b h

/-! ## Intra-fiber `same19` overlap verification via `FiberTree` -/

/-- Balanced lookup tree mapping each `low19` word to the list of
`(low23, start, width)` triples in its fiber. -/
inductive FiberTree where
  | empty
  | node (left : FiberTree) (key : ℕ) (vals : List (ℕ × ℕ × ℕ)) (right : FiberTree)

def FiberTree.lookup : FiberTree → ℕ → List (ℕ × ℕ × ℕ)
  | .empty, _ => []
  | .node left key vals right, q =>
      if q < key then left.lookup q
      else if key < q then right.lookup q else vals

def same19PairValid (x y : ℕ × ℕ × ℕ) : Bool :=
  if x.1 == y.1 then true
  else !primeLow23Fast x.1 y.1 ||
    (decide (200 * x.2.1 + 187 * x.2.2 ≤ 200 * y.2.1) &&
     decide (200 * (x.2.1 + x.2.2) ≤ 200 * y.2.1 + 11 * y.2.2))

def fiberListValid (vals : List (ℕ × ℕ × ℕ)) : Bool :=
  vals.all (fun x => vals.all (fun y => same19PairValid x y))

def FiberTree.allValid : FiberTree → Bool
  | .empty => true
  | .node left _ vals right => fiberListValid vals && left.allValid && right.allValid

theorem FiberTree.lookup_valid (t : FiberTree) (ht : t.allValid = true) (q : ℕ) :
    fiberListValid (t.lookup q) = true := by
  induction t with
  | empty => rfl
  | node left key vals right ihl ihr =>
      simp only [FiberTree.allValid, Bool.and_eq_true] at ht
      simp only [FiberTree.lookup]
      split_ifs
      · exact ihl ht.1.2
      · exact ihr ht.2
      · exact ht.1.1

theorem same19_of_fiber_checks
    (rows : List Entry) (ft : FiberTree)
    (hcov : rows.all (fun r =>
      (ft.lookup r.1.1.1).contains (r.1.1.2, r.1.2.1, r.1.2.2)) = true)
    (hvalid : ft.allValid = true)
    (k l : Fin rows.length)
    (h19 : (rows.get k).1.1.1 = (rows.get l).1.1.1)
    (h23ne : (rows.get k).1.1.2 ≠ (rows.get l).1.1.2)
    (hrel23 : PrimeLowRelated 23 2 ((rows.get k).1.1.2 : ℤ) ((rows.get l).1.1.2 : ℤ)) :
    200 * (rows.get k).1.2.1 + 187 * (rows.get k).1.2.2 ≤ 200 * (rows.get l).1.2.1 ∧
    200 * ((rows.get k).1.2.1 + (rows.get k).1.2.2) ≤
      200 * (rows.get l).1.2.1 + 11 * (rows.get l).1.2.2 := by
  let rk := rows.get k
  let rl := rows.get l
  let xk : ℕ × ℕ × ℕ := (rk.1.1.2, rk.1.2.1, rk.1.2.2)
  let xl : ℕ × ℕ × ℕ := (rl.1.1.2, rl.1.2.1, rl.1.2.2)
  have hmemk : xk ∈ ft.lookup rk.1.1.1 := by
    have h := List.all_eq_true.mp hcov rk (List.get_mem _ _)
    exact List.contains_iff_mem.mp h
  have hmeml : xl ∈ ft.lookup rk.1.1.1 := by
    have h := List.all_eq_true.mp hcov rl (List.get_mem _ _)
    rw [h19]
    exact List.contains_iff_mem.mp h
  have hfv := FiberTree.lookup_valid ft hvalid rk.1.1.1
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp hfv xk hmemk) xl hmeml
  have hqr := primeLow23Fast_of_related rk.1.1.2 rl.1.1.2 hrel23
  have hne_beq : (xk.1 == xl.1) = false := beq_false_of_ne h23ne
  simp only [same19PairValid, hne_beq, Bool.false_eq_true, ↓reduceIte,
    xk, xl, hqr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpair
  exact hpair

/-! ## Global base-19 linear-hull envelope verification (`henv19`) -/

def envRowCheck (D : ℕ) (minStart maxEnd : MaskTree) (hiWords loWords : List ℕ)
    (r : Entry) : Bool :=
  let k := r.1.1.1
  let s := r.1.2.1
  let e := r.1.2.1 + r.1.2.2
  decide (minStart.lookup k ≤ s) &&
  decide (e ≤ maxEnd.lookup k) &&
  (decide (200 * e ≤ 187 * D) || hiWords.contains k) &&
  (decide (11 * D ≤ 200 * s) || loWords.contains k)

def envPairsCheck (D : ℕ) (minStart maxEnd : MaskTree) (hiWords loWords : List ℕ) : Bool :=
  hiWords.all (fun k1 =>
    loWords.all (fun k2 =>
      !primeLow19Fast k1 k2 ||
        decide (2200 * maxEnd.lookup k1 ≤ 2057 * D + 2600 * minStart.lookup k2)))

theorem env19_of_checks
    (D : ℕ) (rows : List Entry) (minStart maxEnd : MaskTree) (hiWords loWords : List ℕ)
    (hend : ∀ k : Fin rows.length, (rows.get k).1.2.1 + (rows.get k).1.2.2 ≤ D)
    (hrows : rows.all (envRowCheck D minStart maxEnd hiWords loWords) = true)
    (hpairs : envPairsCheck D minStart maxEnd hiWords loWords = true)
    (k l : Fin rows.length)
    (hrel19 : PrimeLowRelated 19 3 ((rows.get k).1.1.1 : ℤ) ((rows.get l).1.1.1 : ℤ)) :
    2200 * ((rows.get k).1.2.1 + (rows.get k).1.2.2) ≤
      2057 * D + 2600 * (rows.get l).1.2.1 := by
  let rk := rows.get k
  let rl := rows.get l
  change 2200 * (rk.1.2.1 + rk.1.2.2) ≤ 2057 * D + 2600 * rl.1.2.1
  have hk := List.all_eq_true.mp hrows rk (List.get_mem _ _)
  have hl := List.all_eq_true.mp hrows rl (List.get_mem _ _)
  simp only [envRowCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk hl
  have hke_le_D : rk.1.2.1 + rk.1.2.2 ≤ D := hend k
  by_cases h1 : 200 * (rk.1.2.1 + rk.1.2.2) ≤ 187 * D
  · omega
  · by_cases h2 : 11 * D ≤ 200 * rl.1.2.1
    · omega
    · have hmem_hi : rk.1.1.1 ∈ hiWords :=
        List.contains_iff_mem.mp (hk.1.2.resolve_left h1)
      have hmem_lo : rl.1.1.1 ∈ loWords :=
        List.contains_iff_mem.mp (hl.2.resolve_left h2)
      have hpair := List.all_eq_true.mp
        (List.all_eq_true.mp hpairs rk.1.1.1 hmem_hi) rl.1.1.1 hmem_lo
      have hqr := primeLow19Fast_of_related rk.1.1.1 rl.1.1.1 hrel19
      simp only [hqr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hpair
      have hmax : rk.1.2.1 + rk.1.2.2 ≤ maxEnd.lookup rk.1.1.1 := hk.1.1.2
      have hmin : minStart.lookup rl.1.1.1 ≤ rl.1.2.1 := hl.1.1.1
      omega

/-! ## Fast Boolean pairwise-distinctness check (`adjacentLT`) -/

def adjacentLT : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && adjacentLT (b :: xs)

theorem adjacentLT_sound (xs : List ℕ) :
    adjacentLT xs = true → xs.IsChain (· < ·) := by
  induction xs with
  | nil => intro _; exact .nil
  | cons a xs ih =>
      cases xs with
      | nil => intro _; exact .singleton _
      | cons b xs =>
          intro h
          change (decide (a < b) && adjacentLT (b :: xs)) = true at h
          have hh := Bool.and_eq_true_iff.mp h
          exact .cons_cons (of_decide_eq_true hh.1) (ih hh.2)

theorem nodup_of_sort_adjacentLT (fuel : ℕ) (xs : List ℕ)
    (h : adjacentLT (OddKernelSort.sort fuel xs) = true) : xs.Nodup := by
  have hc := adjacentLT_sound _ h
  have hp : (OddKernelSort.sort fuel xs).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hc
  have hnd : (OddKernelSort.sort fuel xs).Nodup :=
    hp.imp (fun {a b} hab => ne_of_lt hab)
  exact (OddKernelSort.sort_perm fuel xs).nodup_iff.mp hnd

end Sarkozy.OddOrder
