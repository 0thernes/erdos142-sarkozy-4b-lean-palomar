module

public import Sarkozy.OddTarget

@[expose] public section
set_option backward.privateInPublic true

/-!
# Symbolic K-level linear-hull overlap recursion for the (19,23) component

A single-layer `(19,23)` outer schedule at restricted depths `(3,2)` allows
controlled overlap between intervals that share the same base-19 low word
(`same19` edges), provided:
1. every `diff19` edge is strictly separated (`A_x + W_x ≤ A_y`),
2. every `same19` edge satisfies the two boundary inequalities
   `A_x + (187/200) W_x ≤ A_y` and `A_x + W_x ≤ A_y + (11/200) W_y`, and
3. every `PrimeLowRelated 19 3` pair satisfies the global linear-hull envelope
   `A_x + W_x ≤ 187/200 + (13/11) A_y`.

Iterating this schedule `K` times symbolically (starting from the singleton
seed `[2/5, 3/5]` at `K = 1`) produces a valid, strictly ordered low support
at restricted depths `(3*K, 2*K)` with moment `(1/5)^f * Z_outer^(K - 1)`.
Applying `record_odd_interval_alphabet 1` at `K = odd437Depth = 10^15` yields
the expanded CRT interval certificate modulo `componentBases 7 = 3628411^(2*K)`
without ever evaluating `K`-level alphabets explicitly.
-/

namespace Sarkozy

open scoped BigOperators

/-! ## Prime-adic block decomposition of `PrimeLowRelated` -/

private theorem add_mul_pow_emod (p a a' : ℤ) (e : ℕ) :
    (a + p ^ (e + 1) * a') % p = a % p := by
  have h : a + p ^ (e + 1) * a' = a + p * (p ^ e * a') := by ring
  rw [h, Int.add_mul_emod_self_left]

private theorem add_mul_pow_ediv (p a a' : ℤ) (hp : 0 < p) (e : ℕ) :
    (a + p ^ (e + 1) * a') / p = a / p + p ^ e * a' := by
  have h : a + p ^ (e + 1) * a' = a + p * (p ^ e * a') := by ring
  rw [h, Int.add_mul_ediv_left _ _ (ne_of_gt hp)]

/-- When two `e + e'`-digit base-`p` words share the same low `e`-digit prefix `a`
(`0 ≤ a < p^e`), `PrimeLowRelated p (e + e')` reduces identically to
`PrimeLowRelated p e'` on their upper `e'`-digit suffixes. -/
theorem primeLowRelated_add_mul_pow_eq (p : ℤ) (hp : 0 < p) :
    ∀ (e e' : ℕ) (a a' b' : ℤ),
      0 ≤ a ∧ a < p ^ e →
      (PrimeLowRelated p (e + e') (a + p ^ e * a') (a + p ^ e * b') ↔
        PrimeLowRelated p e' a' b')
  | 0, e', a, a', b', ha => by
      simp only [pow_zero] at ha
      have ha0 : a = 0 := by omega
      simp only [ha0, zero_add, pow_zero, one_mul]
  | e + 1, e', a, a', b', ha => by
      have hidx : e + 1 + e' = (e + e') + 1 := by omega
      rw [hidx, PrimeLowRelated, add_mul_pow_emod, add_mul_pow_emod, if_pos rfl,
        add_mul_pow_ediv p a a' hp e, add_mul_pow_ediv p a b' hp e]
      exact primeLowRelated_add_mul_pow_eq p hp e e' (a / p) a' b'
        (odd_tail_canonical p a e hp ha)

/-- `PrimeLowRelated` projects from `e + e'` digits down to the low `e`-digit block. -/
theorem primeLowRelated_proj (p : ℤ) (hp : 0 < p) :
    ∀ (e e' : ℕ) (a b a' b' : ℤ),
      0 ≤ a ∧ a < p ^ e → 0 ≤ b ∧ b < p ^ e →
      PrimeLowRelated p (e + e') (a + p ^ e * a') (b + p ^ e * b') →
      PrimeLowRelated p e a b
  | 0, _, _, _, _, _, _, _, _ => trivial
  | e + 1, e', a, b, a', b', ha, hb, hrel => by
      have hidx : e + 1 + e' = (e + e') + 1 := by omega
      rw [hidx, PrimeLowRelated, add_mul_pow_emod, add_mul_pow_emod] at hrel
      rw [PrimeLowRelated]
      by_cases hab : a % p = b % p
      · rw [if_pos hab] at hrel ⊢
        rw [add_mul_pow_ediv p a a' hp e, add_mul_pow_ediv p b b' hp e] at hrel
        exact primeLowRelated_proj p hp e e' (a / p) (b / p) a' b'
          (odd_tail_canonical p a e hp ha) (odd_tail_canonical p b e hp hb) hrel
      · rw [if_neg hab] at hrel ⊢
        exact hrel

/-! ## Symbolic K-level overlap recursion on `(19,23)` -/

/-- Restricted depths `(3*(m+1), 2*(m+1))` for level `K = m + 1`. -/
def odd437RepDepths (m : ℕ) : Fin 2 → ℕ := ![3 * (m + 1), 2 * (m + 1)]

abbrev Odd437RepWord (m : ℕ) := OddWord (recordOddPrimes 1) (odd437RepDepths m)

private theorem nat_block_lt {B M a a' : ℕ} (ha : a < B) (ha' : a' < M) :
    a + B * a' < B * M := by
  have h1 : a' + 1 ≤ M := ha'
  have h2 : B * (a' + 1) ≤ B * M := Nat.mul_le_mul_left B h1
  have h3 : B * (a' + 1) = B * a' + B := Nat.mul_succ B a'
  omega

private theorem nat_block_inj {B a b a' b' : ℕ} (ha : a < B) (hb : b < B)
    (heq : a + B * a' = b + B * b') : a = b ∧ a' = b' := by
  have hB : 0 < B := by omega
  have hmod := congrArg (fun n => n % B) heq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  refine ⟨hmod, ?_⟩
  have hmul : B * a' = B * b' := by omega
  exact Nat.eq_of_mul_eq_mul_left hB hmul

/-- Main inductive construction: from a single-layer `(3,2)` outer schedule on
`Fin n` over denominator `D` satisfying `diff19` separation, `same19` linear
overlap bounds `(187/200, 11/200)`, and the global base-19 envelope
`2200*(A+W) ≤ 2057*D + 2600*A'`, construct for every `m : ℕ` (`K = m + 1`)
a strictly ordered low support at depths `(3*(m+1), 2*(m+1))` satisfying the
base-19 envelope and exact multiplicative moment `(1/5)^f * Z_outer^m`. -/
theorem odd437_overlap_recursion
    (n D : ℕ) (point : Fin n → Fin 2 → ℕ) (start width : Fin n → ℕ)
    (hD : 0 < D)
    (hpoint : ∀ k c, point k c < (recordOddPrimes 1 c) ^ (odd437SingleDepths c))
    (hinj : Function.Injective point)
    (hwidth : ∀ k, 0 < width k ∧ width k < D)
    (hend : ∀ k, start k + width k ≤ D)
    (hdiff19 : ∀ k l, point k 0 ≠ point l 0 →
      (∀ c, PrimeLowRelated (recordOddPrimes 1 c) (odd437SingleDepths c)
        (point k c : ℤ) (point l c : ℤ)) →
      start k + width k ≤ start l)
    (hsame19 : ∀ k l, k ≠ l → point k 0 = point l 0 →
      PrimeLowRelated 23 2 (point k 1 : ℤ) (point l 1 : ℤ) →
      200 * start k + 187 * width k ≤ 200 * start l ∧
      200 * (start k + width k) ≤ 200 * start l + 11 * width l)
    (henv19 : ∀ k l,
      PrimeLowRelated 19 3 (point k 0 : ℤ) (point l 0 : ℤ) →
      2200 * (start k + width k) ≤ 2057 * D + 2600 * start l) :
    ∀ m : ℕ,
      ∃ (S : Finset (Odd437RepWord m)) (left widthS : Odd437RepWord m → ℝ),
        (∀ u ∈ S, 0 ≤ left u ∧ 0 < widthS u ∧ widthS u < 1 ∧ left u + widthS u ≤ 1) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          (∀ c, PrimeLowRelated (recordOddPrimes 1 c) (odd437RepDepths m c) (u c) (v c)) →
          left u + widthS u ≤ left v) ∧
        (∀ u ∈ S, ∀ v ∈ S,
          PrimeLowRelated 19 (3 * (m + 1)) (u 0) (v 0) →
          left u + widthS u ≤ (187 / 200 : ℝ) + (13 / 11 : ℝ) * left v) ∧
        ∀ f : ℝ, (∑ u ∈ S, (widthS u) ^ f) =
          ((1 / 5 : ℝ) ^ f) * (∑ k : Fin n, ((width k : ℝ) / D) ^ f) ^ m := by
  classical
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let A : Fin n → ℝ := fun k => (start k : ℝ) / D
  let W : Fin n → ℝ := fun k => (width k : ℝ) / D
  have hA_nonneg (k : Fin n) : 0 ≤ A k := by dsimp [A]; positivity
  have hW_pos (k : Fin n) : 0 < W k := div_pos (by exact_mod_cast (hwidth k).1) hDR
  have hW_lt1 (k : Fin n) : W k < 1 := (div_lt_one hDR).mpr (by exact_mod_cast (hwidth k).2)
  have hAW_le1 (k : Fin n) : A k + W k ≤ 1 := by
    dsimp [A, W]
    rw [← add_div, div_le_one hDR]
    exact_mod_cast hend k
  intro m
  induction m with
  | zero =>
      let u0 : Odd437RepWord 0 := fun c => ⟨0, by fin_cases c <;> decide⟩
      refine ⟨{u0}, fun _ => 2 / 5, fun _ => 1 / 5, ?_, ?_, ?_, ?_⟩
      · intro u _; norm_num
      · intro u hu v hv huv _
        simp only [Finset.mem_singleton] at hu hv
        exact False.elim (huv (hu.trans hv.symm))
      · intro _ _ _ _ _; norm_num
      · intro f; simp
  | succ m ih =>
      obtain ⟨S, left, widthS, hgeom, hord, henv, hmom⟩ := ih
      have hpow_step (c : Fin 2) :
          (recordOddPrimes 1 c) ^ (odd437SingleDepths c) *
            (recordOddPrimes 1 c) ^ (odd437RepDepths m c) =
          (recordOddPrimes 1 c) ^ (odd437RepDepths (m + 1) c) := by
        rw [← pow_add]
        congr 1
        fin_cases c <;> simp [odd437SingleDepths, odd437RepDepths] <;> ring
      let pairEncode : Fin n × {u // u ∈ S} → Odd437RepWord (m + 1) := fun ku c =>
        ⟨point ku.1 c + (recordOddPrimes 1 c) ^ (odd437SingleDepths c) * (ku.2.val c).val,
          by
            rw [← hpow_step c]
            exact nat_block_lt (hpoint ku.1 c) (ku.2.val c).isLt⟩
      have hencode : Function.Injective pairEncode := by
        rintro ⟨k, u⟩ ⟨l, v⟩ heq
        have hcoord (c : Fin 2) :
            point k c = point l c ∧ (u.val c).val = (v.val c).val := by
          have hc := congrArg (fun w : Odd437RepWord (m + 1) => (w c).val) heq
          exact nat_block_inj (hpoint k c) (hpoint l c) hc
        have hkl : k = l := hinj (funext fun c => (hcoord c).1)
        have huv : u = v := Subtype.ext (funext fun c => Fin.ext (hcoord c).2)
        exact Prod.ext hkl huv
      let S' : Finset (Odd437RepWord (m + 1)) := Finset.univ.image pairEncode
      let left' : Odd437RepWord (m + 1) → ℝ :=
        Function.extend pairEncode (fun ku => A ku.1 + W ku.1 * left ku.2.val) (fun _ => 0)
      let width' : Odd437RepWord (m + 1) → ℝ :=
        Function.extend pairEncode (fun ku => W ku.1 * widthS ku.2.val) (fun _ => 0)
      have hleft' (ku : Fin n × {u // u ∈ S}) :
          left' (pairEncode ku) = A ku.1 + W ku.1 * left ku.2.val :=
        hencode.extend_apply _ _ ku
      have hwidth' (ku : Fin n × {u // u ∈ S}) :
          width' (pairEncode ku) = W ku.1 * widthS ku.2.val :=
        hencode.extend_apply _ _ ku
      have hpoint_int (k : Fin n) (c : Fin 2) :
          0 ≤ (point k c : ℤ) ∧
            (point k c : ℤ) < (recordOddPrimes 1 c : ℤ) ^ (odd437SingleDepths c) := by
        refine ⟨Int.natCast_nonneg _, ?_⟩
        exact_mod_cast hpoint k c
      have hprime_pos (c : Fin 2) : (0 : ℤ) < (recordOddPrimes 1 c : ℤ) := by
        fin_cases c <;> decide
      have hdepth_add (c : Fin 2) :
          odd437RepDepths (m + 1) c = odd437SingleDepths c + odd437RepDepths m c := by
        fin_cases c <;> simp [odd437SingleDepths, odd437RepDepths] <;> ring
      have henc_val (ku : Fin n × {u // u ∈ S}) (c : Fin 2) :
          ((pairEncode ku c : ℕ) : ℤ) =
            (point ku.1 c : ℤ) +
              (recordOddPrimes 1 c : ℤ) ^ (odd437SingleDepths c) * ((ku.2.val c : ℕ) : ℤ) := by
        simp only [pairEncode, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      refine ⟨S', left', width', ?_, ?_, ?_, ?_⟩
      · -- 1. Geometry
        intro x hx
        obtain ⟨⟨k, u⟩, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hleft', hwidth']
        obtain ⟨hl0, hw0, hw1, hle1⟩ := hgeom u.val u.property
        have hAk := hA_nonneg k
        have hWk := hW_pos k
        have hWk1 := hW_lt1 k
        have hAWk := hAW_le1 k
        refine ⟨by positivity, mul_pos hWk hw0, ?_, ?_⟩
        · nlinarith
        · nlinarith
      · -- 2. Strict interval ordering on all square-related distinct pairs
        intro x hx y hy hxy hrel
        obtain ⟨⟨k, u⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨l, v⟩, _, rfl⟩ := Finset.mem_image.mp hy
        rw [hleft', hwidth', hleft']
        obtain ⟨hlu0, hwu0, hwu1, hle_u⟩ := hgeom u.val u.property
        obtain ⟨hlv0, hwv0, hwv1, hle_v⟩ := hgeom v.val v.property
        have hWk := hW_pos k
        have hWl := hW_pos l
        have hrel_proj (c : Fin 2) :
            PrimeLowRelated (recordOddPrimes 1 c) (odd437SingleDepths c)
              (point k c : ℤ) (point l c : ℤ) := by
          have hc := hrel c
          rw [henc_val, henc_val, hdepth_add c] at hc
          exact primeLowRelated_proj (recordOddPrimes 1 c) (hprime_pos c)
            (odd437SingleDepths c) (odd437RepDepths m c)
            (point k c) (point l c) (u.val c) (v.val c)
            (hpoint_int k c) (hpoint_int l c) hc
        by_cases hkl : k = l
        · -- Case 1: Same outer row (`k = l`), different inner words (`u ≠ v`)
          subst hkl
          have huv : u.val ≠ v.val := fun heq => hxy (congrArg pairEncode (Prod.ext rfl (Subtype.ext heq)))
          have hrel_inner (c : Fin 2) :
              PrimeLowRelated (recordOddPrimes 1 c) (odd437RepDepths m c)
                (u.val c) (v.val c) := by
            have hc := hrel c
            rw [henc_val, henc_val, hdepth_add c] at hc
            exact (primeLowRelated_add_mul_pow_eq (recordOddPrimes 1 c) (hprime_pos c)
              (odd437SingleDepths c) (odd437RepDepths m c)
              (point k c) (u.val c) (v.val c) (hpoint_int k c)).mp hc
          have hord_uv := hord u.val u.property v.val v.property huv hrel_inner
          nlinarith
        · by_cases h19 : point k 0 = point l 0
          · -- Case 2: Different outer rows sharing `low19` (`same19` overlap!)
            have hrel23 : PrimeLowRelated 23 2 (point k 1 : ℤ) (point l 1 : ℤ) :=
              hrel_proj 1
            obtain ⟨hb1, hb2⟩ := hsame19 k l hkl h19 hrel23
            have h1R : A k + (187 / 200 : ℝ) * W k ≤ A l := by
              dsimp [A, W]
              have hnat : (200 : ℝ) * start k + 187 * width k ≤ 200 * start l := by
                exact_mod_cast hb1
              have hdiv : ((200 : ℝ) * start k + 187 * width k) / (200 * D) ≤
                  (200 * start l) / (200 * D) :=
                div_le_div_of_nonneg_right hnat (by positivity)
              have hL : ((200 : ℝ) * start k + 187 * width k) / (200 * D) =
                  (start k : ℝ) / D + (187 / 200 : ℝ) * ((width k : ℝ) / D) := by
                field_simp [ne_of_gt hDR]
              have hR : (200 * (start l : ℝ)) / (200 * D) = (start l : ℝ) / D := by
                field_simp [ne_of_gt hDR]
              linarith
            have h2R : A k + W k ≤ A l + (11 / 200 : ℝ) * W l := by
              dsimp [A, W]
              have hnat : (200 : ℝ) * (start k + width k) ≤
                  200 * start l + 11 * width l := by
                exact_mod_cast hb2
              have hdiv : ((200 : ℝ) * (start k + width k)) / (200 * D) ≤
                  (200 * start l + 11 * width l) / (200 * D) :=
                div_le_div_of_nonneg_right hnat (by positivity)
              have hL : ((200 : ℝ) * (start k + width k)) / (200 * D) =
                  (start k : ℝ) / D + (width k : ℝ) / D := by
                field_simp [ne_of_gt hDR]
              have hR : (200 * (start l : ℝ) + 11 * width l) / (200 * D) =
                  (start l : ℝ) / D + (11 / 200 : ℝ) * ((width l : ℝ) / D) := by
                field_simp [ne_of_gt hDR]
              linarith
            have hrel19_inner : PrimeLowRelated 19 (3 * (m + 1)) (u.val 0) (v.val 0) := by
              have hc := hrel 0
              rw [henc_val, henc_val, hdepth_add 0, h19] at hc
              change PrimeLowRelated 19 (3 + 3 * (m + 1))
                ((point l 0 : ℤ) + (19 : ℤ) ^ 3 * ((u.val 0 : ℕ) : ℤ))
                ((point l 0 : ℤ) + (19 : ℤ) ^ 3 * ((v.val 0 : ℕ) : ℤ)) at hc
              exact (primeLowRelated_add_mul_pow_eq 19 (by decide) 3 (3 * (m + 1))
                (point l 0) (u.val 0) (v.val 0) (hpoint_int l 0)).mp hc
            have henv_uv := henv u.val u.property v.val v.property hrel19_inner
            by_cases hlv : (11 / 200 : ℝ) ≤ left v.val
            · nlinarith
            · -- Convex combination `(1 - t) * h1R + t * h2R` with `t = (200/11) * left v`
              have ht0 : 0 ≤ (200 / 11 : ℝ) * left v.val := by linarith
              have ht1 : (200 / 11 : ℝ) * left v.val ≤ 1 := by linarith
              have hcomb :
                  (1 - (200 / 11 : ℝ) * left v.val) * (A k + (187 / 200 : ℝ) * W k) +
                  ((200 / 11 : ℝ) * left v.val) * (A k + W k) ≤
                  (1 - (200 / 11 : ℝ) * left v.val) * A l +
                  ((200 / 11 : ℝ) * left v.val) * (A l + (11 / 200 : ℝ) * W l) := by
                nlinarith
              nlinarith
          · -- Case 3: Different `low19` (`diff19` strict separation)
            have hsep := hdiff19 k l h19 hrel_proj
            have hsepR : A k + W k ≤ A l := by
              dsimp [A, W]
              rw [← add_div]
              exact (div_le_div_iff_of_pos_right hDR).mpr (by exact_mod_cast hsep)
            nlinarith
      · -- 3. Base-19 linear-hull envelope for level `m + 1`
        intro x hx y hy hrel19
        obtain ⟨⟨k, u⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨l, v⟩, _, rfl⟩ := Finset.mem_image.mp hy
        rw [hleft', hwidth', hleft']
        obtain ⟨_, _, _, hle_u⟩ := hgeom u.val u.property
        obtain ⟨hlv0, _, _, _⟩ := hgeom v.val v.property
        have hWk := hW_pos k
        have hWl := hW_pos l
        have hproj19 : PrimeLowRelated 19 3 (point k 0 : ℤ) (point l 0 : ℤ) := by
          have hc : PrimeLowRelated 19 (3 + 3 * (m + 1))
              ((pairEncode (k, u) 0 : ℕ) : ℤ) ((pairEncode (l, v) 0 : ℕ) : ℤ) := by
            simpa only [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] using hrel19
          rw [henc_val (k, u) 0, henc_val (l, v) 0] at hc
          exact primeLowRelated_proj 19 (by decide) 3 (3 * (m + 1))
            (point k 0) (point l 0) (u.val 0) (v.val 0)
            (hpoint_int k 0) (hpoint_int l 0) hc
        have henv_kl := henv19 k l hproj19
        have henvR : A k + W k ≤ (187 / 200 : ℝ) + (13 / 11 : ℝ) * A l := by
          dsimp [A, W]
          have hnat : (2200 : ℝ) * (start k + width k) ≤
              2057 * D + 2600 * start l := by
            exact_mod_cast henv_kl
          have hdiv : ((2200 : ℝ) * (start k + width k)) / (2200 * D) ≤
              (2057 * D + 2600 * start l) / (2200 * D) :=
            div_le_div_of_nonneg_right hnat (by positivity)
          have hL : ((2200 : ℝ) * (start k + width k)) / (2200 * D) =
              (start k : ℝ) / D + (width k : ℝ) / D := by
            field_simp [ne_of_gt hDR]
          have hR : (2057 * (D : ℝ) + 2600 * start l) / (2200 * D) =
              (187 / 200 : ℝ) + (13 / 11 : ℝ) * ((start l : ℝ) / D) := by
            field_simp [ne_of_gt hDR]
            ring
          linarith
        nlinarith
      · -- 4. Exact multiplicative moment
        intro f
        dsimp [S']
        rw [Finset.sum_image hencode.injOn]
        calc
          (∑ ku : Fin n × {u // u ∈ S}, (width' (pairEncode ku)) ^ f) =
              ∑ ku : Fin n × {u // u ∈ S}, (W ku.1 * widthS ku.2.val) ^ f := by
            apply Finset.sum_congr rfl
            intro ku _
            rw [hwidth']
          _ = ∑ k : Fin n, ∑ u : {u // u ∈ S}, (W k) ^ f * (widthS u.val) ^ f := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro u _
            exact Real.mul_rpow (hW_pos k).le (hgeom u.val u.property).2.1.le
          _ = (∑ k : Fin n, (W k) ^ f) * (∑ u ∈ S, (widthS u) ^ f) := by
            have hinner (k : Fin n) :
                (∑ u : {u // u ∈ S}, (W k) ^ f * (widthS u.val) ^ f) =
                  (W k) ^ f * (∑ u ∈ S, (widthS u) ^ f) := by
              rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun u => (widthS u) ^ f)]
            simp_rw [hinner]
            rw [← Finset.sum_mul]
          _ = ((1 / 5 : ℝ) ^ f) * (∑ k : Fin n, ((width k : ℝ) / D) ^ f) ^ (m + 1) := by
            rw [hmom f]
            dsimp [W]
            ring

/-- Convert verified integer checks for the `(19,23)` single-layer overlap outer
schedule and its `odd437Depth`-level moment threshold directly into the expanded
CRT interval certificate modulo `componentBases 7 = 3628411^(2 * odd437Depth)`. -/
theorem record_odd437_interval_of_overlap_checks
    (n D : ℕ) (point : Fin n → Fin 2 → ℕ) (start width : Fin n → ℕ)
    (hD : 0 < D)
    (hpoint : ∀ k c, point k c < (recordOddPrimes 1 c) ^ (odd437SingleDepths c))
    (hinj : Function.Injective point)
    (hwidth : ∀ k, 0 < width k ∧ width k < D)
    (hend : ∀ k, start k + width k ≤ D)
    (hdiff19 : ∀ k l, point k 0 ≠ point l 0 →
      (∀ c, PrimeLowRelated (recordOddPrimes 1 c) (odd437SingleDepths c)
        (point k c : ℤ) (point l c : ℤ)) →
      start k + width k ≤ start l)
    (hsame19 : ∀ k l, k ≠ l → point k 0 = point l 0 →
      PrimeLowRelated 23 2 (point k 1 : ℤ) (point l 1 : ℤ) →
      200 * start k + 187 * width k ≤ 200 * start l ∧
      200 * (start k + width k) ≤ 200 * start l + 11 * width l)
    (henv19 : ∀ k l,
      PrimeLowRelated 19 3 (point k 0 : ℤ) (point l 0 : ℤ) →
      2200 * (start k + width k) ≤ 2057 * D + 2600 * start l)
    (hmoment : (componentBases 7 : ℝ) ^ targetExponent ≤
      (recordOddFree 1 : ℕ) *
        ((1 / 5 : ℝ) *
          (∑ k : Fin n, ((width k : ℝ) / D) ^ (componentPowers 7)) ^ (odd437Depth - 1))) :
    ∃ (C : Finset ℤ) (a w : ℤ → ℝ),
      (∀ x ∈ C, 0 ≤ x ∧ x < componentBases 7) ∧
      (∀ x ∈ C, 0 ≤ a x ∧ 0 < w x ∧ w x < 1 ∧ a x + w x ≤ 1) ∧
      IntervalOrderedModulo C (componentBases 7) a w ∧
      (componentBases 7 : ℝ) ^ targetExponent ≤
        ∑ x ∈ C, (w x) ^ (componentPowers 7) := by
  have hrec := odd437_overlap_recursion n D point start width hD hpoint hinj hwidth
    hend hdiff19 hsame19 henv19 (odd437Depth - 1)
  have hdepth_eq : odd437RepDepths (odd437Depth - 1) = recordOddDepths 1 := by
    funext c
    fin_cases c <;> decide
  have hmod_eq : (∏ i, recordOddPrimes 1 i ^ (2 * odd437RepDepths (odd437Depth - 1) i)) =
      componentBases 7 := by
    have hidx : recordOddIndex 1 = 7 := by decide
    rw [hdepth_eq, ← hidx]
    exact recordOdd_modulus 1
  have hfree_eq : (∏ i, recordOddPrimes 1 i ^ odd437RepDepths (odd437Depth - 1) i) =
      recordOddFree 1 := by
    rw [hdepth_eq]
    exact recordOdd_free_factor 1
  obtain ⟨S, left, widthS, hgeom, hord, _, hmom⟩ := hrec
  have hLift : ∃ (C : Finset ℤ) (a w : ℤ → ℝ),
      C.card = S.card * recordOddFree 1 ∧
      (∀ x ∈ C, 0 ≤ x ∧ x < componentBases 7) ∧
      (∀ x ∈ C, 0 ≤ a x ∧ 0 < w x ∧ w x < 1 ∧ a x + w x ≤ 1) ∧
      IntervalOrderedModulo C (componentBases 7) a w ∧
      ∀ f : ℝ, (∑ x ∈ C, (w x) ^ f) =
        (recordOddFree 1 : ℕ) * ∑ x ∈ S, (widthS x) ^ f := by
    have h := odd_prime_interval_lift (recordOddPrimes 1) (odd437RepDepths (odd437Depth - 1))
      (recordOddPrimes_prime 1) (recordOddPrimes_pos 1) (recordOddPrimes_coprime 1)
      S left widthS hgeom hord
    simpa only [hmod_eq, hfree_eq] using h
  obtain ⟨C, a, w, _, hC, hgeomC, hordC, hmomC⟩ := hLift
  refine ⟨C, a, w, hC, hgeomC, hordC, ?_⟩
  rw [hmomC, hmom]
  apply hmoment.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (recordOddFree 1))
  have hsum_nonneg : 0 ≤ (∑ k : Fin n, ((width k : ℝ) / D) ^ (componentPowers 7)) ^ (odd437Depth - 1) :=
    pow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) _
  apply mul_le_mul_of_nonneg_right _ hsum_nonneg
  have hf_le1 : componentPowers 7 ≤ 1 := by
    change (681594816835784747804036 / 10000000000000000000000000 : ℝ) ≤ 1
    norm_num
  have hpow : (1 / 5 : ℝ) ^ (1 : ℝ) ≤ (1 / 5 : ℝ) ^ (componentPowers 7) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hf_le1
  simpa only [Real.rpow_one] using hpow

end Sarkozy
