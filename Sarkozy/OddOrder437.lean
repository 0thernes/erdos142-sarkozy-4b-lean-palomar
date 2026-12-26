module

public import Sarkozy.OddOrderChecks437
public import Sarkozy.OddOrderEndpoints437
public import Sarkozy.OddOrderOverlap437
public import Sarkozy.OddTarget

@[expose] public section
set_option backward.privateInPublic true

/-!
# The (19,23) outer schedule satisfies all overlap, separation, and envelope checks
-/

namespace Sarkozy.OddOrder437

open OddOrder

noncomputable section

def row (k : Fin 3645) : Entry := rows.get (Fin.cast rows_size.symm k)

private theorem fin_cast_symm_cancel {a b : ℕ} (h : a = b) (i : Fin a) :
    Fin.cast h.symm (Fin.cast h i) = i := by
  cases i
  rfl

private theorem row_cast (i : Fin rows.length) : row (Fin.cast rows_size i) = rows.get i := by
  unfold row
  exact congrArg rows.get (fin_cast_symm_cancel rows_size i)

def point (k : Fin 3645) (c : Fin 2) : ℕ := ![(row k).1.1.1, (row k).1.1.2] c

def start (k : Fin 3645) : ℕ := (row k).1.2.1

def width (k : Fin 3645) : ℕ := (row k).1.2.2

theorem denominator_pos : 0 < denominator := by decide +kernel

theorem row_bounds (k : Fin 3645) :
    (row k).1.1.1 < 6859 ∧ (row k).1.1.2 < 529 ∧
    0 < width k ∧ width k < denominator ∧ start k + width k ≤ denominator := by
  apply (OddData.valid_iff 6859 529 denominator (row k).1).mp
  exact List.all_eq_true.mp rows_valid _ (List.get_mem _ _)

theorem point_bounds (k : Fin 3645) (c : Fin 2) :
    point k c < (recordOddPrimes 1 c) ^ (odd437SingleDepths c) := by
  have h := row_bounds k
  fin_cases c
  · change (row k).1.1.1 < 6859
    exact h.1
  · change (row k).1.1.2 < 529
    exact h.2.1

theorem width_bounds (k : Fin 3645) : 0 < width k ∧ width k < denominator :=
  ⟨(row_bounds k).2.2.1, (row_bounds k).2.2.2.1⟩

theorem endpoint_bound (k : Fin 3645) : start k + width k ≤ denominator :=
  (row_bounds k).2.2.2.2

/-- All 3,645 low points `(low19, low23)` are pairwise distinct. -/
theorem point_injective : Function.Injective point := by
  have hnd : (rows.map (fun r => r.1.1.1 + 6859 * r.1.1.2)).Nodup :=
    nodup_of_sort_adjacentLT 16 _ packed_keys_sorted_lt
  intro k l heq
  have h0 : (row k).1.1.1 = (row l).1.1.1 := congrFun heq 0
  have h1 : (row k).1.1.2 = (row l).1.1.2 := congrFun heq 1
  have hk_lt : k.val < (rows.map (fun r => r.1.1.1 + 6859 * r.1.1.2)).length := by
    simp [rows_size]
  have hl_lt : l.val < (rows.map (fun r => r.1.1.1 + 6859 * r.1.1.2)).length := by
    simp [rows_size]
  have hval_eq :
      (rows.map (fun r => r.1.1.1 + 6859 * r.1.1.2))[k.val]'hk_lt =
      (rows.map (fun r => r.1.1.1 + 6859 * r.1.1.2))[l.val]'hl_lt := by
    simp only [List.getElem_map]
    change (row k).1.1.1 + 6859 * (row k).1.1.2 = (row l).1.1.1 + 6859 * (row l).1.1.2
    rw [h0, h1]
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp hval_eq
  exact Fin.ext hidx

/-- Every `diff19` square-related pair has its source interval strictly before its target. -/
theorem diff19_order : ∀ k l : Fin 3645, point k 0 ≠ point l 0 →
    (∀ c, PrimeLowRelated (recordOddPrimes 1 c) (odd437SingleDepths c)
      (point k c : ℤ) (point l c : ℤ)) →
    start k + width k ≤ start l := by
  intro k l hne0 hrel
  have hbounds0 : ∀ i : Fin rows.length,
      0 ≤ entryPoint (rows.get i) 0 ∧ entryPoint (rows.get i) 0 < (19 : ℤ) ^ 3 := by
    intro i
    have hb := row_bounds (Fin.cast rows_size i)
    have hval : entryPoint (rows.get i) 0 = ((rows.get i).1.1.1 : ℤ) := rfl
    rw [hval]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : (rows.get i).1.1.1 < 6859 := by
      rw [← row_cast i]
      exact hb.1
    exact_mod_cast hlt
  have h := interval_diff0_order_of_checked_rows 19 23 3 2 (by decide) (by decide)
    rows G19 G23 endpointTable hbounds0 sources_checked targets_checked endpoints_sorted_checked
  change entryEnd (rows.get (Fin.cast rows_size.symm k)) ≤
    entryStart (rows.get (Fin.cast rows_size.symm l))
  apply h _ _ (by
    change ((row k).1.1.1 : ℤ) ≠ ((row l).1.1.1 : ℤ)
    exact_mod_cast hne0)
  intro c
  fin_cases c
  · exact hrel 0
  · exact hrel 1

/-- Every `same19` square-related distinct pair satisfies both linear overlap bounds. -/
theorem same19_order : ∀ k l : Fin 3645, k ≠ l → point k 0 = point l 0 →
    PrimeLowRelated 23 2 (point k 1 : ℤ) (point l 1 : ℤ) →
    200 * start k + 187 * width k ≤ 200 * start l ∧
    200 * (start k + width k) ≤ 200 * start l + 11 * width l := by
  intro k l hkl h19 hrel23
  have h23ne : (row k).1.1.2 ≠ (row l).1.1.2 := by
    intro h23
    apply hkl
    apply point_injective
    funext c
    fin_cases c
    · exact h19
    · exact h23
  exact same19_of_fiber_checks rows fiberTree19 fiber_rows_covered fiber_pairs_valid
    (Fin.cast rows_size.symm k) (Fin.cast rows_size.symm l) h19 h23ne hrel23

/-- Every `PrimeLowRelated 19 3` pair satisfies the global base-19 linear-hull envelope. -/
theorem env19_bound : ∀ k l : Fin 3645,
    PrimeLowRelated 19 3 (point k 0 : ℤ) (point l 0 : ℤ) →
    2200 * (start k + width k) ≤ 2057 * denominator + 2600 * start l := by
  intro k l hrel19
  have hend : ∀ i : Fin rows.length, (rows.get i).1.2.1 + (rows.get i).1.2.2 ≤ denominator := by
    intro i
    have hb := endpoint_bound (Fin.cast rows_size i)
    rw [start, width, row_cast i] at hb
    exact hb
  exact env19_of_checks denominator rows minStart19 maxEnd19 hiWords19 loWords19
    hend env19_rows_bounded env19_pairs_valid
    (Fin.cast rows_size.symm k) (Fin.cast rows_size.symm l) hrel19

end

end Sarkozy.OddOrder437
