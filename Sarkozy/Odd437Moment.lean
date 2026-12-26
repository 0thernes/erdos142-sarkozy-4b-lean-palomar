module

public import Sarkozy.OddData437
public import Sarkozy.OddMoments
public import Sarkozy.Odd437MomentData
public import Sarkozy.Odd437Threshold
public import Sarkozy.OddKernelSort
public import Sarkozy.OddTarget

@[expose] public section
set_option backward.privateInPublic true

/-!
# The target moment of the fixed (19,23) outer schedule at symbolic depth `10^15`
-/

namespace Sarkozy.Odd437

open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The packed outer-schedule rows have exactly the certified width multiplicities. -/
theorem widths_perm_moment_histogram :
    (rows.map (fun r => r.2.2)).Perm (OddMoments.histogramExpansion momentHistogram) := by
  apply OddKernelSort.perm_of_sort_eq_list 16
  apply eq_of_beq
  decide +kernel

/-- Histogram transport preserves the indexed moment at every real power. -/
theorem moment_eq_histogram (f : ℝ) :
    (∑ k : Fin 3645, ((width k : ℝ) / denominator)^f) =
      (momentHistogram.map (fun wc =>
        (wc.2 : ℝ) * ((wc.1 : ℝ) / denominator)^f)).sum := by
  calc
    (∑ k : Fin 3645, ((width k : ℝ) / denominator)^f) =
        ((rows.map (fun r => r.2.2)).map (fun w : ℕ => ((w : ℝ) / denominator)^f)).sum :=
      OddMoments.indexed_width_moment_eq_list rows rows_size denominator f
    _ = ((OddMoments.histogramExpansion momentHistogram).map
        (fun w : ℕ => ((w : ℝ) / denominator)^f)).sum :=
      (widths_perm_moment_histogram.map (fun w : ℕ => ((w : ℝ) / denominator)^f)).sum_eq
    _ = _ := OddMoments.histogram_moment_eq_weighted momentHistogram denominator f

/-- The packed outer schedule meets the full symbolic depth-`10^15` target moment. -/
theorem target_moment :
    (componentBases 7 : ℝ)^targetExponent ≤ (recordOddFree 1 : ℕ) *
      ((1 / 5 : ℝ) *
        (∑ k : Fin 3645, ((width k : ℝ) / denominator)^(componentPowers 7)) ^ (odd437Depth - 1)) := by
  rw [componentBases_seven, recordOddFree_one]
  apply moment_threshold.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by norm_num)
  rw [moment_eq_histogram]
  exact moment_histogram_lower_bound

end Sarkozy.Odd437
