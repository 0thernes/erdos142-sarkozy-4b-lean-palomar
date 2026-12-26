module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true

/-! Exact parameters of the target construction. No large power is evaluated. -/

namespace Sarkozy

open scoped BigOperators

/-- The target exponent, exactly `0.758077360844`. -/
noncomputable def targetExponent : ℝ := 189519340211 / 250000000000

/-- Symbolic repetition depth `K = 10^15` for the `(19,23)` linear-hull overlap recursion. -/
def odd437Depth : ℕ := 1000000000000000

/-- Six prime chains, two odd composite alphabets, and the binary alphabet.
The `(19,23)` alphabet iterates a 3,645-row `(3,2)` outer schedule `K = 10^15` times
via a symbolic linear-hull overlap recursion, giving restricted depths
`(3*K, 2*K)` and square base `(19^3 * 23^2)^(2*K) = 3628411^(2*K)`. -/
def componentRoots : Fin 9 → ℕ := ![3, 7, 11, 31, 59, 103, 215, 3628411, 2]

def componentDepths : Fin 9 → ℕ := ![1, 1, 1, 1, 1, 1, 3, 1000000000000000, 10000000000000000]

/-- The square bases, represented symbolically for the deep `(19,23)` and binary components. -/
def componentBases (i : Fin 9) : ℕ := componentRoots i ^ (2 * componentDepths i)

/-- Exact rational contributions with 25 decimals. -/
noncomputable def componentPowers : Fin 9 → ℝ :=
  ![1819141215543541318681645 / 10000000000000000000000000,
    857641756099754099683905 / 10000000000000000000000000,
    1071990178417982404549458 / 10000000000000000000000000,
    891312681257809752393606 / 10000000000000000000000000,
    421369639497230085870900 / 10000000000000000000000000,
    23595783533914275211263 / 10000000000000000000000000,
    264912018859118730058752 / 10000000000000000000000000,
    681594816835784747804036 / 10000000000000000000000000,
    1549215518965571548218437 / 10000000000000000000000000]

theorem componentRoots_gt_one : ∀ i, 1 < componentRoots i := by decide

theorem componentDepths_pos : ∀ i, 0 < componentDepths i := by decide

theorem componentRoots_coprime : Pairwise (fun i j =>
    (componentRoots i).Coprime (componentRoots j)) := by
  unfold Pairwise
  decide

theorem componentBases_gt_one (i : Fin 9) : 1 < componentBases i := by
  exact one_lt_pow₀ (componentRoots_gt_one i)
    (Nat.ne_of_gt (Nat.mul_pos (by decide) (componentDepths_pos i)))

theorem componentBases_coprime : Pairwise (fun i j =>
    (componentBases i).Coprime (componentBases j)) := by
  intro i j hij
  exact (componentRoots_coprime hij).pow _ _

theorem componentBases_square (i : Fin 9) : ∃ s : ℕ, componentBases i = s ^ 2 := by
  refine ⟨componentRoots i ^ componentDepths i, ?_⟩
  simp only [componentBases, ← pow_mul, Nat.mul_comm]

theorem targetExponent_nonneg : 0 ≤ targetExponent := by norm_num [targetExponent]

theorem componentPowers_nonneg : ∀ i, 0 ≤ componentPowers i := by
  intro i
  fin_cases i <;> norm_num [componentPowers]

/-- The exact contribution surplus is `570706962472002 / 10^25`. -/
theorem componentPowers_surplus :
    (∑ i, componentPowers i) - targetExponent =
      570706962472002 / 10000000000000000000000000 := by
  norm_num [componentPowers, targetExponent, Fin.sum_univ_succ]

theorem componentPowers_budget : targetExponent < ∑ i, componentPowers i := by
  have := componentPowers_surplus
  norm_num at this ⊢
  linarith

end Sarkozy
