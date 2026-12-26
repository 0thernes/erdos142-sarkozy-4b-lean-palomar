module

public import Sarkozy.OddLift
public import Sarkozy.ReducedTarget

@[expose] public section
set_option backward.privateInPublic true

/-!
# A modular interface for unexpanded odd low supports

Both odd alphabets are constructed by the formal prime-coordinate free-digit
lift. The `(5,43)` alphabet has three restricted digits at each prime; the
`(19,23)` alphabet has three at `19` and two at `23`. This interface takes
their low supports, interval geometry, first-difference order and scalar
moments, together with an expanded binary
certificate. All six prime chains and their numerical moments are supplied
by library proofs. The concrete odd and binary inputs are also proved in the
library and assembled into the unconditional result in `Sarkozy.FullTarget`.
-/

namespace Sarkozy

open scoped BigOperators

def recordOddPrimes : Fin 2 → Fin 2 → ℕ := ![![5, 43], ![19, 23]]

/-- Single-layer restricted depths for the `(19,23)` outer schedule: `3` at `19`, `2` at `23`. -/
def odd437SingleDepths : Fin 2 → ℕ := ![3, 2]

/-- Number of restricted low digits at each prime of each odd component.
For `(19,23)` the depths are symbolic multiples of `odd437Depth = 10^15`. -/
def recordOddDepths : Fin 2 → Fin 2 → ℕ :=
  ![![3, 3], ![3 * odd437Depth, 2 * odd437Depth]]

/-- The number of free words, `∏ p^e`: `215^3` and `3628411^odd437Depth` (kept symbolic). -/
def recordOddFree : Fin 2 → ℕ := ![215 ^ 3, 3628411 ^ odd437Depth]

abbrev RecordOddWord (j : Fin 2) := OddWord (recordOddPrimes j) (recordOddDepths j)

def recordOddIndex (j : Fin 2) : Fin 9 := Fin.natAdd 6 (Fin.castAdd 1 j)

theorem recordOddPrimes_prime (j : Fin 2) : ∀ i, (recordOddPrimes j i).Prime := by
  fin_cases j <;> decide

theorem recordOddPrimes_pos (j : Fin 2) : ∀ i, 0 < recordOddPrimes j i := by
  intro i
  exact (recordOddPrimes_prime j i).pos

theorem recordOddPrimes_coprime (j : Fin 2) :
    Pairwise (fun i k => (recordOddPrimes j i).Coprime (recordOddPrimes j k)) := by
  unfold Pairwise
  fin_cases j <;> decide

private theorem odd437_mod_sym (K : ℕ) :
    19 ^ (2 * (3 * K)) * 23 ^ (2 * (2 * K)) = 3628411 ^ (2 * K) := by
  have h1 : 19 ^ (2 * (3 * K)) = (19 ^ 3) ^ (2 * K) := by
    rw [← pow_mul]; congr 1; ring
  have h2 : 23 ^ (2 * (2 * K)) = (23 ^ 2) ^ (2 * K) := by
    rw [← pow_mul]
  have h3 : 19 ^ 3 * 23 ^ 2 = 3628411 := by norm_num
  rw [h1, h2, ← mul_pow, h3]

private theorem odd437_free_sym (K : ℕ) :
    19 ^ (3 * K) * 23 ^ (2 * K) = 3628411 ^ K := by
  have h3 : 19 ^ 3 * 23 ^ 2 = 3628411 := by norm_num
  rw [pow_mul, pow_mul, ← mul_pow, h3]

private theorem odd437_prod_mod (K : ℕ) :
    (∏ i : Fin 2, recordOddPrimes 1 i ^ (2 * (![3 * K, 2 * K] i))) = 3628411 ^ (2 * K) := by
  rw [Fin.prod_univ_two]
  have hp0 : recordOddPrimes 1 0 = 19 := by decide
  have hp1 : recordOddPrimes 1 1 = 23 := by decide
  simp only [hp0, hp1, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact odd437_mod_sym K

private theorem odd437_prod_free (K : ℕ) :
    (∏ i : Fin 2, recordOddPrimes 1 i ^ (![3 * K, 2 * K] i)) = 3628411 ^ K := by
  rw [Fin.prod_univ_two]
  have hp0 : recordOddPrimes 1 0 = 19 := by decide
  have hp1 : recordOddPrimes 1 1 = 23 := by decide
  simp only [hp0, hp1, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact odd437_free_sym K

theorem componentBases_seven : componentBases 7 = 3628411 ^ (2 * odd437Depth) := by
  rw [componentBases]
  exact congrArg₂ HPow.hPow (by decide : componentRoots 7 = 3628411)
    (congrArg (2 * ·) (by decide : componentDepths 7 = odd437Depth))

theorem recordOddDepths_one : recordOddDepths 1 = ![3 * odd437Depth, 2 * odd437Depth] := by
  unfold recordOddDepths
  rw [Matrix.cons_val_one, Matrix.cons_val_zero]

theorem recordOddFree_one : recordOddFree 1 = 3628411 ^ odd437Depth := by
  unfold recordOddFree
  rw [Matrix.cons_val_one, Matrix.cons_val_zero]

theorem recordOddFree_zero : recordOddFree 0 = 215 ^ 3 := by
  unfold recordOddFree
  rw [Matrix.cons_val_zero]

theorem recordOdd_modulus (j : Fin 2) :
    (∏ i, recordOddPrimes j i ^ (2 * recordOddDepths j i)) =
      componentBases (recordOddIndex j) := by
  rcases j with ⟨_ | _ | n, hn⟩
  · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [h0, Fin.prod_univ_two]
    have hp0 : recordOddPrimes 0 0 = 5 := by decide
    have hp1 : recordOddPrimes 0 1 = 43 := by decide
    have hd0 : recordOddDepths 0 0 = 3 := by decide
    have hd1 : recordOddDepths 0 1 = 3 := by decide
    have hidx : recordOddIndex 0 = 6 := by decide
    have hr6 : componentRoots 6 = 215 := by decide
    have hcd6 : componentDepths 6 = 3 := by decide
    rw [hp0, hp1, hd0, hd1, hidx, componentBases, hr6, hcd6]
    norm_num
  · have h1 : (⟨0 + 1, hn⟩ : Fin 2) = 1 := rfl
    have hidx : recordOddIndex 1 = 7 := by decide
    rw [h1, recordOddDepths_one, hidx, componentBases_seven]
    exact odd437_prod_mod odd437Depth
  · omega

theorem recordOdd_free_factor (j : Fin 2) :
    (∏ i, recordOddPrimes j i ^ recordOddDepths j i) = recordOddFree j := by
  rcases j with ⟨_ | _ | n, hn⟩
  · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [h0, Fin.prod_univ_two]
    have hp0 : recordOddPrimes 0 0 = 5 := by decide
    have hp1 : recordOddPrimes 0 1 = 43 := by decide
    have hd0 : recordOddDepths 0 0 = 3 := by decide
    have hd1 : recordOddDepths 0 1 = 3 := by decide
    rw [hp0, hp1, hd0, hd1, recordOddFree_zero]
    norm_num
  · have h1 : (⟨0 + 1, hn⟩ : Fin 2) = 1 := rfl
    rw [h1, recordOddDepths_one, recordOddFree_one]
    exact odd437_prod_free odd437Depth
  · omega

/-- Construct either record odd component from its correlated low support. -/
theorem record_odd_interval_alphabet (j : Fin 2) (S : Finset (RecordOddWord j))
    (left width : RecordOddWord j → ℝ)
    (hgeometry : ∀ a ∈ S, 0 ≤ left a ∧ 0 < width a ∧ width a < 1 ∧
      left a + width a ≤ 1)
    (horder : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∀ i, PrimeLowRelated (recordOddPrimes j i) (recordOddDepths j i) (a i) (b i)) →
      left a + width a ≤ left b) :
    ∃ (C : Finset ℤ) (a w : ℤ → ℝ),
      C.card = S.card * recordOddFree j ∧
      (∀ x ∈ C, 0 ≤ x ∧ x < componentBases (recordOddIndex j)) ∧
      (∀ x ∈ C, 0 ≤ a x ∧ 0 < w x ∧ w x < 1 ∧ a x + w x ≤ 1) ∧
      IntervalOrderedModulo C (componentBases (recordOddIndex j)) a w ∧
      ∀ f : ℝ, (∑ x ∈ C, (w x) ^ f) =
        (recordOddFree j : ℕ) * ∑ x ∈ S, (width x) ^ f := by
  have h := odd_prime_interval_lift (recordOddPrimes j) (recordOddDepths j)
    (recordOddPrimes_prime j) (recordOddPrimes_pos j) (recordOddPrimes_coprime j)
    S left width hgeometry horder
  simpa only [recordOdd_modulus, recordOdd_free_factor] using h

/-- The record exponent with both odd prime-coordinate expansions discharged.
The supplied odd hypotheses refer only to the low supports. -/
theorem target_exponent_of_odd_low_supports
    (S : (j : Fin 2) → Finset (RecordOddWord j))
    (left width : (j : Fin 2) → RecordOddWord j → ℝ)
    (hgeometry : ∀ j, ∀ a ∈ S j, 0 ≤ left j a ∧ 0 < width j a ∧ width j a < 1 ∧
      left j a + width j a ≤ 1)
    (horder : ∀ j, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
      (∀ i, PrimeLowRelated (recordOddPrimes j i) (recordOddDepths j i) (a i) (b i)) →
      left j a + width j a ≤ left j b)
    (hmoment : ∀ j,
      (componentBases (recordOddIndex j) : ℝ) ^ targetExponent ≤
        (recordOddFree j : ℕ) *
          ∑ x ∈ S j, (width j x) ^ (componentPowers (recordOddIndex j)))
    (CB : Finset ℤ) (aB wB : ℤ → ℝ)
    (hCB : ∀ x ∈ CB, 0 ≤ x ∧ x < componentBases 8)
    (hgeomB : ∀ x ∈ CB, 0 ≤ aB x ∧ 0 < wB x ∧ wB x < 1 ∧ aB x + wB x ≤ 1)
    (horderB : IntervalOrderedModulo CB (componentBases 8) aB wB)
    (hmomentB : (componentBases 8 : ℝ) ^ targetExponent ≤
      ∑ x ∈ CB, (wB x) ^ (componentPowers 8)) :
    LowerBoundExponent targetExponent := by
  classical
  have hodd (j : Fin 2) := record_odd_interval_alphabet j (S j) (left j) (width j)
    (hgeometry j) (horder j)
  choose Co ao wo hcard hcan hgeom hord hmom using hodd
  let C : Fin 3 → Finset ℤ := Fin.append Co (fun _ : Fin 1 => CB)
  let a : Fin 3 → ℤ → ℝ := Fin.append ao (fun _ : Fin 1 => aB)
  let w : Fin 3 → ℤ → ℝ := Fin.append wo (fun _ : Fin 1 => wB)
  have hbindex (j : Fin 1) : Fin.natAdd 6 (Fin.natAdd 2 j) = (8 : Fin 9) := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  apply target_exponent_of_three_interval_certificates C a w
  · intro i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · simpa [C, recordOddIndex] using hcan j
    · rw [hbindex]
      simpa only [C, Fin.append_right] using hCB
  · intro i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · simpa [C, a, w] using hgeom j
    · simpa [C, a, w] using hgeomB
  · intro i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · simpa [C, a, w, recordOddIndex] using hord j
    · rw [hbindex]
      simpa only [C, a, w, Fin.append_right] using horderB
  · intro i
    refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
    · simpa [C, w, hmom, recordOddIndex] using hmoment j
    · rw [hbindex]
      simpa only [C, w, Fin.append_right] using hmomentB

end Sarkozy
