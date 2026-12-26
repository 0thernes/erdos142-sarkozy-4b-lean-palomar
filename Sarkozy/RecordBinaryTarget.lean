module

public import Sarkozy.BinaryRealData
public import Sarkozy.OddTarget

@[expose] public section
set_option backward.privateInPublic true

/-!
# The record binary component from its finite recursive certificate

The exact 25-state policy and positive vector are fixed. The general recursive
construction discharges all expanded-alphabet hypotheses. This interface takes
25 real-power row inequalities and one scalar logarithmic depth comparison;
`BinaryRows` and `BinaryDepth` prove them. `Sarkozy.FullTarget` uses the resulting
binary certificate in the unconditional lower bound.
-/

namespace Sarkozy
namespace RecordBinary

open scoped BigOperators

def rationalVector : Fin 25 → ℚ :=
  ![349616241122713309993381857698748642680082791/500000000000000000000000000000000000000000000,
    1,
    6475153859998315765600395886099670735510311/8000000000000000000000000000000000000000000,
    969164452895441881286279008163056801986238631/1000000000000000000000000000000000000000000000,
    193784180547724523599922498152235713323007371/200000000000000000000000000000000000000000000,
    216255951457155191866471690684888478019455489/250000000000000000000000000000000000000000000,
    959584800325537761931392163570055703023917107/1000000000000000000000000000000000000000000000,
    884849660726822719400881755175110795452090299/1000000000000000000000000000000000000000000000,
    349616519012617998726298512142585938971462927/500000000000000000000000000000000000000000000,
    349616469077791869750056511499338138218539079/500000000000000000000000000000000000000000000,
    803814671216162188427656573780715681308725799/1000000000000000000000000000000000000000000000,
    39178154701947217707013971348597576671427921/40000000000000000000000000000000000000000000,
    820202264028697335742998379225142352058787961/1000000000000000000000000000000000000000000000,
    409408100449693784304562976100011298318323157/500000000000000000000000000000000000000000000,
    60160131839105368544759673114530130119332803/62500000000000000000000000000000000000000000,
    431293274659104794697493235522541038363166031/500000000000000000000000000000000000000000000,
    862080627956844769464173776377210106074633299/1000000000000000000000000000000000000000000000,
    484776189934648836382623636298505195879613181/500000000000000000000000000000000000000000000,
    108044911433850907412244206943327851107551203/125000000000000000000000000000000000000000000,
    941159104996026763790057737328780059928238987/1000000000000000000000000000000000000000000000,
    940189905586148621128294900886376026540272169/1000000000000000000000000000000000000000000000,
    868829598133463592185135708556973871127838061/1000000000000000000000000000000000000000000000,
    1420542133849319669287281257589570129425839/1600000000000000000000000000000000000000000,
    94024808551973585102695762513290565163427241/100000000000000000000000000000000000000000000,
    869026327327742470586155390677141850017004063/1000000000000000000000000000000000000000000000]

noncomputable def vector (s : Fin 25) : ℝ := rationalVector s

noncomputable def growth : ℝ := 71506917659268356018613040201410181629/25000000000000000000000000000000000000

def depth : ℕ := 10000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rationalVector_pos : ∀ s, 0 < rationalVector s := by decide +kernel

theorem vector_pos (s : Fin 25) : 0 < vector s := by
  exact Rat.cast_pos.mpr (rationalVector_pos s)

theorem vector_root : vector 1 = 1 := by norm_num [vector, rationalVector]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rational_seed_bound : ∀ s, (1/4 : ℚ)*rationalVector s ≤
    rationalPolicy.hi s (rationalPolicy.seed s)-rationalPolicy.lo s (rationalPolicy.seed s) := by
  decide +kernel

theorem seed_bound (s : Fin 25) : (1/4 : ℝ)*vector s ≤
    policy.hi s (policy.seed s)-policy.lo s (policy.seed s) := by
  change (1/4 : ℝ)*(rationalVector s : ℝ) ≤
    (rationalPolicy.hi s (rationalPolicy.seed s) : ℝ) -
    (rationalPolicy.lo s (rationalPolicy.seed s) : ℝ)
  have h : ((1/4*rationalVector s : ℚ) : ℝ) ≤
      ((rationalPolicy.hi s (rationalPolicy.seed s)-
        rationalPolicy.lo s (rationalPolicy.seed s) : ℚ) : ℝ) :=
    Rat.cast_le.mpr (rational_seed_bound s)
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub] at h
  exact h

/-- Exactly the 25 growth-row inequalities checked by the numerical certificate. -/
def Rows : Prop := ∀ s, growth*vector s ≤
  ∑ r ∈ policy.branches s, (policy.scale s r)^(componentPowers 8)*vector (policy.child s r)

/-- The fixed-depth comparison, with the deliberately weakened initialization
constant 1/4 instead of the largest certified constant. -/
def DepthCondition : Prop :=
  targetExponent*(depth : ℝ)*Real.log 4 ≤ Real.log (1/4 : ℝ) +
    ((depth-1 : ℕ) : ℝ)*Real.log growth - (componentPowers 8)*Real.log 2

/-- The binary base, kept symbolic: the kernel never evaluates `4^depth`. -/
theorem component_base : componentBases 8 = 4^depth := by
  have hbase : componentBases 8 = componentRoots 8 ^ (2 * componentDepths 8) :=
    componentBases.eq_1 8
  have hroot : componentRoots 8 = 2 := rfl
  have hdepth : componentDepths 8 = depth := rfl
  rw [hbase, hroot, hdepth, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]

theorem component_base_int : (componentBases 8 : ℤ) = (4 : ℤ)^depth := by
  exact_mod_cast component_base

theorem component_base_real : (componentBases 8 : ℝ) = (4 : ℝ)^depth := by
  exact_mod_cast component_base

/-- The full binary alphabet is constructed from the actual finite policy.
No canonical digits, ordering, window validity, or moment-growth assertion is
supplied as an expanded-alphabet hypothesis. -/
theorem interval_certificate (hrows : Rows) (hdepth : DepthCondition) :
    ∃ (C : Finset ℤ) (start width : ℤ → ℝ),
      (∀ x ∈ C, 0 ≤ x ∧ x < componentBases 8) ∧
      (∀ x ∈ C, 0 ≤ start x ∧ 0 < width x ∧ width x < 1 ∧
        start x+width x ≤ 1) ∧
      IntervalOrderedModulo C (componentBases 8) start width ∧
      (componentBases 8 : ℝ)^targetExponent ≤
        ∑ x ∈ C, (width x)^(componentPowers 8) := by
  obtain ⟨C,start,width,σ,hσ,hcan,hgeom,horder,hmoment⟩ :=
    BinaryAlphabet.root_interval_certificate policy policy_valid
      (componentPowers 8) (1/4) growth targetExponent vector 1 depth
      (by decide)
      (by change (1549215518965571548218437/10000000000000000000000000 : ℝ) ≤ 1; norm_num)
      (by norm_num)
      (by norm_num [growth]) vector_root seed_bound hrows hdepth
  refine ⟨C,start,width,?_,?_,?_,?_⟩
  · simpa only [component_base_int] using hcan
  · intro x hx
    obtain ⟨ha,hwlo,hwhi,hend⟩ := hgeom x hx
    exact ⟨ha,hσ.trans_le hwlo,by linarith,hend⟩
  · simpa only [component_base_int] using horder
  · simpa only [component_base_real] using hmoment

end RecordBinary
end Sarkozy
