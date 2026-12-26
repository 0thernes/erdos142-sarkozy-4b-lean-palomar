module

public import Sarkozy.Odd437MomentChunks.Chunk003

@[expose] public section
set_option backward.privateInPublic true

/-!
# Certified real-power moment of the (19,23) outer-schedule width histogram

The 3,618 distinct widths cover all 3,645 outer-schedule points at
component power `f_7 = 681594816835784747804036 / 10^25`.
-/

namespace Sarkozy.Odd437

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private noncomputable def momentBlocks : List MomentBlock := [
  (MomentChunk000.histogram, 79150403031283909258478318),
  (MomentChunk001.histogram, 79973009384458976290951898),
  (MomentChunk002.histogram, 80473979126641592822491322),
  (MomentChunk003.histogram, 88902911040844156883823891),
  (MomentChunk004.histogram, 82988009025406741326530768),
  (MomentChunk005.histogram, 82174348788475990197651251),
  (MomentChunk006.histogram, 82465821719930292367415610),
  (MomentChunk007.histogram, 82715340388092542723755329),
  (MomentChunk008.histogram, 83064279740541799764987257),
  (MomentChunk009.histogram, 84057315162534113645103013),
  (MomentChunk010.histogram, 84381928868905225814827004),
  (MomentChunk011.histogram, 84020513990803706856984953),
  (MomentChunk012.histogram, 84445964491708172635367614),
  (MomentChunk013.histogram, 84716438230132100200060222),
  (MomentChunk014.histogram, 84920907607946499392542362),
  (MomentChunk015.histogram, 85178085374188514549010999),
  (MomentChunk016.histogram, 85696255708909545280994777),
  (MomentChunk017.histogram, 86084081576379809214387136),
  (MomentChunk018.histogram, 87704540861311439926996995),
  (MomentChunk019.histogram, 86884678647504896304212952),
  (MomentChunk020.histogram, 87940883710232866878221695),
  (MomentChunk021.histogram, 89102661612166012326639086),
  (MomentChunk022.histogram, 88513585123597167608152237),
  (MomentChunk023.histogram, 89010572545754017970110223),
  (MomentChunk024.histogram, 89680040483793109588333562),
  (MomentChunk025.histogram, 90593223329053454580725794),
  (MomentChunk026.histogram, 93513665132828414886525438),
  (MomentChunk027.histogram, 95864137547891884472670828),
  (MomentChunk028.histogram, 27026891160275681332251771)]

/-- All 3,618 distinct widths, sorted increasingly, with exact multiplicities. -/
noncomputable def momentHistogram : List (ℕ × ℕ) := momentBlocks.flatMap Prod.fst

private theorem blocks_lower :
    ∀ b ∈ momentBlocks, (b.2 : ℝ) / 1000000000000000000000000 ≤
      (b.1.map (fun wc => (wc.2 : ℝ) *
        ((wc.1 : ℝ) / 10000000000000000) ^
          (681594816835784747804036 / 10000000000000000000000000 : ℝ))).sum := by
  simp only [momentBlocks, List.forall_mem_cons]
  exact ⟨MomentChunk000.lower_bound,
    MomentChunk001.lower_bound,
    MomentChunk002.lower_bound,
    MomentChunk003.lower_bound,
    MomentChunk004.lower_bound,
    MomentChunk005.lower_bound,
    MomentChunk006.lower_bound,
    MomentChunk007.lower_bound,
    MomentChunk008.lower_bound,
    MomentChunk009.lower_bound,
    MomentChunk010.lower_bound,
    MomentChunk011.lower_bound,
    MomentChunk012.lower_bound,
    MomentChunk013.lower_bound,
    MomentChunk014.lower_bound,
    MomentChunk015.lower_bound,
    MomentChunk016.lower_bound,
    MomentChunk017.lower_bound,
    MomentChunk018.lower_bound,
    MomentChunk019.lower_bound,
    MomentChunk020.lower_bound,
    MomentChunk021.lower_bound,
    MomentChunk022.lower_bound,
    MomentChunk023.lower_bound,
    MomentChunk024.lower_bound,
    MomentChunk025.lower_bound,
    MomentChunk026.lower_bound,
    MomentChunk027.lower_bound,
    MomentChunk028.lower_bound, by intro x hx; cases hx⟩

private theorem blocks_lower_sum :
    (momentBlocks.map Prod.snd).sum = 2431244473411592635100204305 := by
  decide +kernel

/-- The actual histogram meets the explicit scalar target moment bound. -/
theorem moment_histogram_lower_bound :
    (2431244473411592635100204305 / 1000000000000000000000000 : ℝ) ≤
      (momentHistogram.map (fun wc => (wc.2 : ℝ) *
        ((wc.1 : ℝ) / 10000000000000000) ^
          (681594816835784747804036 / 10000000000000000000000000 : ℝ))).sum := by
  have h := moment_blocks_lower momentBlocks blocks_lower
  rw [blocks_lower_sum] at h
  simpa only [momentHistogram, Nat.cast_ofNat] using h

end Sarkozy.Odd437
