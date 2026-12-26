module

public import Sarkozy.OddOrderChunks437.Chunk02

@[expose] public section
set_option backward.privateInPublic true

/-! Kernel checks (`sourceCheck` + `fastStrictTargetCheck`) for rows 3072 through 3644. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Sarkozy.OddOrder437

open OddOrder

noncomputable section

theorem source_chunk_24 :
    allIndexed (sourceCheck 19 23 3 2 G19 G23 endpointTable) 3072
      ((rows.drop 3072).take 128) = true := by
  decide +kernel

theorem target_chunk_24 :
    allIndexed (fastStrictTargetCheck 3645 19 23 3 2 G19 G23 endpointTable) 3072
      ((rows.drop 3072).take 128) = true := by
  decide +kernel

theorem source_chunk_25 :
    allIndexed (sourceCheck 19 23 3 2 G19 G23 endpointTable) 3200
      ((rows.drop 3200).take 128) = true := by
  decide +kernel

theorem target_chunk_25 :
    allIndexed (fastStrictTargetCheck 3645 19 23 3 2 G19 G23 endpointTable) 3200
      ((rows.drop 3200).take 128) = true := by
  decide +kernel

theorem source_chunk_26 :
    allIndexed (sourceCheck 19 23 3 2 G19 G23 endpointTable) 3328
      ((rows.drop 3328).take 128) = true := by
  decide +kernel

theorem target_chunk_26 :
    allIndexed (fastStrictTargetCheck 3645 19 23 3 2 G19 G23 endpointTable) 3328
      ((rows.drop 3328).take 128) = true := by
  decide +kernel

theorem source_chunk_27 :
    allIndexed (sourceCheck 19 23 3 2 G19 G23 endpointTable) 3456
      ((rows.drop 3456).take 128) = true := by
  decide +kernel

theorem target_chunk_27 :
    allIndexed (fastStrictTargetCheck 3645 19 23 3 2 G19 G23 endpointTable) 3456
      ((rows.drop 3456).take 128) = true := by
  decide +kernel

theorem source_chunk_28 :
    allIndexed (sourceCheck 19 23 3 2 G19 G23 endpointTable) 3584
      ((rows.drop 3584).take 128) = true := by
  decide +kernel

theorem target_chunk_28 :
    allIndexed (fastStrictTargetCheck 3645 19 23 3 2 G19 G23 endpointTable) 3584
      ((rows.drop 3584).take 128) = true := by
  decide +kernel

end

end Sarkozy.OddOrder437
