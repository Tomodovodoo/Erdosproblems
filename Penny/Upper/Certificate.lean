module

public import Penny.Upper.Pieces
public import Penny.Upper.Placement

@[expose] public section

namespace Penny.Example
set_option autoImplicit false
set_option maxRecDepth 8192

set_option maxHeartbeats 0

theorem block_0 : piece0.check := by decide +kernel
theorem block_1 : piece1.check := by decide +kernel
theorem block_2 : piece2.check := by decide +kernel
theorem block_3 : piece3.check := by decide +kernel
theorem block_4 : piece4.check := by decide +kernel
theorem block_5 : piece5.check := by decide +kernel
theorem block_6 : piece6.check := by decide +kernel
theorem block_7 : piece7.check := by decide +kernel
theorem block_8 : piece8.check := by decide +kernel
theorem block_9 : piece9.check := by decide +kernel
theorem block_10 : piece10.check := by decide +kernel
theorem block_11 : piece11.check := by decide +kernel
theorem block_12 : piece12.check := by decide +kernel

theorem weights : pieces.all Piece.check := by
  simp only [pieces, List.all_cons, List.all_nil, Bool.and_eq_true,
    block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7, block_8, block_9, block_10, block_11, block_12, and_self]

theorem certificate : Certificate cell u v labels pieces 442 138 where
  valid := placed
  count := by decide +kernel
  points := by decide +kernel
  contacts := by decide +kernel
  matching := by decide +kernel
  locals := weights
  budget := by decide +kernel

end Penny.Example
