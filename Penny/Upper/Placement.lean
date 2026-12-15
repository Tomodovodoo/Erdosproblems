module

public import Penny.Upper.Cell
public import Penny.Upper.Lattice

@[expose] public section

namespace Penny.Example

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- All representatives and all their integer translates form a packing. -/
theorem placed : Valid u v cell := by
  constructor <;> decide +kernel

end Penny.Example
