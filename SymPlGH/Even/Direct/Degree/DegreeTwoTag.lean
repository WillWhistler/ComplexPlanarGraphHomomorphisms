module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten

/-!
# The writer of the degree-two move

See Section 10. The writer of tag 0 on a written state splits on the
neighbours of the degree-two vertex `z`: when the COPY node of `x` (before `z` in the black face) has one
leg, `x` has degree two and the two stems contract (`tag0WriteB`); otherwise, when the COPY node of `x'`
has one leg, the same with `x'` (`tag0WriteC`); otherwise the connection is passed, cleared and fused
(`tag0WriteA`). The new ribbons of the pass and of the clearings are named `b, b + 3, b + 6, …` from a
base `b` above every ribbon of the drawing (`freshName`); on a state the base is `MacroState.freshBase`,
above every ribbon of the drawing and of the wiring record, in the residue class `2 (mod 3)`.

* `freshName`, `freshChain`, `chainMiddles_last`.
* `ReplayTable.tag0Write`, `ReplayTable.tag0Write_value`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The `k`-th new name from the base `b` (`MacroState.freshBase` at the state level). -/
def freshName (b : ℕ) (k : ℕ) : ℕ := b + 3 * k

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

end SymPlGH.Record.Direct
