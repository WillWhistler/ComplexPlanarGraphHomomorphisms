module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTensorOutputs

/-!
# The outer words of the word subdivisions at the trivial condition

Lemma 14.37 (the enlarged recursion). The outer words of every word subdivision
satisfy the trivial condition on their letters (`stripOuterLetters_true`), so every consequence of the enlarged form
that does not mention the condition (such as the first arms of the composites met by the walk of an island core,
`coreReached_first`) holds at it with no hypothesis on the outer words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CompressedExpansion WordProgram)

/-- **The outer words of the word subdivisions satisfy the trivial condition.** -/
theorem stripOuterLetters_true {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
    (stripL : ℕ → Bool) : StripOuterLetters X ws (fun _ => True) stripL := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

end SymPlGH.Evaluation.Odd.Record
