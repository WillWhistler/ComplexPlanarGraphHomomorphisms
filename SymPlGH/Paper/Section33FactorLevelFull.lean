module

public import SymPlGH.Hardness.Ordinary.Channel.FactorLevel

/-!
# Lemma 33.7 (tests at a factor), as printed

If the tests hold at a matrix (a level `Top` of the channel at `H`), they hold at every tensor
factor `U` of it: there is a level at `U` whose insertable matrices are exactly the matrices
whose extensions `X ⊗ I` are insertable at `H`.

* `Factor.level_full`: **Lemma 33.7**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Lemma 33.7 (tests at a factor)**, as printed. Let the tests hold at `H` (a level `Top` of
the channel with `Top.H = H`, on a nonempty set of indices), and let `U` be a tensor factor of
`H` (`F : Factor Top α`, `U = F.form.U`). Then the tests hold at `U`: there is a level `Lv` of the
channel with `Lv.H = U` whose insertable matrices are exactly the matrices `X` whose extension
`X ⊗ I` (`F.lift X`) is insertable at `H`. -/
theorem Factor.level_full [Nonempty ι] {Top : ChannelLevel ι} {α : Type} [Fintype α]
    [DecidableEq α] (F : Factor Top α) :
    ∃ Lv : ChannelLevel α, Lv.H = F.form.U ∧ ∀ X : Matrix α α ℝ, Lv.Av X ↔ Top.Av (F.lift X) := by
  have : Nonempty α := ⟨(F.form.φ (Classical.arbitrary ι)).1⟩
  exact ⟨F.level_core, rfl, fun _ => Iff.rfl⟩

/-- **Lemma 33.7 (tests at a factor).** The printed statement: `Factor.level_full`. -/
alias Factor.level := Factor.level_full

end SymPlGH.Hardness.Ordinary.Channel
