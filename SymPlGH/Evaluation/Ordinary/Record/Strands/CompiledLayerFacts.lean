module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledStepsProgram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap rule facts of the compiled template at the layer caps

See Lemmas 17.26, 17.27 and 12.8. For the compiled layers of a
list of admissible groups running from `[A]` to the empty word, read with the standard configurations,
and for a closed record family containing the squared norms of the states between layers and the
kernels of the layer caps (`witnessFacts_compiledLayer`):
* the blocks of the guarded groups partition the readers;
* the support before the `j`-th layer cap is where the state between the first `j` layers and the rest is
  nonzero; it starts at the product relation of the blocks of the guarded groups and ends where the strand
  value of the compiled template is nonzero;
* every layer cap satisfies `CapStepFacts` for the common Mal'tsev operation of the family.
A role reads at most two letters and every letter has at most eight strands, so a layer cap acts on at
most thirty-two slots and the classes of the cap rule take at most `sd ^ 32` values.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Algorithm.BlockFrame SymPlGH.Evaluation.Odd.Record
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.States

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters]
  {m R D : ℕ} [NeZero m] [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R)) (cfg : ConfigRule N W)
  {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
