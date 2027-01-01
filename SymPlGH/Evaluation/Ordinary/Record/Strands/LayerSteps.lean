module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The witness steps at the caps of whole layers

Lemmas 17.26 and 17.24 (a tree is evaluated by); Lemma 12.8. The caps of one layer of the
product start join the input word of the layer to its bent copy: they are the nested identity caps of a
block of `2k` slots, `k` the number of input strands of the layer (`nestedAt_layer`). The witness caps
the input word of each layer at once (`witnessStepsLayer`): a layer with input strands gives one positive
cap step on its block, a layer without input strands the empty step. So the step states of the witness
are the states between layers (`layerStart`), in which every letter is either uncapped or capped with all
its strands. With the family memberships of their squared norms and of the kernels of the layer caps,
every step satisfies the cap rule facts (`capStepFacts_layer`), and for the compiled layers the support
chain runs from the product relation of the blocks of the guarded groups to the support of the record
(`witnessFacts_compiledLayer`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Core SymPlGH.Problem.CaiChen SymPlGH.Algorithm.BlockFrame
open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Record

section Layers

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- The numbers of input strands of the layers. -/
def layerKs (Ls : List (LayerT m R)) : List ℕ := Ls.map fun ℓ => ℓ.2.1

/-- The number of caps before the caps of the `j`-th layer. -/
def layerStart (Ls : List (LayerT m R)) (j : ℕ) : ℕ := ((layerKs Ls).take j).sum

/-- The first slot of the block of the `j`-th layer cap, read off its first cap. -/
def layerSlot (Ls : List (LayerT m R)) (j : ℕ) : ℕ :=
  ((((capsT idLetter Ls).drop (layerStart Ls j)).take 1).map fun e => e.1.2.1).sum + 1 - (layerKs Ls).getD j 0

end Layers

/-! ## The cap rule facts at the layer caps -/

section Facts

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)
  (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (Ls : List (LayerT m R)) {n : ℕ}

end Facts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
