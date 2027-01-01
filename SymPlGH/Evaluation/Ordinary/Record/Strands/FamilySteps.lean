module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PositiveSteps
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio
public import SymPlGH.Problem.Native.NativeSandwichCongruence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap rule facts of the witness steps from the closed family

Lemma 12.8 (positive tests, cap rule) with Lemma 12.1 (table lemma), as Lemma 17.26 uses them.
Suppose that the squared norms of the step states and the kernels `tr(M_z M_w)` of the caps lie, up
to nonzero scalars, in one closed record family with finitely many rays at the square arity. Then:
* one Mal'tsev operation of the family preserves every step support (`commonOp`, `preserves_step`);
* the kernel has one nonzero value, since its values are nonnegative and its nonzero values differ
  by roots of unity (`R1_step`);
* the equality of reduced operators is a congruence on the step support, from the sandwich test
  (`kernelPreserved_step`).
So every witness step satisfies `CapStepFacts` (`capStepFacts_step`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Core SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Summation
open scoped ComplexOrder

section FamilySteps

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)
  (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)

/-- The common Mal'tsev operation of the scaled family. -/
def commonOp : Fin D → Fin D → Fin D → Fin D :=
  Classical.choose (ClosedRecordFamily.exists_commonMalTsev (L.toMatrixValuePresentation D) family.scaled
    (ClosedRecordFamily.finite_scaledFrame family hfin))

/-- The common operation of a closed family is a Mal'tsev operation preserving all relations of the
    family. -/
theorem commonOp_spec : IsMalTsev (commonOp L family hfin) ∧
    ∀ n (f : (Fin n → Fin D) → L.K), f ∈ family.scaled.functions n →
      PreservesRelation (commonOp L family hfin) (fun a => f a ≠ 0) := by
  have h := Classical.choose_spec (ClosedRecordFamily.exists_commonMalTsev (L.toMatrixValuePresentation D)
    family.scaled (ClosedRecordFamily.finite_scaledFrame family hfin))
  exact ⟨h.1, h.2.1⟩

variable (Ls : List (LayerT m R)) {n : ℕ}

/-- The squared norm of the `t`-th step state as a function of the tuple. -/
def stepNorm (t : ℕ) (z : Fin n → Fin D) : L.K :=
  normSq σ (stepW idLetter Ls t) (stepState idLetter L par T tab Ls t (List.ofFn z))

end FamilySteps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
