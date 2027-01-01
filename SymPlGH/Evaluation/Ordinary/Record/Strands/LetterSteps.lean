module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FamilySteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessWidth
public import SymPlGH.Evaluation.Ordinary.Record.LetterCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The witness steps at the caps of whole letters

Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the outer
words), Lemma 17.24 (a tree is evaluated by), Lemma 12.8. A cap of the tree
removes one edge: on strands, the `g` strands of a letter and of its dual are capped together, innermost first
(`NestedAt`: the caps from the `c`-th on are the nested identity caps of a block of `2g` slots at `q`). Then the
state after the letter cap is the state before it with the block capped (`stepState_nested`), and the step is a
positive cap step on the block: the reduced operator `M_z` of the state on the block (`stepML`) is a Gram matrix, it
vanishes exactly with the state (`stepML_eq_zero_iff`), the next state vanishes exactly when
`Σ_{x, y} M_z(x xʳ, y yʳ)` does (`stepState_nested_eq_zero_iff`), and the comparison template on the block has the
value `tr(M_a M_b)` (`stepCompareL_eq`). With the family memberships of the squared norms before and after the letter
cap and of the kernel `tr(M_a M_b)` (`stepKernelL`), the cap rule facts hold at the letter cap
(`capStepFacts_stepL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Core SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Summation
open scoped ComplexOrder

/-! ## Caps of strand programs -/

section Moves

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

end Moves

/-! ## Letter caps of template layers -/

section Nested

variable {m R D : ℕ} [NeZero R] [NeZero D] (idLetter : Fin m)

end Nested

section StepPositive

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)

/-- **The reduced operator of the step state on the block of a letter cap.** -/
def stepML (Ls : List (LayerT m R)) (c g q : ℕ) (a : List (Fin D)) :
    Matrix (Fin (g + g) → Fin d) (Fin (g + g) → Fin d) L.K :=
  redOpW σ q (g + g) (stepW idLetter Ls c - q - (g + g)) (stepState idLetter L par T tab Ls c a)

variable (hid : T idLetter = 1)
include hid

variable (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
include hι

end StepPositive

/-! ## The family facts at a letter cap -/

section FamilySteps

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K)
  (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (Ls : List (LayerT m R)) {n : ℕ}

/-- **The kernel of a letter cap** on doubled tuples: `tr(M_a M_b)` of the reduced operators on the block. -/
def stepKernelL (c g q : ℕ) (u : Fin (n + n) → Fin D) : L.K :=
  (stepML idLetter L par T tab σ Ls c g q (List.ofFn fun i => u (Fin.castAdd n i)) *
    stepML idLetter L par T tab σ Ls c g q (List.ofFn fun i => u (Fin.natAdd n i))).trace

end FamilySteps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
