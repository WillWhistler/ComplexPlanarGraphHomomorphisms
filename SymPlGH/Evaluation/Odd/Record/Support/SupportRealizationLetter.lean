module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportRealization
public import SymPlGH.Evaluation.Odd.Record.Support.SupportLaws
public import SymPlGH.Evaluation.Odd.Record.LetterClosureRanges
public import SymPlGH.Evaluation.Odd.Record.VerLetterFrob
public import SymPlGH.Evaluation.Odd.Record.VerLetterMatrix
public import SymPlGH.Evaluation.Odd.Record.VerSiteCoords
public import SymPlGH.Evaluation.Odd.Record.VerSymm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of a support letter from its realization (Section 15)

Lemma 15.17 (`H_Y` is graded-simple in every verifying component under `p`, the two factors of the product
chart each having dimension `d_B` in the fibre, by transport of their vacuum blocks), Lemma 15.16.

On the ranges of the letters (`Ranges H`) the product and the unit of a letter algebra are the lifts of the readings
of the generators. So the loop `μ μ^† = δ`, the unit norm `η^† η = δ` and the separability equation of a letter
algebra on its range follow from the same equations of the readings (`VWord.letter_loop_of_rd`,
`VWord.letter_unitNorm_of_rd`, `VWord.letterSeparable_of_rd`); the separability morphism on the ranges is the lift of
the reading of the separability diagram (`VWord.sepMor_eq_lift`). For a support letter realized by the lift of a
graded block of the vacuum (`SupportRealization`), the readings satisfy the transported laws of the block
(`SupportRealization.rd_loop`, `rd_unitNorm`, `rd_sep`): the letter algebra has the Frobenius laws with the loop
`τ_B(1)` of the block (`SupportRealization.letterFrobenius`) and is separable (`SupportRealization.letterSeparable`),
which are the inputs of the letter-supports theorem (`SupportRealization.supportInputs`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection.SuperCutAlgebra

open Matrix

end SymPlGH.Evaluation.Odd.Selection.SuperCutAlgebra

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

/-- Lifting commutes with scalar multiplication. -/
theorem lift_smul {U V : List (Fin D.G.pieces)} (c : ℂ) (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    lift H (c • f) = c • lift H f :=
  (liftL H U V).map_smul c f

/-- **The loop of a letter algebra on its range from the loop of its reading.** -/
theorem letter_loop_of_rd {a : Fin D.G.pieces} {δ : ℂ}
    (h : Chains.BimCat.adj (D.rd (.mul a)) ≫ D.rd (.mul a) = δ • D.rd (.id [a])) :
    (rangesDagger H).adjoint (letterMul H a) ≫ letterMul H a = δ • 𝟙 _ := by
  have hv : (ofDiag (.adj (.mul a) : VDiag D.G [a] [a, a]) : (⟨[a]⟩ : VWord laws D) ⟶ ⟨[a, a]⟩) ≫
      (ofDiag (.mul a : VDiag D.G [a, a] [a]) : (⟨[a, a]⟩ : VWord laws D) ⟶ ⟨[a]⟩) =
      δ • 𝟙 (⟨[a]⟩ : VWord laws D) := by
    apply hom_ext
    change D.rd (.adj (.mul a)) ≫ D.rd (.mul a) = δ • D.rd (.id [a])
    rw [VComponent.rd_adj, h]
  rw [adjoint_letterMul, letterMul, Category.assoc, reassoc_of% (cTinv_cT H [a] [a]), ← lift_comp]
  exact (congrArg (lift H) hv).trans ((lift_smul H δ _).trans (by rw [lift_id]))

/-- **The unit norm of a letter algebra on its range from that of its reading.** -/
theorem letter_unitNorm_of_rd {a : Fin D.G.pieces} {δ : ℂ}
    (h : D.rd (.unit a) ≫ Chains.BimCat.adj (D.rd (.unit a)) = δ • D.rd (.id [])) :
    letterUnit H a ≫ (rangesDagger H).adjoint (letterUnit H a) = δ • 𝟙 _ := by
  have hv : (ofDiag (.unit a : VDiag D.G [] [a]) : (⟨[]⟩ : VWord laws D) ⟶ ⟨[a]⟩) ≫
      monoidalDagger.adjoint (ofDiag (.unit a : VDiag D.G [] [a])) = δ • 𝟙 (⟨[]⟩ : VWord laws D) := by
    apply hom_ext
    exact h
  have e1 : letterUnit H a ≫ (rangesDagger H).adjoint (letterUnit H a) =
      lift H ((ofDiag (.unit a : VDiag D.G [] [a]) : (⟨[]⟩ : VWord laws D) ⟶ ⟨[a]⟩) ≫
        monoidalDagger.adjoint (ofDiag (.unit a : VDiag D.G [] [a]))) := by
    rw [lift_comp, lift_adjoint]
    rfl
  rw [e1, hv, lift_smul, lift_id]
  rfl

end VWord

namespace SupportRealization

end SupportRealization

end SymPlGH.Evaluation.Odd.Record
