module

public import SymPlGH.Evaluation.Odd.Record.VerLetterUnit
public import SymPlGH.Evaluation.Odd.Record.LetterFrobMap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Frobenius law of a letter algebra on its range

See Section 15.

The Frobenius law `(M ⊗ Q)(Q ⊗ M^*) = M^* M` of the compressed product (`compressedMul_frob`) is an equation of
the uncut readings of two diagrams; the reading cut by a component is the cut of the uncut reading (`phys_cut`), so
the diagrams `(mul a ⊗ id [a]) ∘ (id [a] ⊗ mul a^*)` and `mul a^* ∘ mul a` read the same (`phys_letter_frob`; both
carry the square of the real scale of the piece). In the
verification category this is `ofDiag_frob`, and the lift to the ranges carries it to the Frobenius law of
`LetterFrobenius` (`letterFrobenius_frob`), as for every letter algebra of a realization of the lists of letters
(`Pair.ListRealization.rangeMul_frob`: the identifications `cT` of the two splittings of `[a, a, a]` agree up to the
associator, and the adjoint of `letterMul = cT ≫ lift (mul a)` is `lift (mul a)^* ≫ cT^{-1}`,
`adjoint_letterMul`).
-/

noncomputable section
set_option autoImplicit false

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

section Diagram

variable {G : VGens R} (hG : G.Laws laws) {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e)
  (hes : R.star e = e) (hep : PassesWords (laws := laws) G e) (a : Fin G.pieces) (snake : R.Snake)
  (hmulMap : ocomp laws (G.proj a) (ocomp laws (physMul laws (G.base a)) (otensor laws (G.proj a) (G.proj a))) =
    ocomp laws (physMul laws (G.base a)) (otensor laws (G.proj a) (G.proj a)))
  (hci : ocomp laws (otensor laws (G.proj a) (oid laws [G.base a, R.dual (G.base a)])) (physCopair laws (G.base a)) =
    ocomp laws (otensor laws (oid laws [G.base a, R.dual (G.base a)]) (G.proj a)) (physCopair laws (G.base a)))
include hG he hee hes hep snake hmulMap hci

end Diagram

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D) (a : Fin D.G.pieces) (snake : R.Snake)
  (hmulMap : ocomp laws (D.G.proj a) (ocomp laws (physMul laws (D.G.base a))
      (otensor laws (D.G.proj a) (D.G.proj a))) =
    ocomp laws (physMul laws (D.G.base a)) (otensor laws (D.G.proj a) (D.G.proj a)))
  (hci : ocomp laws (otensor laws (D.G.proj a) (oid laws [D.G.base a, R.dual (D.G.base a)]))
      (physCopair laws (D.G.base a)) =
    ocomp laws (otensor laws (oid laws [D.G.base a, R.dual (D.G.base a)]) (D.G.proj a)) (physCopair laws (D.G.base a)))
/-- The adjoint of the product diagram is the morphism of the adjoint diagram. -/
theorem ofDiag_adj_mul :
    (monoidalDagger (D := D)).adjoint (ofDiag (.mul a : VDiag D.G [a, a] [a])) = ofDiag (.adj (.mul a)) := by
  apply hom_ext
  show Chains.BimCat.adj (D.rd (.mul a)) = D.rd (.adj (.mul a))
  rw [VComponent.rd_adj]

omit snake hmulMap hci in
/-- The adjoint of the product on the range: `(cT ≫ lift m)^* = lift m^* ≫ cT^{-1}`. -/
theorem adjoint_letterMul :
    (rangesDagger H).adjoint (letterMul H a) =
      lift H (ofDiag (.adj (.mul a) : VDiag D.G [a] [a, a])) ≫ cTinv H [a] [a] := by
  rw [letterMul, (rangesDagger H).adjoint_comp, ← lift_adjoint, adjoint_cT, ofDiag_adj_mul]

end VWord

end SymPlGH.Evaluation.Odd.Record
