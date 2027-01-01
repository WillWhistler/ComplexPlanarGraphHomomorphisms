module

public import SymPlGH.Core.Code.CodeProjectionHostProduct
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Literature.CodeDiagramNativeVacuum

/-!
# Seed naturality of the compressed host product

The ordinary matrix product passes the physical carrier. Its
restriction to the code goes through two physical carriers and
then through their selected code range. The final equivalence
prints its two inputs in the original code word order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramSeed

open CopyPartition Matrix
open scoped Kronecker

/-- The ordered pair of code labels in the two-port word coordinates. -/
def codePairEquiv (I : Type) : (I × I) ≃ CodeWordIndex I 2 :=
  let e := (Equiv.funUnique (Fin 1) I).symm
  (e.prodCongr e).trans (Fin.appendEquiv 1 1)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The ordered cable passage of `E` on two strands is the successive passage of `E` and `E`,
    reindexed along the pair equivalence. -/
theorem orderedCablePassage_two_reindex (E : Matrix (I × I) (I × I) ℂ) :
    orderedCablePassage E 2 =
      reindexMatrixPassage (codePairEquiv I).symm (successiveCablePassage E E) := by
  change orderedCablePassage E (1 + 1) = _
  rw [orderedCablePassage_append, orderedCablePassage_one_reindex]
  rfl

variable (S : CodeDiagramSeed I) {V : Type*} [Fintype V] [DecidableEq V]

/-- The scaled matrix product gives the multiplication equation of the
literal code seed at its compressed physical exchange. -/
theorem mul_natural_of_hostProduct
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × I) (I × V) ℂ)
    (J : Matrix (V × V) I ℂ) (iso : Jᴴ * J = 1) (scale : ℂ)
    (Riso : Rᴴ * R = 1) (Rcoiso : R * Rᴴ = 1) (Ccoiso : C * Cᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J)
    (productRead : S.mul.submatrix (Equiv.funUnique (Fin 1) I).symm (codePairEquiv I) =
      scale • (Jᴴ * (staticHostCompositionMatrix (D := V) (K := ℂ) * (J ⊗ₖ J))))
    (exchangeRead : S.exchangePassage = restrictProbePassage J (successiveCarrierPassage C C))
    (support : successiveCarrierPassage C C * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage C C) :
    MatrixPassNatural (orderedCablePassage S.exchangePassage 2) (orderedCablePassage S.exchangePassage 1) S.mul := by
  let H := successiveCarrierPassage C C
  let E := restrictProbePassage J H
  let e := Equiv.funUnique (Fin 1) I
  let t := codePairEquiv I
  have live := projectionCodeProduct_natural R C J scale Riso Rcoiso Ccoiso cup inclusion
  have word := live.successiveCarrier live
  rw [successiveCarrierPassage_successiveCablePassage] at word
  change MatrixPassNatural (successiveCablePassage H H) H _ at word
  have compressed := word.restrictProbe J
  rw [restrictProbePassage_successive J H H (restrictProbePassage_block_slide_of_projection H J iso support)] at compressed
  change MatrixPassNatural (successiveCablePassage E E) E _ at compressed
  have exchange : E = S.exchangePassage := exchangeRead.symm
  rw [← productRead, exchange] at compressed
  have read := compressed.reindex t.symm e
  rw [orderedCablePassage_two_reindex, orderedCablePassage_one_reindex]
  have μ : (S.mul.submatrix e.symm t).submatrix e t.symm = S.mul := by
    ext a b
    change S.mul (e.symm (e a)) (t (t.symm b)) = S.mul a b
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rwa [μ] at read

/-- The ordinary carrier cup is the matrix unit of the code host. Its
normalization survives the same cabled and compressed read. -/
theorem unit_natural_of_hostCup
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × I) (I × V) ℂ)
    (J : Matrix (V × V) I ℂ) (iso : Jᴴ * J = 1) (scale : ℂ)
    (Riso : Rᴴ * R = 1) (Rcoiso : R * Rᴴ = 1) (Ccoiso : C * Cᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J)
    (unitRead : S.unit.submatrix (Equiv.funUnique (Fin 1) I).symm
        (Equiv.ofUnique (CodeWordIndex I 0) Unit).symm = scale • (Jᴴ * codeCarrierCup))
    (exchangeRead : S.exchangePassage = restrictProbePassage J (successiveCarrierPassage C C)) :
    MatrixPassNatural (orderedCablePassage S.exchangePassage 0) (orderedCablePassage S.exchangePassage 1) S.unit := by
  let e := Equiv.funUnique (Fin 1) I
  let u := Equiv.ofUnique (CodeWordIndex I 0) Unit
  have adj := inclusion.adjoint Ccoiso
    (successiveCablePassage_unitary R R Riso Rcoiso Riso Rcoiso).1
  have live := ((adj.mul cup).smul scale)
  let E := restrictProbePassage J (successiveCarrierPassage C C)
  have raw : MatrixPassNatural unitCarrierPassage E (scale • (Jᴴ * codeCarrierCup)) :=
    (live.successive_carrier_point live).restrict_point J iso
  have eRead : E = S.exchangePassage := exchangeRead.symm
  rw [eRead] at raw
  have compressed : MatrixPassNatural unitCarrierPassage S.exchangePassage (S.unit.submatrix e.symm u.symm) :=
    (congrArg (MatrixPassNatural unitCarrierPassage S.exchangePassage) unitRead).mpr raw
  have read := compressed.reindex u e
  rw [orderedCablePassage_zero_eq, orderedCablePassage_one_reindex]
  have η : (S.unit.submatrix e.symm u.symm).submatrix e u = S.unit := by
    ext a b
    change S.unit (e.symm (e a)) (u.symm (u b)) = S.unit a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rwa [η] at read

end SymPlGH.CodeDiagramSeed
