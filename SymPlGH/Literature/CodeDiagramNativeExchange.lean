module

public import SymPlGH.Core.Code.CodeProjectionExchangeNaturality
public import SymPlGH.Literature.CodeDiagramNativeProduct

/-!
# Seed naturality of the compressed physical exchange

The native crossing slides along the code's passage through two
original strands. The compressed passage acts on two code factors.
The two word indices keep the order of those factors on both cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramSeed

open CopyPartition Matrix
open scoped Kronecker

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The original carrier slide supplies the seed exchange's naturality
on the selected physical code coordinates. -/
theorem exchange_natural_of_carrierSlide
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × I) (I × V) ℂ)
    (J : Matrix (V × V) I ℂ) (iso : Jᴴ * J = 1)
    (Ciso : Cᴴ * C = 1) (Ccoiso : C * Cᴴ = 1)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J)
    (support : successiveCarrierPassage C C * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage C C)
    (carrierSlide : successiveCarrierPassage C C * ((1 : Matrix I I ℂ) ⊗ₖ R) =
      (R ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage C C)
    (exchangeRead : S.exchangePassage = restrictProbePassage J (successiveCarrierPassage C C))
    (selfAdjoint : S.exchangeᴴ = S.exchange) :
    MatrixPassNatural (orderedCablePassage S.exchangePassage 2) (orderedCablePassage S.exchangePassage 2)
      S.exchange := by
  let E := restrictProbePassage J (successiveCarrierPassage C C)
  let t := codePairEquiv I
  have self : S.exchangePassageᴴ = S.exchangePassage := by
    simp only [exchangePassage, Matrix.conjTranspose_submatrix, selfAdjoint]
  rw [exchangeRead] at self
  have compact : MatrixPassNatural (successiveCablePassage E E) (successiveCablePassage E E) E :=
    projectionCodeExchange_natural R C J iso Ciso Ccoiso inclusion support carrierSlide self
  have exactExchange : S.exchangePassage = E := exchangeRead
  rw [← exactExchange] at compact
  have read := compact.reindex t.symm t.symm
  rw [orderedCablePassage_two_reindex]
  have full : S.exchangePassage.submatrix t.symm t.symm = S.exchange := by
    ext a b
    change S.exchange (t (t.symm a)) (t (t.symm b)) = S.exchange a b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rwa [full] at read

end SymPlGH.CodeDiagramSeed
