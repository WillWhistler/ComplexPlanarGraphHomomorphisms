module

public import SymPlGH.Literature.CodeDiagramNativeExchange

/-!
# Involutivity of the native code crossing
-/

@[expose] public section

namespace SymPlGH.CodeDiagramSeed

open CopyPartition Matrix
open scoped Kronecker

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- The self-adjoint restriction of the original unitary cabled
passage is an involution in the ordered code coordinates. -/
theorem exchange_involutive_of_supported_unitary (S : CodeDiagramSeed I)
    (C : Matrix (V × I) (I × V) ℂ) (J : Matrix (V × V) I ℂ)
    (iso : Jᴴ * J = 1) (forward : Cᴴ * C = 1) (backward : C * Cᴴ = 1)
    (support : successiveCarrierPassage C C * ((1 : Matrix I I ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage C C)
    (exchangeRead : S.exchangePassage = restrictProbePassage J (successiveCarrierPassage C C))
    (selfAdjoint : S.exchangeᴴ = S.exchange) :
    S.exchange * S.exchange = 1 := by
  let H := successiveCarrierPassage C C
  have unitaryH : Hᴴ * H = 1 :=
    (successiveCarrierPassage_unitary C C forward backward forward backward).1
  have unitaryE := (restrictProbePassage_unitary_of_projection H J iso unitaryH support).1
  have adjointE : S.exchangePassageᴴ = S.exchangePassage := by
    simp only [exchangePassage, Matrix.conjTranspose_submatrix, selfAdjoint]
  rw [← exchangeRead, adjointE] at unitaryE
  let t := codePairEquiv I
  apply Matrix.submatrix_injective (r := t) (c := t) t.surjective t.surjective
  change (S.exchange * S.exchange).submatrix t t = (1 : CodeWordMatrix I 2 2).submatrix t t
  rw [← Matrix.submatrix_mul_equiv S.exchange S.exchange t t t, Matrix.submatrix_one_equiv]
  exact unitaryE

end SymPlGH.CodeDiagramSeed
