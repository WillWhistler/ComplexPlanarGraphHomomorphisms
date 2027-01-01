module

public import SymPlGH.Core.ProjectionProductChart
public import SymPlGH.Core.CyclicCarrierProducts
public import SymPlGH.Problem.Masked.MaskedFineCarrierExchange
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts
public import SymPlGH.Evaluation.Odd.Structure.FineRestrictLaws
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# Theorem 15.11(d), the two exchanges on the opposite shore

The maps below are the opposite degree-zero powers in `coarsePassage_degree_realisable`.
The compression to the fine classes is unitary, so the full passage intertwines the fine
inclusion with the exchange. Corollary 15.10 puts the coarse inclusion in the same range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.CoarsePassage

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}

/-- The actual opposite passage carries both inclusions across the code. -/
theorem oppositePassages_one (C : MaskedHadamardClassNumbering (core P) S)
    (F : MaskedDoubleHadamardForm C) (B : MaskedHadamardClassNumbering (core P)ᵀ T)
    (hadamard : (core P).IsHadamard)
    (refines : ∀ a b, (C.row a).2 = (C.row b).2 → (B.column a).1 = (B.column b).1) :
    let I := (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ)
    let N := carrierPowerPassage
      (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core P)) C.chargedPassage) 0
    N * (I ⊗ₖ C.fineInclusion) = (C.fineInclusion ⊗ₖ I) * coordinateCodeExchange ∧
    N * (I ⊗ₖ B.classInclusion) = (B.classInclusion ⊗ₖ I) * coordinateCodeExchange := by
  intro I N
  let J := C.fineInclusion
  let W := B.classInclusion
  obtain ⟨normal, magic⟩ := F.chargedSourceTransport_support hadamard
  have hN : Nᴴ * N = 1 := (carrierPowerPassage_unitary _ normal magic 0).1
  have left : (J ⊗ₖ I)ᴴ * (J ⊗ₖ I) = 1 := by
    rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, C.fineInclusion_isometry,
      conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  have right : (N * (I ⊗ₖ J))ᴴ * (N * (I ⊗ₖ J)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Nᴴ, hN, Matrix.one_mul,
      conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, C.fineInclusion_isometry,
      conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  have overlap : (J ⊗ₖ I)ᴴ * (N * (I ⊗ₖ J)) = coordinateCodeExchange := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc]
    dsimp only [N]
    rw [carrierPowerPassage_zero_eq_neutral]
    exact F.fineCarrier_exchange_original hadamard
  have fine := isometry_mul_overlap_eq _ _ left right (by rw [overlap]; exact literal_unitary.1)
  rw [overlap] at fine
  refine ⟨fine.symm, ?_⟩
  have range : J * (Jᴴ * W) = W := by
    rw [← Matrix.mul_assoc]
    exact C.fineInclusion_fixes_classInclusion B refines
  calc
    _ = N * (I ⊗ₖ J) * (I ⊗ₖ (Jᴴ * W)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, range, Matrix.one_mul]
    _ = _ := by
      rw [← fine, Matrix.mul_assoc, coordinateCodeExchange_carrierNatural, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, range, Matrix.one_mul]
      rfl

/-- Both directions of Theorem 15.11(d) on the other shore, at every pair of class charts. -/
theorem oppositePassages (pair : OddSupportPair R)
    (charts : DoubleHadamardCharts P pair.rightSupport pair.leftSupport)
    (hadamard : (core P).IsHadamard) :
    let I := (1 : Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card))
      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ℂ)
    let K := (1 : Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ℂ)
    let N := carrierPowerPassage
      (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core P)) charts.right.chargedPassage) 0
    let M := carrierPowerPassage
      (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core P)ᵀ) charts.left.chargedPassage) 0
    let J := MaskedHadamardClassNumbering.fineInclusion (P := P.transpose) charts.left
    (N * (I ⊗ₖ charts.right.fineInclusion) = (charts.right.fineInclusion ⊗ₖ I) * coordinateCodeExchange ∧
     N * (I ⊗ₖ charts.left.classInclusion) = (charts.left.classInclusion ⊗ₖ I) * coordinateCodeExchange) ∧
    (M * (K ⊗ₖ J) = (J ⊗ₖ K) * coordinateCodeExchange ∧
     M * (K ⊗ₖ charts.right.classInclusion) = (charts.right.classInclusion ⊗ₖ K) * coordinateCodeExchange) := by
  obtain ⟨_, _, hR, hL, _⟩ := pair.classRefinement hadamard charts
  exact ⟨oppositePassages_one charts.right charts.rightForm charts.left hadamard hR,
    oppositePassages_one (P := P.transpose) charts.left charts.leftForm charts.right hadamard.transpose hL⟩

end SymPlGH.Paper.CoarsePassage
