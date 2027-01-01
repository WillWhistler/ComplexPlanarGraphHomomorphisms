module

public import SymPlGH.Evaluation.Odd.Structure.SelfInvolution
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeFamilyDef
public import SymPlGH.Problem.Masked.MaskedClassSelfCopy

/-!
# The two outer codes as a code family (Section 44)

Theorem 15.11 (the outer codes `O_L`, `O_R`, their self-passages
with both point flips and the braid relations of Theorem 15.11, and the literal mixed exchange) and
Section 13 (the code family of the frame algebra).

* `SelfPassageLaws V` and `outerCodeFamily VL VR hL hR` are in `OuterCodeFamilyDef`.
* `SupportFinePalette.outerSelfLaws`, `OddSupportPair.outerSelfLaws_of_cyclic`: at a support pair the
  class self-passages of the two outer codes satisfy `SelfPassageLaws` (Theorem 15.11, Lemma 13.12).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ}

private theorem copyMatrix_eq_coordinateCopy (C : Type) [Fintype C] [DecidableEq C] :
    copyMatrix C = coordinateCopy (C := C) := by
  ext ⟨k, l⟩ i
  simp only [copyMatrix, coordinateCopy, Prod.mk.injEq]

private theorem selfLaws_of_parts {C : Type} [Fintype C] [DecidableEq C] (V : Matrix (C × C) (C × C) ℂ)
    (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1)
    (copy : MatrixPassNatural (successiveCablePassage V V) V (coordinateCopy (C := C))ᴴ)
    (units : ProbeExchangeUnits V) (involution : V * V = 1 ∧ Vᴴ = V) (braid : ProbeHalfBraid V V V)
    (fixes : V * coordinateCopy (C := C) = coordinateCopy (C := C)) : SelfPassageLaws V where
  unitary := ⟨iso, coiso⟩
  magic := checkerboardBlockProjections_of_copyNatural V iso coiso copy (fun a => by
    ext i j
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using units.first i a j)
  unitFlip a b := by
    ext x
    have h := units.second x a b
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one] at h ⊢
    rw [h]
    split_ifs <;> simp
  selfAdjoint := involution.2
  braid := braid
  fixesCopy := by rw [copyMatrix_eq_coordinateCopy]; exact fixes

set_option maxHeartbeats 3000000 in
/-- **The self-passages of the two outer codes satisfy the laws of a code family** at the fine
palette of a support pair (Theorem 15.11 with Lemma 13.12). -/
theorem SupportFinePalette.outerSelfLaws {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    SelfPassageLaws (restrictBetweenCurrentCharts CR.classInclusion CR.classInclusion CR.neutralPassage) ∧
      SelfPassageLaws (restrictBetweenCurrentCharts CL.classInclusion CL.classInclusion CL.neutralPassage) := by
  obtain ⟨invR, invL⟩ := X.selfPassage_involutive CR FR CL FL
  obtain ⟨⟨braidR, _, _⟩, ⟨braidL, _, _⟩⟩ := X.selfBraids CR FR CL FL
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  obtain ⟨copyR, _, _, _, unitsR⟩ := CR.classSelfPassage_copyAndUnits FR hadamard A₀.classSupport
    SA.isometry SA.coisometry
  obtain ⟨copyL, _, _, _, unitsL⟩ := CL.classSelfPassage_copyAndUnits FL hadamard.transpose B₀.classSupport
    SB.isometry SB.coisometry
  exact ⟨selfLaws_of_parts _ SA.isometry SA.coisometry copyR unitsR invR braidR
      (CR.classSelfPassage_fixesDiagonal FR hadamard),
    selfLaws_of_parts _ SB.isometry SB.coisometry copyL unitsL invL braidL
      (CL.classSelfPassage_fixesDiagonal FL hadamard.transpose)⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The outer codes of a support pair of a cyclic datum satisfy the laws of a code family**: the
class self-passages of `O_R` and `O_L` for the two charts of Corollary 15.10; with the literal mixed
exchange they form `outerCodeFamily`. -/
theorem OddSupportPair.outerSelfLaws_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
        charts.right.neutralPassage) ∧
      SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
        charts.left.neutralPassage) := by
  obtain ⟨X, _⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  exact X.outerSelfLaws charts.right charts.rightForm charts.left charts.leftForm

end SymPlGH.Evaluation.Odd
