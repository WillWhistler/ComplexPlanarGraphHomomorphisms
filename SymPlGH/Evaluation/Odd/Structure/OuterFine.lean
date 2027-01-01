module

public import SymPlGH.Evaluation.Odd.Structure.FineRestrictLaws
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier
public import SymPlGH.Evaluation.Odd.Structure.FineReference
public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Evaluation.Frames.CompressInvariant
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport

/-!
# The left fine carrier `D_L` as a carrier of the outer code family (Theorem 15.11, Lemma 15.16)

See Lemma 15.16 and Theorem 15.11.

The neutral algebra `A_L` is the left carrier at grade zero; `D_L` is its subspace spanned by the
uniform vectors of the fine classes (`fine`, the class incidence read in the original rows). The
neutral passage of `O_R` compresses to the literal exchange (`restrictPass_neutral_fine`, from
`fineCarrier_exchange`), and the neutral passage of `O_L` compresses to the passage `U`
of Lemma 15.16, a coisometry because the cable of the two is unitary (`jointFinePassage_left`); so both
keep the range of `fine` (`keeps_of_compress_unitary`) and `D_L` is the restriction
`OddSupportPair.fineCarrier_of_cyclic`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} {C : MaskedHadamardClassNumbering H S}

/-- **The neutral passage of the opposite code compresses to the literal exchange on the fine
carrier** (Theorem 15.11, Lemma 15.16). -/
theorem restrictPass_neutral_fine (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    Carrier.restrictPass
        (neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage))
        ((hadamardClassIncidence : Matrix (Fin (Fintype.card I / S.card) × S) S ℂ).submatrix C.row
          (Equiv.refl S)) =
      coordinateCodeExchange (D := Fin (Fintype.card I / S.card)) (X := S) := by
  have h := F.fineCarrier_exchange hadamard
  simp only at h
  have hc := restrictProbePassage_eq_compression
    (hadamardClassIncidence : Matrix (Fin (Fintype.card I / S.card) × S) S ℂ)
    ((neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage)).submatrix
      (fun x : (Fin (Fintype.card I / S.card) × S) × Fin (Fintype.card I / S.card) => (C.row.symm x.1, x.2))
      (fun y : Fin (Fintype.card I / S.card) × (Fin (Fintype.card I / S.card) × S) =>
        (y.1, C.row.symm y.2)))
  rw [conjTranspose_kronecker, conjTranspose_one] at hc
  rw [← h, ← hc]
  set N0 := neutralCodePassage (transportCodePassage (normalizedSource H) C.chargedPassage)
  set J : Matrix (Fin (Fintype.card I / S.card) × S) S ℂ := hadamardClassIncidence
  ext ⟨s', a⟩ ⟨b, s⟩
  change ((J.submatrix C.row (Equiv.refl S))ᴴ * passageBlock N0 a b *
      J.submatrix C.row (Equiv.refl S)) s' s = _
  rw [restrictProbePassage, Matrix.of_apply]
  have hB : passageBlock N0 a b = (passageBlock (N0.submatrix
      (fun x : (Fin (Fintype.card I / S.card) × S) × Fin (Fintype.card I / S.card) => (C.row.symm x.1, x.2))
      (fun y : Fin (Fintype.card I / S.card) × (Fin (Fintype.card I / S.card) × S) =>
        (y.1, C.row.symm y.2))) a b).submatrix C.row C.row := by
    ext x y
    simp [passageBlock]
  rw [hB, conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ C.row,
    Matrix.submatrix_mul_equiv _ _ _ C.row]
  simp

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}

/-- **The charged passage at grade zero is the neutral passage**, for any matrix (the statement
`MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral` is for the matrix of a presentation). -/
theorem carrierPowerPassage_zero_eq_neutral' (C : MaskedHadamardClassNumbering H S) :
    carrierPowerPassage C.chargedPassage 0 = C.neutralPassage := by
  ext ⟨a, j⟩ ⟨i, b⟩
  let M := C.compressedBalancedMap a b
  change supportedCarrierPower Mᵀ 0 j i = (M * Mᴴ) i j
  rw [supportedCarrierPower_zero]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The neutral algebra `A_L` and its fine subspace `D_L` as carriers of the outer code family**
(Theorem 15.11 at grade zero, Lemma 15.16): `D_L` is the restriction of the left carrier at grade
zero along the class incidence `fine`; `O_R` passes it by the literal exchange. -/
theorem OddSupportPair.fineCarrier_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_L := transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    let fine := (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport)
        pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _)
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (AL : (outerCodeFamily VL VR hL hR).Carrier (Fin q)) (iso : fineᴴ * fine = 1)
      (inv : ∀ s a b, passageBlock (AL.pass s) a b * fine = fine * (fineᴴ * passageBlock (AL.pass s) a b * fine)),
      AL.pass true = carrierPowerPassage P_L 0 ∧
      AL.pass false = carrierPowerPassage Q_L ((period - 1) * 0) ∧
      (AL.restrict fine iso inv).pass true =
        coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
          (X := pair.rightSupport) := by
  intro VR VL P_L Q_L fine
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨hL, hR, -, left, h1, h2⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots 0
  obtain ⟨X, -⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  have iso : fineᴴ * fine = 1 := by
    have h := hadamardClassIncidence_isometry
      (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (L := pair.rightSupport)
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ charts.right.row, h]
    simp
  have litR : Carrier.restrictPass (left.pass true) fine =
      coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
        (X := pair.rightSupport) := by
    rw [h1, carrierPowerPassage_zero_eq_neutral]
    exact charts.rightForm.restrictPass_neutral_fine hadamard
  have coisoR : Carrier.restrictPass (left.pass true) fine *
      (Carrier.restrictPass (left.pass true) fine)ᴴ = 1 := by
    rw [litR]; exact literal_unitary.2
  have coisoL : Carrier.restrictPass (left.pass false) fine *
      (Carrier.restrictPass (left.pass false) fine)ᴴ = 1 := by
    obtain ⟨-, hV, -, -⟩ := X.jointFinePassage_left charts.right charts.rightForm charts.left
      charts.leftForm
    have e : Carrier.restrictPass (left.pass false) fine =
        restrictProbePassage fine charts.left.neutralPassage := by
      rw [h2, mul_zero]
      exact congrArg (fun M => restrictProbePassage fine M)
        (charts.left.carrierPowerPassage_zero_eq_neutral')
    rw [e]
    exact coisometry_of_successive_literal _ hV
  have inv : ∀ s a b, passageBlock (left.pass s) a b * fine =
      fine * (fineᴴ * passageBlock (left.pass s) a b * fine) := by
    intro s a b
    cases s
    · exact Carrier.keeps_of_compress_unitary (left.magic false) fine iso coisoL a b
    · exact Carrier.keeps_of_compress_unitary (left.magic true) fine iso coisoR a b
  exact ⟨hL, hR, left, iso, inv, h1, h2, litR⟩

end SymPlGH.Evaluation.Odd
