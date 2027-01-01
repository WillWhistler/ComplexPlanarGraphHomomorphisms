module

public import SymPlGH.Evaluation.Odd.Structure.FineCrossingChart
public import SymPlGH.Evaluation.Odd.Structure.FlatLiteral
public import SymPlGH.Evaluation.Odd.Structure.GradeMates
public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Evaluation.Frames.CarrierDiagonal
public import SymPlGH.Evaluation.Frames.CodeOpeningFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine self-passage `R_L` is natural for the outer codes (Section 44)

Lemma 15.16 (`R_L` natural for the passages of the outer codes).

Every factor of `R_L` is natural for both outer codes, so `R_L` is:

* the flat field `w` of the fine palette is a literal state of the right carrier `V_(R,−1)` of grade
  `N − 1` (`conjSource_literal_of_cyclic`), so `D_w = diagonal w : A_R → V_(R,−1)` is natural
  (`Carrier.hom_diagonal`) and `c = (D_w ⊗ I) S (I ⊗ D_w^*)` is natural with the four-cycle `S`;
* `D_L` is self-mate (its passage of the right code is the literal exchange, that of the left code the
  restricted neutral passage, whose blocks are the transposed blocks at the exchanged labels), and the
  right carrier of grade one is the mate of that of grade `N − 1` (`outerCarriers_mate`), so the genuine
  mate of `c` is natural (`Carrier.Hom.mate`) and so is the cable (`Carrier.Hom.successive`);
* `j_L` is, up to a positive scalar, the composite of the state `|w|²` of `A_R`, the conjugate left chart
  `G'_L` and the inverse sources `Hᵀ`, `Hᴴ`, all natural;
* the library matrix of `R_L` is the compression of this cable by this composite
  (`fineSelfPassage_eq_cable`).

* `OddSupportPair.fineSelfPassage_natural_of_cyclic`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **`R_L` is natural for both outer codes** on `D_L ⊗ D_L` (Lemma 15.16), at the flat
field of a fine palette proportional to the conjugate of the seed source. -/
theorem OddSupportPair.fineSelfPassage_natural_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport)
    (w₀ : Fin q → ℂ) (hS₀ : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport)
    (hT₀ : ∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) (κ : ℂ)
    (field : ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let Q_L := charts.left.chargedPassage
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (DL : (outerCodeFamily VL VR hL hR).Carrier pair.rightSupport),
      DL.pass true = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
          (X := pair.rightSupport) →
      DL.pass false = Carrier.restrictPass (carrierPowerPassage Q_L ((period - 1) * 0))
          (fineIncidence charts.right) →
      Carrier.Hom (DL.tensor DL) (DL.tensor DL)
        (restrictProbePassage charts.rightForm.referenceSourceEndInclusion
          (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing
            fun s => X.presentation.field.complexEmbedding
              (X.fieldR (charts.right.column.symm (charts.right.referenceClass, s))))))) := by
  intro VR VL Q_L hL hR DL dlt dlf
  obtain ⟨a₀, ha₀⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  have : Nonempty pair.rightSupport := ⟨⟨a₀, ha₀⟩⟩
  have : Nonempty (Fin q) := ⟨a₀⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  have card : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- the carriers and their natural maps
  obtain ⟨hL', hR', DL', AR, L1, Lv, R1, Rv, lit', dlf', -, -, r0t, r0f, -, -, -, -, -, -, -, -, hGLc, -,
    r1t, r1f, rvt, rvf, hW1, hWv, -, -, hμR⟩ := pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  have eDL : DL' = DL := Carrier.ext_pass (funext fun s => by
    cases s
    · exact dlf'.trans dlf.symm
    · exact lit'.trans dlt.symm)
  subst DL'
  obtain ⟨hL₂, hR₂, DL₂, AR₂, -, -, dl₂t, ar₂t, ar₂f, -, -, -, -, -, -, -, -, -, hS, -, dl₂f⟩ :=
    pair.hostFourCycle_of_cyclic C finite charts conj keep roots hadamard
  have eDL₂ : DL₂ = DL := Carrier.ext_pass (funext fun s => by
    cases s
    · exact dl₂f.trans dlf.symm
    · exact dl₂t.trans dlt.symm)
  have eAR : AR₂ = AR := Carrier.ext_pass (funext fun s => by
    cases s
    · exact ar₂f.trans r0f.symm
    · exact ar₂t.trans r0t.symm)
  subst DL₂ AR₂
  obtain ⟨hLm, hRm, V, Vd, -, -, v1, v2, d1, d2, -, -, -, -, -, mV, -, -⟩ :=
    pair.outerCarriers_mate C finite charts conj keep roots
  have eV : V = R1 := Carrier.ext_pass (funext fun s => by
    cases s
    · rw [v2, r1f, Nat.mul_one]
    · exact v1.trans r1t.symm)
  have eVd : Vd = Rv := Carrier.ext_pass (funext fun s => by
    cases s
    · exact d2.trans rvf.symm
    · exact d1.trans rvt.symm)
  subst V Vd
  -- the flat field is a literal state of `V_(R,−1)`; `D_w` and `c` are natural
  let w : Fin q → ℂ := fun i => X.presentation.field.complexEmbedding (X.fieldR i)
  have litw : Carrier.Literal Rv (Matrix.of fun i (_ : Unit) => w i) := by
    have e : (Matrix.of fun i (_ : Unit) => w i) = κ • Matrix.of fun a (_ : Unit) => star (w₀ a) := by
      ext i u
      simp [w, field]
    rw [e]
    exact (pair.conjSource_literal_of_cyclic C finite charts conj keep roots w₀ hS₀ hT₀ hL' hR' Rv d1
      d2).smul κ
  have hDw : Carrier.Hom AR Rv (diagonal w) := by
    have h := Carrier.hom_diagonal hμR litw
    simp only [Matrix.of_apply] at h
    exact h
  have hc : Carrier.Hom (DL.tensor Rv) (Rv.tensor DL)
      (transportCodePassage (diagonal w) (fourCycleS charts.right charts.rightForm hadamard)) := by
    rw [transportCodePassage, Matrix.mul_assoc]
    exact (((Carrier.Hom.id DL).kron hDw.adjoint).comp hS).comp (hDw.kron (Carrier.Hom.id DL))
  -- `D_L` is self-mate and `V_(R,1)` is the mate of `V_(R,−1)`
  obtain ⟨-, lawsQL, -, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have fineT : (fineIncidence charts.right)ᴴ = (fineIncidence charts.right)ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    exact congrFun (congrFun (fineIncidence_real charts.right) j) i
  have fineTT : ((fineIncidence charts.right)ᴴ)ᵀ = fineIncidence charts.right := by
    rw [fineT, transpose_transpose]
  have keyF : ∀ a b, passageBlock (Carrier.restrictPass (carrierPowerPassage Q_L ((period - 1) * 0))
      (fineIncidence charts.right)) a b = (passageBlock (Carrier.restrictPass
        (carrierPowerPassage Q_L ((period - 1) * 0)) (fineIncidence charts.right)) b a)ᵀ := by
    intro a b
    rw [Carrier.passageBlock_restrictPass, Carrier.passageBlock_restrictPass,
      passageBlock_mate_of_add C.entryPositive lawsQL (x := (period - 1) * 0) (y := (period - 1) * 0)
        (by simp) a b, transpose_mul, transpose_mul, fineTT, ← fineT, Matrix.mul_assoc]
  have keyT : ∀ a b, passageBlock (coordinateCodeExchange
      (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (X := pair.rightSupport)) a b =
      (passageBlock (coordinateCodeExchange
        (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (X := pair.rightSupport)) b a)ᵀ := by
    intro a b
    rw [coordinateCodeExchange_block, coordinateCodeExchange_block]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  have self : ∀ s a b, passageBlock (DL.pass s) a b = (passageBlock (DL.pass s) b a)ᵀ := by
    intro s a b
    cases s
    · rw [dlf]
      exact keyF a b
    · rw [dlt]
      exact keyT a b
  have mate : ∀ s a b, passageBlock (R1.pass s) a b = (passageBlock (Rv.pass s) b a)ᵀ := by
    intro s a b
    rw [mV s a b, Equiv.coe_refl, submatrix_id_id]
  have hm := Carrier.Hom.mate self mate hc
  have hT := Carrier.Hom.successive hc hm
  -- the composite chart `j_L`
  let v : Fin q → ℂ := fun i => star (w i) * w i
  have hv : Carrier.Hom (Carrier.unitC _) AR (Matrix.of fun i (_ : Unit) => v i) := by
    have h := ((Carrier.hom_state_iff Rv _).mpr litw).comp hDw.adjoint
    have e : (diagonal w)ᴴ * (Matrix.of fun i (_ : Unit) => w i) = Matrix.of fun i (_ : Unit) => v i := by
      ext i u
      simp [v, diagonal_conjTranspose]
    rwa [e] at h
  have hj := ((((Carrier.hom_rightUnitor DL).adjoint.comp ((Carrier.Hom.id DL).kron hv)).comp hGLc).comp
    ((hWv.inverse (core D.presentation)ᵀ _ card (conj_mul_transpose_of_hadamard hadamard).2
      (conj_mul_transpose_of_hadamard hadamard).1).kron
      (hW1.inverse (core D.presentation)ᴴ _ card hadamard.conjTranspose_mul
        hadamard.mul_conjTranspose))).smul
    (hadamardClassScale (Fin q) * Fintype.card (Fin q) *
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) *
      Fintype.card pair.rightSupport)⁻¹
  have hR := (((Carrier.Hom.id DL).kron hj).comp hT).comp (hj.adjoint.kron (Carrier.Hom.id DL))
  -- the library matrix is this composite
  have off : ∀ i, (charts.right.column i).1 ≠ charts.right.referenceClass → w i = 0 := by
    intro i h
    have hi : i ∉ pair.rightSupport := fun m => h ((charts.right.maskClass i).2 m)
    simp [w, X.offR i hi]
  have unit : ∀ s, v (charts.right.column.symm (charts.right.referenceClass, s)) = 1 := by
    intro s
    exact X.unitR _ ((charts.right.maskClass _).1 (by simp))
  have hκ : hadamardClassScale (Fin q) * Fintype.card (Fin q) *
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) *
      (Fintype.card pair.rightSupport : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hadamardClassScale_ne_zero' _) card)
      (mul_ne_zero (hadamardClassScale_ne_zero' _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [fineSelfPassage_eq_cable charts.right charts.rightForm hadamard w off v unit _ hκ rfl,
    restrictProbePassage_eq_mul, Matrix.mul_assoc]
  exact hR

end SymPlGH.Evaluation.Odd
