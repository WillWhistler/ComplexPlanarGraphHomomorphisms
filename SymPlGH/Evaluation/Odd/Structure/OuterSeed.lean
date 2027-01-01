module

public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier
public import SymPlGH.Evaluation.Odd.Structure.GradeMates
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentity
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Both outer codes pass the seed of the wire literally (Lemma 15.16 and Theorem 15.11)

Lemma 15.16 (the seed `v : K → W` is the opening of the state `U w / |U
w|` of `V`, and both outer codes pass `w` literally, Theorem 15.11;
the corner of the masked passage, `O_R` passing `U Y` by the literal exchange), Theorem 15.11.

The wire is the left carrier `V_(L,1)` at grade one: `O_R` passes it by the transported charged
passage `P_L = U P_R U^*` at grade one and `O_L` by its own charged passage `Q_L` at grade `N − 1`.
For `w` supported on `S` with `U w` supported on `T`:

* `ChargedDualLaws.power_one`: at grade one the charged power is the passage itself;
* `ChargedDualLaws.mate_transparent`: a vector whose conjugate is passed literally by the grade-one
  passage is passed literally at grade `N − 1` (the blocks there are the transposes of the
  Hermitian grade-one blocks);
* `OddSupportPair.seed_transparent_of_cyclic`: every block of both passages acts on `U w` as the
  Kronecker delta of its labels: for `O_R` by the corner identity of Step 3
  (`OddSupportPair.corner_of_cyclic`), for `O_L` by the literal exchange on the mask `1_T`
  (`chargedPassage_block_mul_mask` on the left chart) applied to `conj (U w)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix

section Generic

variable {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
  {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ}

/-- **At grade one the charged power is the passage.** -/
theorem ChargedDualLaws.power_one (laws : ChargedDualLaws T N) : carrierPowerPassage T 1 = T := by
  ext ⟨y, j⟩ ⟨i, x⟩
  have h := supportedCarrierPower_one (carrierCodePassageBlock T y x) (laws.normal y x) (laws.idem y x)
  have := congrFun (congrFun h j) i
  exact this

/-- **The mate of a passage passes a vector literally when the passage passes its conjugate.** -/
theorem ChargedDualLaws.mate_transparent (hN : 1 ≤ N) (laws : ChargedDualLaws T N)
    (u : Matrix X Unit ℂ)
    (hu : ∀ c a, passageBlock T c a * u.map star = if c = a then u.map star else 0) (a c : Dc) :
    passageBlock (carrierPowerPassage T (N - 1)) a c * u = if a = c then u else 0 := by
  rw [passageBlock_mate_grade hN laws hN a c, laws.power_one]
  have herm : (passageBlock T c a)ᴴ = passageBlock T c a := by
    have := laws.herm c a
    rw [laws.power_one] at this
    exact this
  have tr : (passageBlock T c a)ᵀ = (passageBlock T c a).map star := by
    conv_lhs => rw [← herm]
    rw [conjTranspose, transpose_map, transpose_transpose]
  rw [tr]
  have e : (passageBlock T c a).map star * u = (passageBlock T c a * u.map star).map star := by
    ext i j
    simp [Matrix.mul_apply]
  rw [e, hu c a]
  by_cases h : c = a
  · subst h
    ext i j
    simp
  · have h' : ¬ a = c := Ne.symm h
    simp only [h, h', ite_false]
    ext i j
    simp

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Both outer codes pass the seed of the wire literally** (Lemma 15.16 and Theorem 15.11): on the left
carrier at grade one, every block of the passage of `O_R` (the transported charged passage at
grade one) and of `O_L` (its charged passage at grade `N − 1`) acts on `U w` as the Kronecker delta
of its labels, for `w` supported on `S` with `U w` supported on `T`. -/
theorem OddSupportPair.seed_transparent_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (w : Fin q → ℂ) (hS : ∀ a, a ∉ pair.rightSupport → w a = 0)
    (hT : ∀ b, b ∉ pair.leftSupport →
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w) b = 0) :
    let U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
    let P_L := transportCodePassage U charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    let u : Matrix (Fin q) Unit ℂ := Matrix.of fun b _ => (U *ᵥ w) b
    (∀ J J', passageBlock (carrierPowerPassage P_L 1) J J' * u = if J = J' then u else 0) ∧
      (∀ I I', passageBlock (carrierPowerPassage Q_L ((period - 1) * 1)) I I' * u =
        if I = I' then u else 0) := by
  intro U P_L Q_L u
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨-, -, -, -, blocks, fixes⟩ := pair.corner_of_cyclic C charts
  have fixU := fixes w hS
  refine ⟨fun J J' => ?_, fun I I' => ?_⟩
  · rw [lawsPL.power_one]
    have hu : (U * MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) * Uᴴ) * u = u := by
      ext b j
      have := congrFun fixU b
      simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    calc passageBlock P_L J J' * u = passageBlock P_L J J' *
          ((U * MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) * Uᴴ) * u) := by
          rw [hu]
      _ = _ := by
          rw [← Matrix.mul_assoc, blocks J J']
          split_ifs
          · exact hu
          · rw [Matrix.zero_mul]
  · rw [mul_one]
    have hN : 1 ≤ period := C.entryPositive
    apply lawsQL.mate_transparent hN u
    intro c a'
    have mask := charts.left.chargedPassage_block_mul_mask charts.leftForm hadamard.transpose c a'
    have hsupp : MaskedHadamardClassNumbering.maskDiagonal (S := pair.leftSupport) * u.map star =
        u.map star := by
      ext b j
      by_cases hb : b ∈ pair.leftSupport
      · simp [Matrix.mul_apply, Matrix.diagonal, hb]
      · have z : (U *ᵥ w) b = 0 := hT b hb
        simp [Matrix.mul_apply, Matrix.diagonal, hb, u, z]
    rw [← hsupp, ← Matrix.mul_assoc, mask]
    split_ifs
    · rfl
    · rw [Matrix.zero_mul]

set_option maxHeartbeats 1000000 in
/-- **The left carrier at grade one passes the seed literally**, in the form of the hypothesis of
`compPass_transparent`: every block of each code's passage acts on `U w` as the Kronecker delta
(Lemma 15.16 and Theorem 15.11). -/
theorem OddSupportPair.leftCarrier_transparent_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (w : Fin q → ℂ) (hS : ∀ a, a ∉ pair.rightSupport → w a = 0)
    (hT : ∀ b, b ∉ pair.leftSupport →
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w) b = 0) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
    let P_L := transportCodePassage U charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    let u : Matrix (Fin q) Unit ℂ := Matrix.of fun b _ => (U *ᵥ w) b
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (left : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      left.pass true = carrierPowerPassage P_L 1 →
      left.pass false = carrierPowerPassage Q_L ((period - 1) * 1) →
      ∀ s (x x' : (outerCodeFamily VL VR hL hR).X s),
        passageBlock (left.pass s) x x' * u = if x = x' then u else 0 := by
  intro VR VL U P_L Q_L u hL hR left h1 h2 s x x'
  obtain ⟨tR, tL⟩ := pair.seed_transparent_of_cyclic C finite charts w hS hT
  cases s
  · rw [h2]; exact tL x x'
  · rw [h1]; exact tR x x'

end SymPlGH.Evaluation.Odd
