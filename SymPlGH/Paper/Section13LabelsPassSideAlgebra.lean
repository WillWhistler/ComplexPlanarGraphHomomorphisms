module

public import SymPlGH.Paper.Section14StepsRealisableAlgebra
public import SymPlGH.Paper.Section13LabelWireLabels
public import SymPlGH.Paper.Section14StepsCrossingSide

/-!
# The algebra of a side passes every wire the colour passes (Corollary 13.8(a), for the algebra of a side)

The algebra `𝒜` of a side is the commutant of the range of the least realisable expectation `E` on the matrices of
the colour wire, with the minimal projections `E_g` (Theorem 13.6; Section 14.6, `The algebra of a side'):
`IsAlgebraOfSide` says that the `E_g` are the code atoms of a split model of multiplicity one of the least `E`.
Such an algebra exists at finite type at the four legs of the colour wire (`exists_algebraOfSide`).

`algebraOfSide_passes` (**Corollary 13.8(a)**): if the colour passes a wire `X` by a realisable passage `h`, then
`T^X = (h ⊗ 1)(1 ⊗ h)`, the colour applied to both legs of a matrix, carries `𝒜 ⊗ X` into `X ⊗ 𝒜`: there is a
unitary `P` with `T^X (ι ⊗ 1) = (1 ⊗ ι) P`, `ι` the isometry of `𝒜` into the matrices (the passage of `𝒜` through
`X`, Lemma 14.27). The atoms of `E` do not depend on the split model (`exists_codeAtom_equiv`), so the atom chart of
`FramedProductData.labelWire_labelsPass` and the isometry `ι` differ by a scaled permutation.

`crossing_algebra_of_passage` (**Lemma 14.42, the algebra of a side**): the inverse of that passage commutes with the
passages of the colour through `X 𝒜` and `𝒜 X`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Paper.StepsLabelsPassSide

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **`𝒜` is the algebra of the side**: its minimal projections are the code atoms of a split model of
multiplicity one of the least realisable expectation on the matrices of the colour wire. -/
def IsAlgebraOfSide {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d) : Prop :=
  ∃ E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ,
    SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E ∧
    (∀ A', SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) A' → E * A' = E ∧ A' * E = E) ∧
    ∃ Dm : SymPlGH.SplitExpectationModel (Fin q) E, (∀ a, Dm.multiplicity a = 1) ∧
      ∃ e : Fin r ≃ Fin Dm.blockCount, ∀ g, A.E g = Dm.codeAtom (e g)

/-- **The algebra of the side exists** at finite type at the four legs of the colour wire (Theorem 13.6). -/
theorem exists_algebraOfSide [Nonempty (Fin q)] (finite : FiniteAt D (neutralChannelWord side)) :
    ∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d), IsAlgebraOfSide D c A := by
  obtain ⟨E, hE, least, -, Dm, one, -, -, a₀, line, -, tors⟩ :=
    labelWire_labels_of_equalityStructure (controlWire D c).chart (controlWire D c).iso inferInstance
      (controlWire_wire_current D c) (controlWire_copy_current D c) (controlWire_copyAdj_current D c)
      (controlWire_ones_current D c) (controlWire_conjugate_current D c) finite
  obtain ⟨habs, hsupp⟩ := tors (controlWire_torsion D c finite)
  have : NeZero Dm.blockCount := ⟨fun h => by have := a₀.2; omega⟩
  let e : Fin Dm.blockCount ≃ Fin Dm.blockCount := Equiv.swap 0 a₀
  have e0 : e 0 = a₀ := Equiv.swap_apply_left 0 a₀
  let Pa : Fin Dm.blockCount → Matrix (Fin q) (Fin q) ℂ := fun g => Dm.codeAtom (e g)
  obtain ⟨d, A, hA⟩ := sideAlgebra_of_atoms Pa (fun g => (Dm.codeAtom_hermitian (e g)).eq)
    (fun g h => by
      simp only [Pa, Dm.codeAtom_mul, e.injective.eq_iff])
    (by simp only [Pa]; rw [Equiv.sum_comp e (fun a => Dm.codeAtom a)]; exact Dm.codeAtom_sum)
    (by simp only [Pa, e0]; have := line a₀; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at this; exact this)
    (fun g x y h => by simpa using habs (e g) x y h)
    (fun g x y => by simp only [Pa, e0]; exact hsupp (e g) x y)
  exact ⟨Dm.blockCount, d, inferInstance, A, E, hE, least, Dm, one, e, fun g => hA g⟩

/-- **A scaled permutation**: `U_{ag} = [a = τ g] κ`. -/
def scaledPerm {r n : ℕ} (τ : Fin r ≃ Fin n) (κ : ℂ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun a g => if a = τ g then κ else 0

theorem scaledPerm_mul_adj {r n : ℕ} (τ : Fin r ≃ Fin n) (κ : ℂ) :
    scaledPerm τ κ * (scaledPerm τ κ)ᴴ = (κ * star κ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  simp only [scaledPerm, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (τ.symm a) (fun g _ hg => by
      rw [if_neg (fun h => hg (by rw [h, Equiv.symm_apply_apply])), zero_mul]) (by simp)]
  simp only [Equiv.apply_symm_apply, ite_true]
  rcases eq_or_ne a b with rfl | h
  · simp
  · simp [h, Ne.symm h]

theorem scaledPermAdj_mul_adj {r n : ℕ} (τ : Fin r ≃ Fin n) (κ : ℂ) :
    (scaledPerm τ κ)ᴴ * (scaledPerm τ κ)ᴴᴴ = (κ * star κ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [conjTranspose_conjTranspose]
  ext g h
  simp only [scaledPerm, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (τ g) (fun a _ ha => by rw [if_neg ha, star_zero, zero_mul]) (by simp)]
  simp only [if_true]
  by_cases hgh : g = h
  · subst hgh; simp [mul_comm]
  · rw [if_neg (fun e => hgh (τ.injective e)), if_neg hgh]
    simp

/-- **Corollary 13.8(a) for the algebra of a side.** Let `𝒜` be the algebra of the side and let the colour pass
a wire `X` by a realisable passage `h`. Then the colour applied to both legs of a matrix carries `𝒜 ⊗ X` into
`X ⊗ 𝒜`: `T^X (ι ⊗ 1) = (1 ⊗ ι) P` for a unitary `P`, the passage of `𝒜` through `X`. -/
theorem algebraOfSide_passes [Nonempty (Fin q)] {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hA : IsAlgebraOfSide D c A) (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (finite : FiniteAt D (neutralChannelWord side))
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
    {p' : Fin b' → D.residuePalette.PortCurrent}
    {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X}
    (W : LabelPacketPassage A₀ side (controlWire D c).chart) :
    ∃ Pm : Matrix (X × Fin r) (Fin r × X) ℂ,
      StepsBothLegs.bothLegs W.operator *
          (StepsDisplacementFrame.dispBasis (StepsTransport.algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ StepsDisplacementFrame.dispBasis (StepsTransport.algWire A)) * Pm ∧
      Pm * Pmᴴ = 1 := by
  obtain ⟨E, hE, least, Dm, one, e, hAE⟩ := hA
  obtain ⟨E', hE', least', Dm', one', -, -, root, -, hT, hf, -, -⟩ :=
    D.labelWire_labelsPass (controlWire D c).chart entryPeriod positive periodic conjugation
      (controlWire D c).iso inferInstance (controlWire_wire_current D c) (controlWire_copy_current D c)
      (controlWire_ones_current D c) (controlWire_conjugate_current D c) finite W
  have hEE : E' = E := by
    have h1 := (least E' hE').1
    have h2 := (least' E hE).2
    rw [← h2, h1]
  subst hEE
  obtain ⟨σ, hσ⟩ := SymPlGH.SplitExpectationModel.exists_codeAtom_equiv Dm Dm' one one'
  -- `A.E g` is the atom `τ g` of the model of the passage
  let τ : Fin r ≃ Fin Dm'.blockCount := e.trans σ.symm
  have hτ : ∀ g, A.E g = Dm'.codeAtom (τ g) := fun g => by
    rw [hAE, hσ]; simp [τ]
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin q))
  have hs : sqd d ≠ 0 := StepsBaseVector.sqd_ne_zero A i₀
  have hl := Dm'.atomColumnLength_ne_zero root
  set κ : ℂ := (sqd d)⁻¹ * Dm'.atomColumnLength root with hκ
  have κne : κ ≠ 0 := mul_ne_zero (inv_ne_zero hs) hl
  set ch := Dm'.uniformAtomChart root
  set dB := StepsDisplacementFrame.dispBasis (StepsTransport.algWire A)
  set U := scaledPerm τ κ
  set V := (scaledPerm τ κ⁻¹)ᴴ
  have hU : dB = ch * U := by
    ext p g
    simp only [dB, ch, U, StepsDisplacementFrame.dispBasis, basis, StepsTransport.algWire, Matrix.of_apply,
      Matrix.mul_apply, scaledPerm, SymPlGH.SplitExpectationModel.uniformAtomChart,
      SymPlGH.SplitExpectationModel.atomColumnMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.one_mul, mul_ite,
      mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (τ g), if_pos (Finset.mem_univ _), hτ, hκ]
    field_simp
  have hV : ch = dB * V := by
    ext p a
    simp only [dB, ch, V, StepsDisplacementFrame.dispBasis, basis, StepsTransport.algWire, Matrix.of_apply,
      Matrix.mul_apply, scaledPerm, conjTranspose_apply, SymPlGH.SplitExpectationModel.uniformAtomChart,
      SymPlGH.SplitExpectationModel.atomColumnMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.one_mul]
    rw [Finset.sum_eq_single (τ.symm a) (fun g _ hg => by
      rw [if_neg (fun h => hg (by rw [h, Equiv.symm_apply_apply])), star_zero, mul_zero]) (by simp)]
    simp only [Equiv.apply_symm_apply, if_true]
    have hsr : star (sqd d) = sqd d := by simp [sqd]
    have hlr : star (Dm'.atomColumnLength root) = Dm'.atomColumnLength root := by
      simp [SymPlGH.SplitExpectationModel.atomColumnLength]
    rw [hτ, Equiv.apply_symm_apply, hκ]
    try simp only [star_inv₀, star_mul', hsr, hlr]
    field_simp
  set f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms Dm' root
    (successiveCablePassage W.operator W.operator)
  refine ⟨((1 : Matrix X X ℂ) ⊗ₖ V) * f * (U ⊗ₖ (1 : Matrix X X ℂ)), ?_, ?_⟩
  · have hT' : successiveCablePassage W.operator W.operator * (ch ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ ch) * f := hT
    calc StepsBothLegs.bothLegs W.operator * (dB ⊗ₖ (1 : Matrix X X ℂ))
        = successiveCablePassage W.operator W.operator * (ch ⊗ₖ (1 : Matrix X X ℂ)) *
            (U ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [hU, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]; rfl
      _ = ((1 : Matrix X X ℂ) ⊗ₖ ch) * f * (U ⊗ₖ (1 : Matrix X X ℂ)) := by rw [hT']
      _ = ((1 : Matrix X X ℂ) ⊗ₖ dB) * (((1 : Matrix X X ℂ) ⊗ₖ V) * f * (U ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [hV, ← Matrix.one_mul (1 : Matrix X X ℂ), mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  · have fu : f * fᴴ = 1 := hf.unitary.2
    have hUU : U * Uᴴ = (κ * star κ) • (1 : Matrix (Fin Dm'.blockCount) (Fin Dm'.blockCount) ℂ) :=
      scaledPerm_mul_adj τ κ
    have hVV : V * Vᴴ = (κ⁻¹ * star κ⁻¹) • (1 : Matrix (Fin r) (Fin r) ℂ) := scaledPermAdj_mul_adj τ κ⁻¹
    have hst : (κ * star κ) * (κ⁻¹ * star κ⁻¹) = 1 := by
      have : star κ ≠ 0 := star_ne_zero.mpr κne
      rw [star_inv₀]; field_simp
    have e1 : (U ⊗ₖ (1 : Matrix X X ℂ)) * (U ⊗ₖ (1 : Matrix X X ℂ))ᴴ =
        (κ * star κ) • (1 : Matrix (Fin Dm'.blockCount × X) (Fin Dm'.blockCount × X) ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hUU, smul_kronecker,
        one_kronecker_one]
    have e2 : ((1 : Matrix X X ℂ) ⊗ₖ V) * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ =
        (κ⁻¹ * star κ⁻¹) • (1 : Matrix (X × Fin r) (X × Fin r) ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hVV, kronecker_smul,
        one_kronecker_one]
    calc ((1 : Matrix X X ℂ) ⊗ₖ V) * f * (U ⊗ₖ (1 : Matrix X X ℂ)) *
          (((1 : Matrix X X ℂ) ⊗ₖ V) * f * (U ⊗ₖ (1 : Matrix X X ℂ)))ᴴ
        = ((1 : Matrix X X ℂ) ⊗ₖ V) * f * ((U ⊗ₖ (1 : Matrix X X ℂ)) * (U ⊗ₖ (1 : Matrix X X ℂ))ᴴ) * fᴴ *
            ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (κ * star κ) • (((1 : Matrix X X ℂ) ⊗ₖ V) * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) := by
          rw [e1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ f, fu,
            Matrix.mul_one]
      _ = 1 := by rw [e2, smul_smul, hst, one_smul]

open SymPlGH.Paper.StepsTransport SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsChannelBridge
  SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsRuns in
/-- **Lemma 14.42, the algebra of a side, at every wire the colour passes.** Let `𝒜` be the algebra of the side
and let the colour pass a wire `X` by a realisable passage `h`. Then `𝒜` passes `X` by the restriction `P` of
`T^X` (Corollary 13.8(a), Lemma 14.27), and the inverse `P^*` commutes with the passages of the colour through
`X 𝒜` and `𝒜 X`, `𝒜` passed by (14.chart); and, when `X` runs from `1` to `1` and `κ^{(1,1)}` carries `𝒜` into
itself, with those of the other colour. -/
theorem crossing_algebra_of_passage [Nonempty (Fin q)] {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hA : IsAlgebraOfSide D c A) (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (finite : FiniteAt D (neutralChannelWord side))
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
    {p' : Fin b' → D.residuePalette.PortCurrent}
    {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X}
    (W : LabelPacketPassage A₀ side (controlWire D c).chart) :
    ∃ Pm : Matrix (X × Fin r) (Fin r × X) ℂ,
      (bothLegs W.operator * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * Pm ∧ Pm * Pmᴴ = 1) ∧
      (∀ z x, (∑ x', StepsDisplacement.pass (algWire A) x' x ⊗ₖ passageBlock W.operator z x') * Pmᴴ =
        Pmᴴ * ∑ x', passageBlock W.operator x' x ⊗ₖ StepsDisplacement.pass (algWire A) z x') ∧
      ∀ (C : Matrix (Fin q) (Fin q) ℂ) (Rr : Fin q → Fin q → Matrix X X ℂ), PassageBlocks Rr →
        RunsFrom C (passageBlock W.operator) Rr 1 1 →
        (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (algWire A) g) ∈
          Submodule.span ℂ (Set.range (basis (algWire A)))) →
        ∀ y yh, (∑ y', compression (algWire A) C 1 1 y' y ⊗ₖ Rr yh y') * Pmᴴ =
          Pmᴴ * ∑ y', Rr y' y ⊗ₖ compression (algWire A) C 1 1 yh y' := by
  obtain ⟨Pm, hP, hPu⟩ := algebraOfSide_passes D c hA entryPeriod positive periodic conjugation finite W
  have hL : PassageBlocks (passageBlock W.operator) :=
    ⟨fun z x => (W.blocks.hermitian z x).eq, fun z x => (W.blocks.idempotent z x).eq, W.blocks.rowSum,
      W.blocks.columnSum⟩
  exact ⟨Pm, ⟨hP, hPu⟩, (crossing_algebra hL hP hPu).1, (crossing_algebra hL hP hPu).2⟩

end SymPlGH.Paper.StepsLabelsPassSide
