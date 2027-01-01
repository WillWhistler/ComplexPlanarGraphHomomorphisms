module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFamily
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBaseChange
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# The cross laws of codes realized in opened words from their reading over two independent slots

Section 15 (the relative crossing of Lemma 15.16 between `X^1` and `Y^2`, transported through the base
change, is the restriction to the realisation of the second object of the passage of the first through the physical
word, and both commute with the base change and with the equality restriction of slots; the unitary
`X_ ⊗ Y_ → U_K(X^1 ⊗_K Y^2)`, the old coefficient moved by the inverse passages; `W := F(V)`, identified with
`F(V_(R,-1))` through the opening of the source `U`).

A reading over two independent slot pairs (`ReadModel`) takes the maps of a category to matrices, multiplicatively on
actual maps. Two passages and two maps intertwine through such a reading (`ReadModel.Intertwines`) when, in unitary
coordinates, they are the readings of actual maps forming a commuting square; then the matrices intertwine
(`ReadModel.Intertwines.eq`).

The opened word of a code passes the opened word of another by the inverse passages of the outer codes through it at
the pins and by its half-passages at the letters (`OpenedCode.openedCable`); its compression to the code
(`passCompress`, the passing object restricted to the range of the isometry) is the passage of the code
(`OpenedCode.cable_eq_compress`). The passages of a code through the right carriers are those through the left
carriers read along a unitary (Section 15: the right letters are the left ones read along the source), so their
naturality is that of the left ones (`natPass_transport`). The cross laws of a family of codes realized in opened
words follow when the opened passages intertwine, through a reading, the range, the projection and the half-passages
of the others at the left letters, and the crossings are symmetric and fix the coproducts (`crossLaws_of_twoSlot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-- **A reading of a category by matrices** (Lemma 15.17, the reading over two independent slot
pairs): every map is read
as a matrix between the coordinates of its objects, multiplicatively on actual maps. -/
structure ReadModel where
  /-- The category read. -/
  W : Type
  [cat : Category W]
  /-- The actual maps. -/
  act : ∀ {X Y : W}, (X ⟶ Y) → Prop
  /-- The coordinates of an object. -/
  idx : W → Type
  [fin : ∀ X, Fintype (idx X)]
  [dec : ∀ X, DecidableEq (idx X)]
  /-- The reading of a map. -/
  read : ∀ {X Y : W}, (X ⟶ Y) → Matrix (idx Y) (idx X) ℂ
  read_comp : ∀ {X Y Z : W} (f : X ⟶ Y) (g : Y ⟶ Z), act f → act g → read (f ≫ g) = read g * read f

attribute [instance] ReadModel.cat ReadModel.fin ReadModel.dec

namespace ReadModel

variable (R : ReadModel)

/-- **Two passages and two maps intertwine through the reading**: in unitary coordinates, the passages are the
readings of actual maps `x₁`, `x₂` and the maps the readings of actual maps `yL`, `yR` with `yL ≫ x₂ = x₁ ≫ yR`. -/
def Intertwines {P₁ P₂ Q₁ Q₂ : Type} [Fintype P₁] [Fintype P₂] [Fintype Q₁] [Fintype Q₂]
    (A₁ : Matrix Q₁ P₁ ℂ) (A₂ : Matrix Q₂ P₂ ℂ) (ML : Matrix P₂ P₁ ℂ) (MR : Matrix Q₂ Q₁ ℂ) : Prop :=
  ∃ (s₁ t₁ s₂ t₂ : R.W) (Ψ₁ : Matrix (R.idx s₁) P₁ ℂ) (Φ₁ : Matrix (R.idx t₁) Q₁ ℂ) (Ψ₂ : Matrix (R.idx s₂) P₂ ℂ)
    (Φ₂ : Matrix (R.idx t₂) Q₂ ℂ) (x₁ : s₁ ⟶ t₁) (x₂ : s₂ ⟶ t₂) (yL : s₁ ⟶ s₂) (yR : t₁ ⟶ t₂),
    Ψ₂ * Ψ₂ᴴ = 1 ∧ Φ₁ * Φ₁ᴴ = 1 ∧ R.act x₁ ∧ R.act x₂ ∧ R.act yL ∧ R.act yR ∧
      A₁ = Φ₁ᴴ * R.read x₁ * Ψ₁ ∧ A₂ = Φ₂ᴴ * R.read x₂ * Ψ₂ ∧ ML = Ψ₂ᴴ * R.read yL * Ψ₁ ∧
      MR = Φ₂ᴴ * R.read yR * Φ₁ ∧ yL ≫ x₂ = x₁ ≫ yR

/-- **Intertwining through the reading gives intertwining matrices.** -/
theorem Intertwines.eq {R : ReadModel} {P₁ P₂ Q₁ Q₂ : Type} [Fintype P₁] [Fintype P₂] [Fintype Q₁] [Fintype Q₂]
    {A₁ : Matrix Q₁ P₁ ℂ} {A₂ : Matrix Q₂ P₂ ℂ} {ML : Matrix P₂ P₁ ℂ} {MR : Matrix Q₂ Q₁ ℂ}
    (h : R.Intertwines A₁ A₂ ML MR) : A₂ * ML = MR * A₁ := by
  obtain ⟨s₁, t₁, s₂, t₂, Ψ₁, Φ₁, Ψ₂, Φ₂, x₁, x₂, yL, yR, hΨ₂, hΦ₁, a₁, a₂, aL, aR, rfl, rfl, rfl, rfl, sq⟩ := h
  have e := congrArg R.read sq
  rw [R.read_comp _ _ aL a₂, R.read_comp _ _ a₁ aR] at e
  calc Φ₂ᴴ * R.read x₂ * Ψ₂ * (Ψ₂ᴴ * R.read yL * Ψ₁)
      = Φ₂ᴴ * (R.read x₂ * R.read yL) * Ψ₁ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ψ₂ Ψ₂ᴴ, hΨ₂, Matrix.one_mul]
    _ = Φ₂ᴴ * (R.read yR * R.read x₁) * Ψ₁ := by rw [e]
    _ = Φ₂ᴴ * R.read yR * Φ₁ * (Φ₁ᴴ * R.read x₁ * Ψ₁) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Φ₁ Φ₁ᴴ, hΦ₁, Matrix.one_mul]

/-- **Intertwining through the reading survives a change of the coordinates**: the passages and the maps multiplied
by matrices that are coisometries on the source of the second passage and on the target of the first. -/
theorem Intertwines.of_conj {R : ReadModel} {P₁ P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂' : Type} [Fintype P₁] [Fintype P₂]
    [Fintype Q₁] [Fintype Q₂] [Fintype P₁'] [Fintype P₂'] [Fintype Q₁'] [Fintype Q₂'] [DecidableEq P₂]
    [DecidableEq Q₁]
    {A₁ : Matrix Q₁ P₁ ℂ} {A₂ : Matrix Q₂ P₂ ℂ} {ML : Matrix P₂ P₁ ℂ} {MR : Matrix Q₂ Q₁ ℂ}
    (h : R.Intertwines A₁ A₂ ML MR) (U₁ : Matrix P₁ P₁' ℂ) (U₂ : Matrix P₂ P₂' ℂ) (V₁ : Matrix Q₁ Q₁' ℂ)
    (V₂ : Matrix Q₂ Q₂' ℂ) (hU₂ : U₂ * U₂ᴴ = 1) (hV₁ : V₁ * V₁ᴴ = 1)
    {A₁' : Matrix Q₁' P₁' ℂ} {A₂' : Matrix Q₂' P₂' ℂ} {ML' : Matrix P₂' P₁' ℂ} {MR' : Matrix Q₂' Q₁' ℂ}
    (e₁ : A₁' = V₁ᴴ * A₁ * U₁) (e₂ : A₂' = V₂ᴴ * A₂ * U₂) (eL : ML' = U₂ᴴ * ML * U₁)
    (eR : MR' = V₂ᴴ * MR * V₁) :
    R.Intertwines A₁' A₂' ML' MR' := by
  obtain ⟨s₁, t₁, s₂, t₂, Ψ₁, Φ₁, Ψ₂, Φ₂, x₁, x₂, yL, yR, hΨ₂, hΦ₁, a₁, a₂, aL, aR, rfl, rfl, rfl, rfl, sq⟩ := h
  subst e₁ e₂ eL eR
  refine ⟨s₁, t₁, s₂, t₂, Ψ₁ * U₁, Φ₁ * V₁, Ψ₂ * U₂, Φ₂ * V₂, x₁, x₂, yL, yR, ?_, ?_, a₁, a₂, aL, aR, ?_, ?_, ?_,
    ?_, sq⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂, hU₂, Matrix.one_mul, hΨ₂]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₁, hV₁, Matrix.one_mul, hΦ₁]
  all_goals simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Intertwining through the reading survives a reindexing** of the sources and the targets of the passages along
equivalences. -/
theorem Intertwines.of_reindex {R : ReadModel} {P₁ P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂' : Type} [Fintype P₁] [Fintype P₂]
    [Fintype Q₁] [Fintype Q₂] [Fintype P₁'] [Fintype P₂'] [Fintype Q₁'] [Fintype Q₂']
    {A₁ : Matrix Q₁ P₁ ℂ} {A₂ : Matrix Q₂ P₂ ℂ} {ML : Matrix P₂ P₁ ℂ} {MR : Matrix Q₂ Q₁ ℂ}
    (h : R.Intertwines A₁ A₂ ML MR) (eP₁ : P₁' ≃ P₁) (eP₂ : P₂' ≃ P₂) (eQ₁ : Q₁' ≃ Q₁) (eQ₂ : Q₂' ≃ Q₂)
    {A₁' : Matrix Q₁' P₁' ℂ} {A₂' : Matrix Q₂' P₂' ℂ} {ML' : Matrix P₂' P₁' ℂ} {MR' : Matrix Q₂' Q₁' ℂ}
    (e₁ : A₁' = A₁.submatrix eQ₁ eP₁) (e₂ : A₂' = A₂.submatrix eQ₂ eP₂) (eL : ML' = ML.submatrix eP₂ eP₁)
    (eR : MR' = MR.submatrix eQ₂ eQ₁) :
    R.Intertwines A₁' A₂' ML' MR' := by
  obtain ⟨s₁, t₁, s₂, t₂, Ψ₁, Φ₁, Ψ₂, Φ₂, x₁, x₂, yL, yR, hΨ₂, hΦ₁, a₁, a₂, aL, aR, rfl, rfl, rfl, rfl, sq⟩ := h
  subst e₁ e₂ eL eR
  refine ⟨s₁, t₁, s₂, t₂, Ψ₁.submatrix id eP₁, Φ₁.submatrix id eQ₁, Ψ₂.submatrix id eP₂, Φ₂.submatrix id eQ₂, x₁,
    x₂, yL, yR, ?_, ?_, a₁, a₂, aL, aR, ?_, ?_, ?_, ?_, sq⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hΨ₂, Matrix.submatrix_id_id]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hΦ₁, Matrix.submatrix_id_id]
  all_goals rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id]

end ReadModel

/-! ## The compression of a passage to the range of the passing object -/

section Compress

variable {U H X Y Z : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The compression of a passage to an isometry of the passing object**: `(1 ⊗ J)ᴴ T (J ⊗ 1)`; when `T` keeps the
range of `J`, the passage of the range through the carrier. -/
def passCompress (J : Matrix U H ℂ) (T : Matrix (Y × U) (U × Y) ℂ) : Matrix (Y × H) (H × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ * T * (J ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The compression of a passage is the adjoint of the restriction of the carrier of its adjoint. -/
theorem passCompress_eq_restrict (J : Matrix U H ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    passCompress J T = (restrictProbePassage J Tᴴ)ᴴ := by
  simp only [passCompress, restrictProbePassage_eq_kron, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The compression of a successive passage is the successive compression** when the second passage keeps the
range. -/
theorem passCompress_successive (J : Matrix U H ℂ) (iso : Jᴴ * J = 1) (L : Matrix (X × U) (U × X) ℂ)
    (R : Matrix (Y × U) (U × Y) ℂ)
    (keep : R * ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Jᴴ)) * R) :
    passCompress J (successiveCarrierPassage L R) =
      successiveCarrierPassage (passCompress J L) (passCompress J R) := by
  have support : Rᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * Rᴴ := by
    have h := congrArg Matrix.conjTranspose keep
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  rw [passCompress_eq_restrict, passCompress_eq_restrict, passCompress_eq_restrict]
  unfold successiveCarrierPassage
  simp only [Matrix.conjTranspose_conjTranspose]
  rw [restrictProbePassage_successive J Lᴴ Rᴴ (restrictProbePassage_block_slide_of_projection Rᴴ J iso support)]

/-- **Carrier naturality passes to the compression.** -/
theorem passCompress_carrier (J : Matrix U H ℂ) {source : Matrix (Y × U) (U × Y) ℂ}
    {target : Matrix (Z × U) (U × Z) ℂ} {M : Matrix Z Y ℂ}
    (h : target * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * source) :
    passCompress J target * ((1 : Matrix H H ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix H H ℂ)) * passCompress J source := by
  have e1 : (J ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ M) =
      ((1 : Matrix U U ℂ) ⊗ₖ M) * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have e2 : ((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * (M ⊗ₖ (1 : Matrix U U ℂ)) =
      (M ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
    simp only [Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unfold passCompress
  calc ((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * target * (J ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ M)
      = ((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * target * ((J ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ M)) := by
        rw [Matrix.mul_assoc]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * (target * ((1 : Matrix U U ℂ) ⊗ₖ M)) * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * (M ⊗ₖ (1 : Matrix U U ℂ)) * source * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = (M ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ J)ᴴ * source * (J ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [e2]; simp only [Matrix.mul_assoc]

/-- The compression of the literal exchange is the literal exchange. -/
theorem passCompress_literal (J : Matrix U H ℂ) (iso : Jᴴ * J = 1) :
    passCompress J (coordinateCodeExchange (D := U) (X := Y)) = coordinateCodeExchange (D := H) (X := Y) := by
  rw [passCompress_eq_restrict, literal_adjoint]
  have e : restrictProbePassage J (coordinateCodeExchange (D := Y) (X := U)) =
      coordinateCodeExchange (D := Y) (X := H) := by
    ext ⟨h, y⟩ ⟨y', h'⟩
    change (Jᴴ * passageBlock (coordinateCodeExchange (D := Y) (X := U)) y y' * J) h h' = _
    rw [coordinateCodeExchange_block]
    by_cases hy : y = y'
    · subst hy
      simp [iso, coordinateCodeExchange, Matrix.one_apply, and_comm]
    · simp [hy, coordinateCodeExchange, Matrix.one_apply]
  rw [e, literal_adjoint]

/-- **The passage of a successive passage keeps a range kept by both passages.** -/
theorem successiveCarrierPassage_keep {E : Matrix U U ℂ} (hE : Eᴴ = E) {L : Matrix (X × U) (U × X) ℂ}
    {R : Matrix (Y × U) (U × Y) ℂ} (hL : MatrixPassNatural L L E) (hR : MatrixPassNatural R R E) :
    MatrixPassNatural (successiveCarrierPassage L R) (successiveCarrierPassage L R) E :=
  successiveCarrierPassage_baseNatural L R E hE hL hR

/-- **Carrier naturality under a unitary change of both carriers**: `J₂ᴴ M J₁` intertwines the restricted
passages. -/
theorem restrict_carrier_conj {Y₁ Y₂ Z₁ Z₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂] {T₁ : Matrix (Y₁ × U) (U × Y₁) ℂ}
    {T₂ : Matrix (Y₂ × U) (U × Y₂) ℂ} {M : Matrix Y₂ Y₁ ℂ}
    (h : T₂ * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * T₁)
    (J₁ : Matrix Y₁ Z₁ ℂ) (J₂ : Matrix Y₂ Z₂ ℂ) (h₁ : J₁ * J₁ᴴ = 1) (h₂ : J₂ * J₂ᴴ = 1) :
    restrictProbePassage J₂ T₂ * ((1 : Matrix U U ℂ) ⊗ₖ (J₂ᴴ * M * J₁)) =
      ((J₂ᴴ * M * J₁) ⊗ₖ (1 : Matrix U U ℂ)) * restrictProbePassage J₁ T₁ := by
  rw [restrictProbePassage_eq_kron, restrictProbePassage_eq_kron]
  calc (J₂ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * T₂ * ((1 : Matrix U U ℂ) ⊗ₖ J₂) * ((1 : Matrix U U ℂ) ⊗ₖ (J₂ᴴ * M * J₁))
      = (J₂ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * (T₂ * ((1 : Matrix U U ℂ) ⊗ₖ M)) * ((1 : Matrix U U ℂ) ⊗ₖ J₁) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [← Matrix.mul_assoc J₂, h₂, Matrix.one_mul]
    _ = (J₂ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * ((M ⊗ₖ (1 : Matrix U U ℂ)) * T₁) * ((1 : Matrix U U ℂ) ⊗ₖ J₁) := by
        rw [h]
    _ = ((J₂ᴴ * M * J₁) ⊗ₖ (1 : Matrix U U ℂ)) * ((J₁ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * T₁ *
          ((1 : Matrix U U ℂ) ⊗ₖ J₁)) := by
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [Matrix.mul_assoc (J₂ᴴ * M) J₁ J₁ᴴ, h₁, Matrix.mul_one]

/-- **The range of the passing object at the input of a successive passage** is at the input of the first passage. -/
theorem successiveCarrierPassage_mul_kron (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ)
    (E : Matrix U U ℂ) :
    successiveCarrierPassage l r * (E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      successiveCarrierPassage (l * (E ⊗ₖ (1 : Matrix X X ℂ))) r := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  simp only [Matrix.mul_apply, successiveCarrierPassage_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A map of the passing object between the two passages of a successive passage** moves to the input of the
second. -/
theorem successiveCarrierPassage_kron_mul (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ)
    (E : Matrix U U ℂ) :
    successiveCarrierPassage (((1 : Matrix X X ℂ) ⊗ₖ E) * l) r =
      successiveCarrierPassage l (r * (E ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  simp only [Matrix.mul_apply, successiveCarrierPassage_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The compression of a passage cut by the range at its input is the compression of the passage.** -/
theorem passCompress_cut (J : Matrix U H ℂ) (iso : Jᴴ * J = 1) (T : Matrix (Y × U) (U × Y) ℂ) :
    passCompress J (T * ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) = passCompress J T := by
  unfold passCompress
  rw [Matrix.mul_assoc _ _ (J ⊗ₖ (1 : Matrix Y Y ℂ)), Matrix.mul_assoc T, ← Matrix.mul_kronecker_mul,
    Matrix.mul_assoc J, iso, Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end Compress

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-! ## The opened word of a code passing an opened word -/

namespace OpenedCode

variable (O : OpenedCode S)

/-- The half-passage of the opened word of the code through a degree letter: the member `passA` at a letter of
charge `±1`, the literal exchange elsewhere. -/
def letterPassA (a : Fin (Charged.dLetters period)) :
    Matrix (Fin q × openedIdx S O.word) (openedIdx S O.word × Fin q) ℂ :=
  if ha : Charged.IsKeptD period a then O.passA a ha else coordinateCodeExchange

/-- At a kept letter, the letter passage through the slot `A` is its passage. -/
theorem letterPassA_kept (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    O.letterPassA a = O.passA a ha := by
  simp [letterPassA, ha]

/-- **The passage of the opened word of the code through an opened word** (Lemma 15.17 of (b): the pins of the
second word are passed by the inverse passages of the outer codes, its letters by the half-passages): the inverses of
the passages of the two outer codes through the opened word of the code, then the half-passages at the letters. -/
def openedCable (w : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S w × openedIdx S O.word) (openedIdx S O.word × openedIdx S w) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (oldCable S false O.word)ᴴ (oldCable S true O.word)ᴴ)
    (listCable O.letterPassA w)

/-- The range of the code is Hermitian. -/
theorem E_hermitian : (O.emb * O.embᴴ)ᴴ = O.emb * O.embᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The inverse passage of an outer code through the opened word keeps the range of the code. -/
alias oldCable_adjoint_keep := SymPlGH.Evaluation.Odd.Record.OpenedCode.oldCable_adj_keep

/-- The half-passage of the opened word at a letter keeps the range of the code. -/
theorem letterPassA_keep (a : Fin (Charged.dLetters period)) :
    MatrixPassNatural (O.letterPassA a) (O.letterPassA a) (O.emb * O.embᴴ) := by
  unfold letterPassA
  split
  · exact O.passRange a _
  · exact literal_passNatural _

/-- The passage of the opened word through a word of letters keeps the range of the code. -/
theorem listCable_keep : ∀ w : List (Fin (Charged.dLetters period)),
    MatrixPassNatural (listCable O.letterPassA w) (listCable O.letterPassA w) (O.emb * O.embᴴ)
  | [] => literal_passNatural _
  | a :: w => successiveCarrierPassage_keep O.E_hermitian (O.letterPassA_keep a) (listCable_keep w)

/-- **The passage of the opened word through an opened word keeps the range of the code.** -/
theorem openedCable_keep (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural (O.openedCable w) (O.openedCable w) (O.emb * O.embᴴ) :=
  successiveCarrierPassage_keep O.E_hermitian
    (successiveCarrierPassage_keep O.E_hermitian (O.oldCable_adjoint_keep false) (O.oldCable_adjoint_keep true))
    (O.listCable_keep w)

/-- The inverse passage of an outer code through the code is the compression of its inverse passage through the
opened word. -/
theorem oldMix_adjoint_eq (o : Bool) :
    (oldMix S O.code O.word O.emb o)ᴴ = passCompress O.emb (oldCable S o O.word)ᴴ := by
  rw [passCompress_eq_restrict, Matrix.conjTranspose_conjTranspose, oldMix_eq_restrict]

/-- At a letter of charge `±1` the half-passage of the code is the compression of the member. -/
theorem letterPass_eq_compress (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    O.letterPass a = passCompress O.emb (O.letterPassA a) := by
  rw [O.letterPass_kept a ha, O.letterPassA_kept a ha, ← O.passEq a ha]
  unfold passCompress
  rfl

/-- The passage of the code through a word of letters of charge `±1` is the compression of the passage of the opened
word. -/
theorem wordCable_eq_compress : ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, Charged.IsKeptD period a) →
    O.wordCable w = passCompress O.emb (listCable O.letterPassA w)
  | [], _ => (passCompress_literal O.emb O.embIso).symm
  | a :: w, h => by
    show successiveCarrierPassage (O.letterPass a) (listCable O.letterPass w) = _
    rw [show listCable O.letterPassA (a :: w) = successiveCarrierPassage (O.letterPassA a) (listCable O.letterPassA w)
      from rfl, passCompress_successive O.emb O.embIso _ _ (O.listCable_keep w),
      ← O.letterPass_eq_compress a (h a List.mem_cons_self)]
    exact congrArg _ (wordCable_eq_compress w fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **The passage of the code through an opened word is the compression of the passage of its opened word**
(Lemma 15.17: the passage of the code is the restriction of the passage of its realisation). -/
theorem cable_eq_compress (w : List (Fin (Charged.dLetters period))) (hw : ∀ a ∈ w, Charged.IsKeptD period a) :
    O.cable w = passCompress O.emb (O.openedCable w) := by
  unfold cable openedCable
  rw [passCompress_successive O.emb O.embIso _ _ (O.listCable_keep w),
    passCompress_successive O.emb O.embIso _ _ (O.oldCable_adjoint_keep true),
    ← O.oldMix_adjoint_eq, ← O.oldMix_adjoint_eq, ← O.wordCable_eq_compress w hw]

/-- **The passage of the opened word through an opened word cut by the range of the code at its input.** -/
def cutCable (w : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S w × openedIdx S O.word) (openedIdx S O.word × openedIdx S w) ℂ :=
  O.openedCable w * ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S w) (openedIdx S w) ℂ))

/-- **The cut passage is the cable through the letters cut at its input after the inverse passages of the outer
codes**, the outer codes keeping the range. -/
theorem openedCable_cut_eq (w : List (Fin (Charged.dLetters period))) :
    successiveCarrierPassage (successiveCarrierPassage (oldCable S false O.word)ᴴ (oldCable S true O.word)ᴴ)
        (listCable O.letterPassA w * ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period)
          => q) w) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ))) = O.cutCable w := by
  have hk := successiveCarrierPassage_keep O.E_hermitian (O.oldCable_adjoint_keep false) (O.oldCable_adjoint_keep true)
  unfold cutCable openedCable
  rw [← successiveCarrierPassage_kron_mul, ← hk, ← successiveCarrierPassage_mul_kron]

end OpenedCode

/-! ## The right letters read along a unitary -/

/-- The successive passage through a letter read along a unitary and a carrier is the successive passage read along
the unitary on the letter. -/
theorem successive_restrict_left {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    (u : Matrix (Fin q) (Fin q) ℂ) (L : Matrix (Fin q × H) (H × Fin q) ℂ) (C : Matrix (Y × H) (H × Y) ℂ) :
    successiveCarrierPassage (restrictProbePassage u L) C =
      restrictProbePassage (u ⊗ₖ (1 : Matrix Y Y ℂ)) (successiveCarrierPassage L C) := by
  ext ⟨⟨x, y⟩, h⟩ ⟨h', ⟨x', y'⟩⟩
  rw [successiveCarrierPassage_apply]
  change _ = ((u ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * passageBlock (successiveCarrierPassage L C) h h' *
    (u ⊗ₖ (1 : Matrix Y Y ℂ))) (x, y) (x', y')
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passageBlock, successiveCarrierPassage_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, restrictProbePassage, Matrix.of_apply, Matrix.conjTranspose_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The successive passage through a carrier and a letter read along a unitary is the successive passage read along
the unitary on the letter. -/
theorem successive_restrict_right {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    (u : Matrix (Fin q) (Fin q) ℂ) (C : Matrix (Y × H) (H × Y) ℂ) (L : Matrix (Fin q × H) (H × Fin q) ℂ) :
    successiveCarrierPassage C (restrictProbePassage u L) =
      restrictProbePassage ((1 : Matrix Y Y ℂ) ⊗ₖ u) (successiveCarrierPassage C L) := by
  ext ⟨⟨y, x⟩, h⟩ ⟨h', ⟨y', x'⟩⟩
  rw [successiveCarrierPassage_apply]
  change _ = (((1 : Matrix Y Y ℂ) ⊗ₖ u)ᴴ * passageBlock (successiveCarrierPassage C L) h h' *
    ((1 : Matrix Y Y ℂ) ⊗ₖ u)) (y, x) (y', x')
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passageBlock, successiveCarrierPassage_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, restrictProbePassage, Matrix.of_apply, Matrix.conjTranspose_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Naturality at a letter read along a unitary** (Section 15: the right letters are the left ones read along the
source): if the passages of the first object through the letter and the half-passage of the second object are read
along a unitary `u` of the letter, the naturality of the passage of the first through the second carries over. -/
theorem natPass_transport {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    (u : Matrix (Fin q) (Fin q) ℂ) (hu : u * uᴴ = 1) (L : Matrix (Fin q × H) (H × Fin q) ℂ)
    (C : Matrix (O × H) (H × O) ℂ) (Pt : Matrix (Fin q × O) (O × Fin q) ℂ)
    (h : ∀ b b' : H, passageBlock (successiveCarrierPassage L C) b b' * Pt =
      Pt * passageBlock (successiveCarrierPassage C L) b b') :
    ∀ b b' : H, passageBlock (successiveCarrierPassage (restrictProbePassage u L) C) b b' *
        restrictProbePassage u Pt =
      restrictProbePassage u Pt * passageBlock (successiveCarrierPassage C (restrictProbePassage u L)) b b' := by
  have hk := (matrixCarrierNaturality_iff_block (successiveCarrierPassage C L) (successiveCarrierPassage L C) Pt).mpr h
  have hc := restrict_carrier_conj hk ((1 : Matrix O O ℂ) ⊗ₖ u) (u ⊗ₖ (1 : Matrix O O ℂ))
    (by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hu,
      Matrix.one_mul, Matrix.one_kronecker_one])
    (by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hu,
      Matrix.one_mul, Matrix.one_kronecker_one])
  have hP : (u ⊗ₖ (1 : Matrix O O ℂ))ᴴ * Pt * ((1 : Matrix O O ℂ) ⊗ₖ u) = restrictProbePassage u Pt := by
    rw [restrictProbePassage_eq_kron, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hP, ← successive_restrict_left, ← successive_restrict_right] at hc
  exact (matrixCarrierNaturality_iff_block _ _ _).mp hc

/-! ## The cross laws from the reading over two independent slots -/

/-- **The reading of codes realized in opened words over two independent slots** (Lemma 15.17, proofs of (a) and (b),
Section 15): the passage of the opened word of every code through the opened word of every code, cut by the range of
the first code at its input, intertwines, through a reading, the range and the projection of the second code, and
through the opened word beside a letter of the left shore its half-passage; the half-passages through the right
carriers are those through the left carriers of the same grade read along a unitary of the letter (the source
identification); and the crossings are symmetric and fix the coproducts. -/
structure TwoSlotReads {τ : Type} (Dt : τ → OpenedCode S) where
  model : ReadModel
  natE : ∀ s t, model.Intertwines ((Dt s).cutCable (Dt t).word) ((Dt s).cutCable (Dt t).word)
    ((1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ) ⊗ₖ ((Dt t).emb * (Dt t).embᴴ))
    (((Dt t).emb * (Dt t).embᴴ) ⊗ₖ (1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ))
  natProgram : ∀ s t, model.Intertwines ((Dt s).cutCable (Dt t).word) ((Dt s).cutCable (Dt t).word)
    ((1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ) ⊗ₖ
      ((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ))
    (((Dt t).emb * (Dt t).code.P * (Dt t).embᴴ) ⊗ₖ
      (1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ))
  natPassL : ∀ s t a (ha : Charged.IsKeptD period a),
    (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false → model.Intertwines
      (successiveCarrierPassage ((Dt s).openedCable (Dt t).word) ((Dt s).passA a ha) *
        (((Dt s).emb * (Dt s).embᴴ) ⊗ₖ
          (1 : Matrix (openedIdx S (Dt t).word × Fin q) (openedIdx S (Dt t).word × Fin q) ℂ)))
      (successiveCarrierPassage ((Dt s).passA a ha) ((Dt s).openedCable (Dt t).word) *
        (((Dt s).emb * (Dt s).embᴴ) ⊗ₖ
          (1 : Matrix (Fin q × openedIdx S (Dt t).word) (Fin q × openedIdx S (Dt t).word) ℂ)))
      ((1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ) ⊗ₖ (Dt t).passA a ha)
      ((Dt t).passA a ha ⊗ₖ (1 : Matrix (openedIdx S (Dt s).word) (openedIdx S (Dt s).word) ℂ))
  /-- The unitaries of the letters of the kept grades (the source and its conjugate). -/
  src : Charged.KeptGrade period → Matrix (Fin q) (Fin q) ℂ
  src_unitary : ∀ m, src m * (src m)ᴴ = 1
  /-- The half-passages through the right carriers are those through the left carriers read along the source. -/
  passV_eq : ∀ t m, (Dt t).passV m = restrictProbePassage (src m) ((Dt t).passW m)
  /-- The half-passage at a right letter is the one at the left letter of its grade read along the source. -/
  passA_right : ∀ t a (ha : Charged.IsKeptD period a),
    (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true →
      (Dt t).passA a ha = restrictProbePassage (src (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
        ((Dt t).passA (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
          (Charged.isKeptD_keptDLetter period false _))
  symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
    (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)
  comm : ∀ s, newCross (Dt s) (Dt s) * ((Dt s).code.m)ᴴ = ((Dt s).code.m)ᴴ

/-- **A map of the opened word of the second code intertwined by the cut passage of the first is intertwined by the
passage of the first code.** -/
theorem OpenedCode.cable_carrier_cut (Os Ot : OpenedCode S)
    {M : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ}
    (h : Os.cutCable Ot.word * ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) * Os.cutCable Ot.word) :
    ∀ b b', passageBlock (Os.cable Ot.word) b b' * M = M * passageBlock (Os.cable Ot.word) b b' := by
  rw [Os.cable_eq_compress _ Ot.kept, ← passCompress_cut Os.emb Os.embIso]
  exact (matrixCarrierNaturality_iff_block _ _ _).mp (passCompress_carrier Os.emb h)

section CrossLaws

variable {τ : Type} {Dt : τ → OpenedCode S}

/-- The naturality of the passage of a code at a letter of the left shore, from the intertwining of the opened
passages. -/
theorem TwoSlotReads.natPass_left (R : TwoSlotReads Dt) (s t : τ) (a : Fin (Charged.dLetters period))
    (ha : Charged.IsKeptD period a) (hl : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false)
    (b b' : (Dt s).code.H) :
    passageBlock (successiveCarrierPassage ((Dt s).letterPass a) ((Dt s).cable (Dt t).word)) b b' *
        (Dt t).passA a ha =
      (Dt t).passA a ha * passageBlock (successiveCarrierPassage ((Dt s).cable (Dt t).word) ((Dt s).letterPass a))
        b b' := by
  have h := passCompress_carrier (Dt s).emb (R.natPassL s t a ha hl).eq
  rw [passCompress_cut (Dt s).emb (Dt s).embIso, passCompress_cut (Dt s).emb (Dt s).embIso] at h
  rw [passCompress_successive (Dt s).emb (Dt s).embIso _ _ ((Dt s).openedCable_keep _),
    passCompress_successive (Dt s).emb (Dt s).embIso _ _ ((Dt s).passRange a ha),
    ← (Dt s).cable_eq_compress _ (Dt t).kept, ← (Dt s).letterPassA_kept a ha,
    ← (Dt s).letterPass_eq_compress a ha] at h
  exact (matrixCarrierNaturality_iff_block _ _ _).mp h b b'

/-- At a letter of the right shore the half-passage of a code is the one at the left letter of its grade read along
the source. -/
theorem TwoSlotReads.letterPass_right (R : TwoSlotReads Dt) (s : τ) (a : Fin (Charged.dLetters period))
    (ha : Charged.IsKeptD period a) (hr : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    (Dt s).letterPass a = restrictProbePassage (R.src (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
      ((Dt s).letterPass (Charged.keptDLetter period false
        (Charged.keptGradeOf period (Charged.chargeOf period a) ha))) := by
  rw [(Dt s).letterPass_kept a ha, (Dt s).letterPass_kept _ (Charged.isKeptD_keptDLetter period false _),
    Charged.keptSel_keptDLetter]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Charged.keptSel
  simp only [hr, ↓reduceIte]
  exact R.passV_eq s _

end CrossLaws

/-- **The cross laws from the reading over two independent slots** (Lemma 15.17: the crossings, transported through
(b), commute with the base change; their naturality for the structure maps is that of Lemma 15.16 read there; Section
15: the right letters are the left ones read along the source). -/
theorem crossLaws_of_twoSlot {τ : Type} (Dt : τ → OpenedCode S) (R : TwoSlotReads Dt) : CrossLaws Dt where
  natE s t := OpenedCode.cable_carrier_cut (Dt s) (Dt t) (R.natE s t).eq
  natProgram s t := OpenedCode.cable_carrier_cut (Dt s) (Dt t) (R.natProgram s t).eq
  natPass s t a ha := by
    cases hs : (Charged.letterEquiv period (Charged.chargeOf period a)).1
    · exact R.natPass_left s t a ha hs
    · intro b b'
      rw [R.letterPass_right s a ha hs, R.passA_right t a ha hs]
      exact natPass_transport _ (R.src_unitary _) _ _ _
        (R.natPass_left s t _ (Charged.isKeptD_keptDLetter period false _)
          (by rw [Charged.letterEquiv_keptDLetter])) b b'
  symm := R.symm
  comm := R.comm

end SymPlGH.Evaluation.Odd.Record
