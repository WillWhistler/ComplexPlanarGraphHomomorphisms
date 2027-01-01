module

public import SymPlGH.Evaluation.Odd.Fine.PassageRestrict
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.Checkerboard.CheckerboardSourceMateCube
public import SymPlGH.Evaluation.Frames.LeftTensorOneKron

/-!
# The full-frame padded passage in front form: its COPY law and unit law (Lemma 15.16)

Lemma 15.16 and its padding: conjugating the padded relative crossing by the two
presentations gives the ordinary unitary `D_L ⊗ Z_T → Z_T ⊗ D_L`, natural for the COPY of `D_L` (the two
consecutive contractions on two inputs are the free presentation of `pF(D_L ⊗ D_L)`, the old passage being
product-natural), with genuine unitary mates and the unit flip.

Let `N : X ⊗ Yd ⊗ Yz → X ⊗ Yz ⊗ Yd` be a full-frame matrix (the full member of a map `D ⊗ Z → Z ⊗ D` of words, `X` the
frame, `Yd` and `Yz` the coordinates of the base words of `D` and `Z`) and `c` the passage of the frame through the
carrier of `D`.

* `frontPass c N`: **the front form** `N Πᴴ`, the coordinates `Yd` moved in front of the frame by the inverse of the
  frame passage, read as a passage of `Yd` through `X ⊗ Yz`; on the range of an isometry `ι` it is the restricted
  passage `rangePass c N ι` (`rangePass_eq_restrict`).
* `insideBlock N v d`, `frameLabel c e a`: the blocks of `N` and of the frame passage with fixed labels of `Yd`; the
  blocks of the front form are `Σ_d N_(v d) c_(w d)ᴴ` (`passageBlock_frontPass`); the labels of a coisometric frame
  passage are coisometric (`frameLabel_coisometry`) and carry the transported naturality of `gᴴ`
  (`frameLabel_natural`).
* `cablePair c N₁ N₂`, `ltensorBlock`: the full member of the two-strand passage `α (N₁ ⊗ 1) α⁻¹ (1 ⊗ N₂) α` (the
  second strand first) in frame coordinates, with its blocks (`cablePair_apply`, `ltensorBlock_eq`).
* `CopyMember c g cZ N`, `UnitMember cZ N E`, `RangeSupported E N`: the COPY square for a map `g` of the coordinates
  of `D` and the unit square of the full members, and the support of `N` in the range of `E ⊗ 1`; in blocks
  (`insideBlock_copy_of_member`, `insideBlock_unit_of_member`, `insideBlock_support`) the unit square reads
  `Σ_d N_(v d) = E`.
* `copy_of_blockLaws`: the block calculation; `frontPass_copyNatural`: **if the full members satisfy the COPY square
  for `g`, and the frame passage is unitary and carries `gᴴ` through the tensor carrier, then the front form is
  natural for `g`** in the sense of `MatrixPassNatural`; `frontPass_unit`: its blocks at each output label sum to `E`
  when those of `N` do and the frame passage has carrier row sums.
* `rangePass_copyNatural`, `rangePass_unit`: the same laws for the restricted passage on the range of `E`.
* `framePassage_hom_block`: a natural map of carriers intertwines the blocks of the frame passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section Sums

/-- Three finite sums in reverse order. -/
theorem sum_reverse₃ {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The outer of four finite sums moved inside. -/
theorem sum_rotate₄ {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Sums

section Blocks

variable {K Yd : Type} [Fintype K] [DecidableEq K] [Fintype Yd] [DecidableEq Yd]

/-- **The block calculation of the COPY law**: blocks `Σ_d ν_(v d) θ_(w d)ᴴ` of a passage are natural for `g` when the
blocks `θ` are the blocks of a coisometry with the transported naturality of `gᴴ`, and the inside blocks `ν` satisfy
the naturality of the full members. -/
theorem copy_of_blockLaws (ν θ : Yd → Yd → Matrix K K ℂ) (g : Matrix Yd (Yd × Yd) ℂ)
    (U : ∀ e a, ∑ a', θ e a' * (θ a a')ᴴ = if e = a then 1 else 0)
    (nat : ∀ a b d, ∑ a', ∑ d₂, g d (a', d₂) • ((θ a a')ᴴ * (θ b d₂)ᴴ) = ∑ w, g w (a, b) • (θ w d)ᴴ)
    (H : ∀ v a b, ∑ d, g d (a, b) • ν v d =
      ∑ e, (∑ w₁, ∑ w₂, g v (w₁, w₂) • ∑ d₁, ν w₁ d₁ * (θ e d₁)ᴴ * ν w₂ b) * θ e a)
    (v a b : Yd) :
    ∑ w, g w (a, b) • ∑ d, ν v d * (θ w d)ᴴ =
      ∑ w₁, ∑ w₂, g v (w₁, w₂) • ((∑ d, ν w₁ d * (θ a d)ᴴ) * ∑ d, ν w₂ d * (θ b d)ᴴ) := by
  set G : Yd → Yd → Matrix K K ℂ := fun e b =>
    ∑ w₁, ∑ w₂, g v (w₁, w₂) • ∑ d₁, ν w₁ d₁ * (θ e d₁)ᴴ * ν w₂ b with hG
  have key : ∀ d₂, G a d₂ = ∑ a', (∑ d, g d (a', d₂) • ν v d) * (θ a a')ᴴ := by
    intro d₂
    simp_rw [H v _ d₂]
    calc G a d₂ = ∑ e, G e d₂ * (if e = a then 1 else 0) := by
          simp [Finset.sum_ite_eq']
      _ = ∑ e, G e d₂ * ∑ a', θ e a' * (θ a a')ᴴ := by simp_rw [U]
      _ = ∑ a', (∑ e, G e d₂ * θ e a') * (θ a a')ᴴ := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          exact Finset.sum_comm
  calc ∑ w, g w (a, b) • ∑ d, ν v d * (θ w d)ᴴ
      = ∑ d, ν v d * ∑ w, g w (a, b) • (θ w d)ᴴ := by
        simp only [Finset.smul_sum, Finset.mul_sum, Matrix.mul_smul]
        exact Finset.sum_comm
    _ = ∑ d, ν v d * ∑ a', ∑ d₂, g d (a', d₂) • ((θ a a')ᴴ * (θ b d₂)ᴴ) := by simp_rw [nat]
    _ = ∑ d, ∑ a', ∑ d₂, g d (a', d₂) • (ν v d * ((θ a a')ᴴ * (θ b d₂)ᴴ)) := by
        simp only [Finset.mul_sum, Matrix.mul_smul]
    _ = ∑ d₂, ∑ a', ∑ d, g d (a', d₂) • (ν v d * ((θ a a')ᴴ * (θ b d₂)ᴴ)) := sum_reverse₃ _
    _ = ∑ d₂, (∑ a', (∑ d, g d (a', d₂) • ν v d) * (θ a a')ᴴ) * (θ b d₂)ᴴ := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ d₂, G a d₂ * (θ b d₂)ᴴ := by simp_rw [key]
    _ = ∑ d₂, ∑ w₁, ∑ w₂, ∑ d₁, g v (w₁, w₂) • (ν w₁ d₁ * ((θ a d₁)ᴴ * (ν w₂ d₂ * (θ b d₂)ᴴ))) := by
        simp only [hG, Finset.smul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ w₁, ∑ w₂, ∑ d₁, ∑ d₂, g v (w₁, w₂) • (ν w₁ d₁ * ((θ a d₁)ᴴ * (ν w₂ d₂ * (θ b d₂)ᴴ))) :=
        sum_rotate₄ _
    _ = ∑ w₁, ∑ w₂, g v (w₁, w₂) • ((∑ d, ν w₁ d * (θ a d)ᴴ) * ∑ d, ν w₂ d * (θ b d)ᴴ) := by
        simp only [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Blocks

section Front

variable {X Yz Yd : Type} [Fintype X] [DecidableEq X] [Fintype Yz] [DecidableEq Yz] [Fintype Yd] [DecidableEq Yd]

/-- **The front form of a full-frame passage** `N : X ⊗ Yd ⊗ Yz → X ⊗ Yz ⊗ Yd`: `N Πᴴ`, the coordinates `Yd` moved in
front of the frame `X` by the inverse of the frame passage `c`, read as a passage of `Yd` through `X ⊗ Yz`. -/
def frontPass (c : Matrix (Yd × X) (X × Yd) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) :
    Matrix ((X × Yz) × Yd) (Yd × (X × Yz)) ℂ :=
  (N * (passInMat c Yz)ᴴ).submatrix (Equiv.prodAssoc X Yz Yd) id

/-- **The restricted passage is the front form restricted to the range of the isometry.** -/
theorem rangePass_eq_restrict {K : Type} [Fintype K] [DecidableEq K] (c : Matrix (Yd × X) (X × Yd) ℂ)
    (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (ι : Matrix (X × Yz) K ℂ) :
    rangePass c N ι = restrictProbePassage ι (frontPass c N) := by
  rw [restrictProbePassage_eq_compression]
  have e : N * (passInMat c Yz)ᴴ =
      (frontPass c N).submatrix (Equiv.prodAssoc X Yz Yd).symm id := by
    rw [frontPass, submatrix_submatrix]
    simp
  have h : (outIsom ι Yd)ᴴ * (N * (passInMat c Yz)ᴴ) =
      (ι ⊗ₖ (1 : Matrix Yd Yd ℂ))ᴴ * frontPass c N := by
    rw [outIsom, conjTranspose_submatrix, e, submatrix_mul_equiv, submatrix_id_id]
  unfold rangePass
  rw [Matrix.mul_assoc _ N, h]

/-- The block of `N` with the label `v` of `Yd` on the output and `d` on the input, on `X ⊗ Yz`. -/
def insideBlock (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (v d : Yd) : Matrix (X × Yz) (X × Yz) ℂ :=
  Matrix.of fun p q => N (p.1, (p.2, v)) (q.1, (d, q.2))

/-- The block of the frame passage `c` with the label `e` of `Yd` on the output and `a` on the input, on `X ⊗ Yz`. -/
def frameLabel (c : Matrix (Yd × X) (X × Yd) ℂ) (e a : Yd) : Matrix (X × Yz) (X × Yz) ℂ :=
  Matrix.of fun p q => c (e, p.1) (q.1, a) * (1 : Matrix Yz Yz ℂ) p.2 q.2

/-- **The blocks of the front form**: `Σ_d N_(v d) c_(w d)ᴴ`. -/
theorem passageBlock_frontPass (c : Matrix (Yd × X) (X × Yd) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (v w : Yd) :
    passageBlock (frontPass c N) v w = ∑ d, insideBlock N v d * (frameLabel (Yz := Yz) c w d)ᴴ := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  simp only [passageBlock, frontPass, submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.mul_apply,
    conjTranspose_apply, passInMat, insideBlock, frameLabel, of_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- **The blocks of a coisometric frame passage are coisometric** in their labels:
`Σ_a' c_(e a') c_(a a')ᴴ = δ_(e a)`. -/
theorem frameLabel_coisometry (c : Matrix (Yd × X) (X × Yd) ℂ) (hc : c * cᴴ = 1) (e a : Yd) :
    ∑ a', frameLabel (Yz := Yz) c e a' * (frameLabel c a a')ᴴ = if e = a then 1 else 0 := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  have h := congrFun (congrFun hc (e, x)) (a, x')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, frameLabel, of_apply, conjTranspose_apply,
    star_mul']
  have inner : ∀ (a' : Yd) (x₁ : X), ∑ z₂ : Yz, c (e, x) (x₁, a') * (1 : Matrix Yz Yz ℂ) z z₂ *
      (star (c (a, x') (x₁, a')) * star ((1 : Matrix Yz Yz ℂ) z' z₂)) =
      (c (e, x) (x₁, a') * star (c (a, x') (x₁, a'))) * (1 : Matrix Yz Yz ℂ) z z' := by
    intro a' x₁
    rw [Finset.sum_eq_single z]
    · by_cases hz : z = z'
      · subst hz
        simp
      · simp [Matrix.one_apply, hz, Ne.symm hz]
    · intro z₂ _ hz₂
      simp [Matrix.one_apply, Ne.symm hz₂]
    · simp
  change ∑ a', ∑ x₁, ∑ z₂ : Yz, c (e, x) (x₁, a') * (1 : Matrix Yz Yz ℂ) z z₂ *
      (star (c (a, x') (x₁, a')) * star ((1 : Matrix Yz Yz ℂ) z' z₂)) = _
  simp only [inner, ← Finset.sum_mul]
  rw [Finset.sum_comm, h]
  by_cases he : e = a
  · subst he
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and, ite_true, ite_and]
    by_cases hx : x = x' <;> by_cases hz : z = z' <;> simp [hx, hz]
  · simp [Matrix.one_apply, he]

/-- **The frame passage carries the transported naturality of `gᴴ`**: with the frame passage `c₂` through the tensor
carrier the successive passage through the two factors, the naturality `c₂ (1 ⊗ gᴴ) = (gᴴ ⊗ 1) c` of the blocks reads
`Σ_(a', d₂) g_(d (a' d₂)) c_(a a')ᴴ c_(b d₂)ᴴ = Σ_w g_(w (a b)) c_(w d)ᴴ`. -/
theorem frameLabel_natural (c : Matrix (Yd × X) (X × Yd) ℂ) (c₂ : Matrix ((Yd × Yd) × X) (X × (Yd × Yd)) ℂ)
    (hc₂ : ∀ A C, passageBlock c₂ A C = ∑ H, passageBlock c H C ⊗ₖ passageBlock c A H)
    (g : Matrix Yd (Yd × Yd) ℂ) (hg : ∀ A C, passageBlock c₂ A C * gᴴ = gᴴ * passageBlock c A C) (a b d : Yd) :
    ∑ a', ∑ d₂, g d (a', d₂) • ((frameLabel (Yz := Yz) c a a')ᴴ * (frameLabel c b d₂)ᴴ) =
      ∑ w, g w (a, b) • (frameLabel (Yz := Yz) c w d)ᴴ := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  have h0 := hg x' x
  rw [hc₂] at h0
  have h := congrArg star (congrFun (congrFun h0 (a, b)) d)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.sum_apply, kroneckerMap_apply,
    passageBlock, star_sum, star_mul', star_star] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, frameLabel, of_apply,
    conjTranspose_apply, star_mul', smul_eq_mul]
  have inner : ∀ (a' d₂ : Yd) (x₃ : X), ∑ z₄ : Yz, star (c (a, x₃) (x, a')) * star ((1 : Matrix Yz Yz ℂ) z₄ z) *
      (star (c (b, x') (x₃, d₂)) * star ((1 : Matrix Yz Yz ℂ) z' z₄)) =
      star (c (a, x₃) (x, a')) * star (c (b, x') (x₃, d₂)) * star ((1 : Matrix Yz Yz ℂ) z' z) := by
    intro a' d₂ x₃
    rw [Finset.sum_eq_single z]
    · simp only [one_apply_eq, star_one, mul_one]
      ring
    · intro z₄ _ hz₄
      simp [Matrix.one_apply, hz₄]
    · simp
  change ∑ a', ∑ d₂, g d (a', d₂) * ∑ x₃, ∑ z₄ : Yz, star (c (a, x₃) (x, a')) * star ((1 : Matrix Yz Yz ℂ) z₄ z) *
      (star (c (b, x') (x₃, d₂)) * star ((1 : Matrix Yz Yz ℂ) z' z₄)) =
    ∑ w, g w (a, b) * (star (c (w, x') (x, d)) * star ((1 : Matrix Yz Yz ℂ) z' z))
  simp only [inner]
  calc ∑ a', ∑ d₂, g d (a', d₂) * ∑ x₃, star (c (a, x₃) (x, a')) * star (c (b, x') (x₃, d₂)) *
        star ((1 : Matrix Yz Yz ℂ) z' z)
      = (∑ a', ∑ d₂, (∑ x₃, star (c (a, x₃) (x, a')) * star (c (b, x') (x₃, d₂))) * g d (a', d₂)) *
          star ((1 : Matrix Yz Yz ℂ) z' z) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ = ∑ w, g w (a, b) * (star (c (w, x') (x, d)) * star ((1 : Matrix Yz Yz ℂ) z' z)) := by
        rw [h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- Right multiplication by the reassociation `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` beside the frame, in entries. -/
theorem mul_one_kron_assocAdj_apply {A B C m : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix m (X × (A × (B × C))) ℂ) (i : m) (x : X) (a : A) (b : B) (c : C) :
    (M * ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A B C)ᴴ)) i (x, ((a, b), c)) =
      M i (x, (a, (b, c))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, (a, (b, c)))]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨x', ⟨a', ⟨b', c'⟩⟩⟩ _ hne
    simp only [kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, CodeFamily.Carrier.assocMat, of_apply]
    by_cases hx : x' = x
    · subst hx
      by_cases hh : a = a' ∧ b = b' ∧ c = c'
      · obtain ⟨rfl, rfl, rfl⟩ := hh
        exact absurd rfl hne
      · simp [hh]
    · simp [hx]
  · simp

/-- The right tensor rule followed by a matrix, in entries. -/
theorem rtensorMat_mul_apply {Y Y' Z n : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Z] [DecidableEq Z] (N : Matrix (X × Y') (X × Y) ℂ) (M : Matrix (X × (Y × Z)) n ℂ) (x : X) (y' : Y')
    (z : Z) (j : n) :
    (rtensorMat N Z * M) (x, (y', z)) j = ∑ x₂, ∑ y, N (x, y') (x₂, y) * M (x₂, (y, z)) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [rtensorMat]
  · intro z₂ _ hz
    simp [rtensorMat, Matrix.one_apply, Ne.symm hz]
  · simp

/-- A matrix followed by the right tensor rule of `1 ⊗ g`, in entries. -/
theorem mul_rtensorMat_one_kron_apply {Y Y' m : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (N : Matrix m (X × (Y' × Yz)) ℂ) (g : Matrix Y' Y ℂ) (i : m) (x' : X) (u : Y) (z' : Yz) :
    (N * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ g) Yz) i (x', (u, z')) = ∑ d, N i (x', (d, z')) * g d u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single z']
    · simp [rtensorMat]
    · intro z₂ _ hz
      simp [rtensorMat, Matrix.one_apply, hz]
    · simp
  · intro x₂ _ hx
    simp [rtensorMat, Matrix.one_apply, hx]
  · simp

/-- **The left tensor rule of `1 ⊗ g` through a unitary frame passage is `1 ⊗ 1 ⊗ g`**, in entries. -/
theorem ltensorMat_one_kron_mul_apply {Y Y' n : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1) (g : Matrix Y' Y ℂ) (M : Matrix (X × (Yz × Y)) n ℂ)
    (x : X) (z : Yz) (v : Y') (j : n) :
    (ltensorMat cZ ((1 : Matrix X X ℂ) ⊗ₖ g) * M) (x, (z, v)) j = ∑ w, g v w * M (x, (z, w)) j := by
  rw [ltensorMat_one_kron cZ hcZ g, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp
    · intro z₂ _ hz
      simp [Matrix.one_apply, Ne.symm hz]
    · simp
  · intro x₂ _ hx
    simp [Matrix.one_apply, Ne.symm hx]
  · simp

/-- The block of the left tensor rule of `N` through the frame passage with the labels of `Yd` fixed: `d` and `w` on the
output, `a` and `b` on the input. -/
def ltensorBlock (c : Matrix (Yd × X) (X × Yd) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (d a w b : Yd) :
    Matrix (X × Yz) (X × Yz) ℂ :=
  Matrix.of fun p q => ltensorMat c N (p.1, (d, (p.2, w))) (q.1, (a, (b, q.2)))

/-- **The blocks of the left tensor rule**: the first label passes the frame by `c`, `N` acts on the second. -/
theorem ltensorBlock_eq (c : Matrix (Yd × X) (X × Yd) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (d a w b : Yd) :
    ltensorBlock c N d a w b = ∑ e, (frameLabel c e d)ᴴ * insideBlock N w b * frameLabel c e a := by
  ext ⟨x₂, z₂⟩ ⟨x', z'⟩
  rw [ltensorBlock, of_apply]
  change ltensorMat c N (x₂, (d, (z₂, w))) (x', (a, (b, z'))) = _
  rw [ltensorMat_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, frameLabel, insideBlock, of_apply,
    conjTranspose_apply, passageBlock, star_mul']
  change ∑ τ, ∑ τ', N (τ, (z₂, w)) (τ', (b, z')) * ∑ j, star (c (j, τ) (x₂, d)) * c (j, τ') (x', a) =
    ∑ e, ∑ x, ∑ z₁, (∑ x₃, ∑ z₃ : Yz, star (c (e, x₃) (x₂, d)) * star ((1 : Matrix Yz Yz ℂ) z₃ z₂) *
      N (x₃, (z₃, w)) (x, (b, z₁))) * (c (e, x) (x', a) * (1 : Matrix Yz Yz ℂ) z₁ z')
  have h1 : ∀ (e : Yd) (x₃ x : X) (z₁ : Yz), ∑ z₃ : Yz, star (c (e, x₃) (x₂, d)) *
      star ((1 : Matrix Yz Yz ℂ) z₃ z₂) * N (x₃, (z₃, w)) (x, (b, z₁)) =
      star (c (e, x₃) (x₂, d)) * N (x₃, (z₂, w)) (x, (b, z₁)) := by
    intro e x₃ x z₁
    rw [Finset.sum_eq_single z₂]
    · simp
    · intro z₃ _ hz
      simp [Matrix.one_apply, hz]
    · simp
  have h2 : ∀ (e : Yd) (x : X) (f : Yz → ℂ), ∑ z₁ : Yz, f z₁ * (c (e, x) (x', a) * (1 : Matrix Yz Yz ℂ) z₁ z') =
      f z' * c (e, x) (x', a) := by
    intro e x f
    rw [Finset.sum_eq_single z']
    · simp
    · intro z₁ _ hz
      simp [Matrix.one_apply, hz]
    · simp
  simp only [h1, h2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_reverse₃]
  refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- **The full member of the two-strand passage** `α (N₁ ⊗ 1) α⁻¹ (1 ⊗ N₂) α` in frame coordinates, the second strand
first: the frame passage `c` carries the first strand past the frame while `N₂` moves the second. -/
def cablePair (c : Matrix (Yd × X) (X × Yd) ℂ) (N₁ N₂ : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) :
    Matrix (X × (Yz × (Yd × Yd))) (X × ((Yd × Yd) × Yz)) ℂ :=
  ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yz Yd Yd)ᴴ) * (rtensorMat N₁ Yd *
    (((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Yd Yz Yd) * (ltensorMat c N₂ *
      ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yd Yd Yz)ᴴ))))

/-- The blocks of the two-strand member. -/
theorem cablePair_apply (c : Matrix (Yd × X) (X × Yd) ℂ) (N₁ N₂ : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (x : X) (z : Yz) (w₁ w₂ : Yd) (x' : X) (a b : Yd) (z' : Yz) :
    cablePair c N₁ N₂ (x, (z, (w₁, w₂))) (x', ((a, b), z')) =
      (∑ d₁, insideBlock N₁ w₁ d₁ * ltensorBlock c N₂ d₁ a w₂ b) (x, z) (x', z') := by
  rw [cablePair, CodeFamily.Carrier.one_kron_assocAdj_mul_apply, rtensorMat_mul_apply]
  simp only [Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.one_kron_assoc_mul_apply]
  simp only [mul_one_kron_assocAdj_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, insideBlock, ltensorBlock, of_apply]
  rw [Finset.sum_comm]

/-- **The COPY square of the full members** `N (1 ⊗ g ⊗ 1) = (1 ⊗ 1 ⊗ g) α (N ⊗ 1) α⁻¹ (1 ⊗ N) α`, the products
associated as the full members of a composite are. -/
def CopyMember (c : Matrix (Yd × X) (X × Yd) ℂ) (g : Matrix Yd (Yd × Yd) ℂ) (cZ : Matrix (Yz × X) (X × Yz) ℂ)
    (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) : Prop :=
  N * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ g) Yz =
    ltensorMat cZ ((1 : Matrix X X ℂ) ⊗ₖ g) * ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yz Yd Yd)ᴴ) *
      rtensorMat N Yd * ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Yd Yz Yd) * ltensorMat c N *
      ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Yd Yd Yz)ᴴ)

/-- The COPY square of the full members with the two-strand member `cablePair`. -/
theorem CopyMember.eq_cablePair {c : Matrix (Yd × X) (X × Yd) ℂ} {g : Matrix Yd (Yd × Yd) ℂ}
    {cZ : Matrix (Yz × X) (X × Yz) ℂ} {N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ} (H : CopyMember c g cZ N) :
    N * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ g) Yz = ltensorMat cZ ((1 : Matrix X X ℂ) ⊗ₖ g) * cablePair c N N := by
  rw [H]
  simp only [Fine.cablePair, Matrix.mul_assoc]

/-- **The naturality of the full members in blocks**: `N (g ⊗ 1) = (1 ⊗ g) (two-strand member)` reads
`Σ_d g_(d (a b)) N_(v d) = Σ_e (Σ_(w₁ w₂) g_(v (w₁ w₂)) Σ_(d₁) N_(w₁ d₁) c_(e d₁)ᴴ N_(w₂ b)) c_(e a)`. -/
theorem insideBlock_copy_of_member (c : Matrix (Yd × X) (X × Yd) ℂ) (g : Matrix Yd (Yd × Yd) ℂ)
    (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (H : CopyMember c g cZ N) (v a b : Yd) :
    ∑ d, g d (a, b) • insideBlock N v d =
      ∑ e, (∑ w₁, ∑ w₂, g v (w₁, w₂) • ∑ d₁, insideBlock N w₁ d₁ * (frameLabel (Yz := Yz) c e d₁)ᴴ *
        insideBlock N w₂ b) * frameLabel c e a := by
  have step : ∑ d, g d (a, b) • insideBlock N v d =
      ∑ w₁, ∑ w₂, g v (w₁, w₂) • ∑ d₁, insideBlock N w₁ d₁ * ltensorBlock c N d₁ a w₂ b := by
    ext ⟨x, z⟩ ⟨x', z'⟩
    have h := congrFun (congrFun H.eq_cablePair (x, (z, v))) (x', ((a, b), z'))
    rw [ltensorMat_one_kron_mul_apply cZ hcZ, mul_rtensorMat_one_kron_apply, Fintype.sum_prod_type] at h
    simp only [cablePair_apply] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  rw [step]
  simp only [ltensorBlock_eq, Finset.mul_sum, Finset.smul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
  exact (sum_rotate₄ _).symm

/-- **The front form of a passage natural for `g` in the sense of the full members is natural for `g`** (Lemma 15.16:
the passage is natural for the COPY of `D_L`), when the frame passage `c` is coisometric, its passage `c₂`
through the tensor
carrier is the successive one and carries `gᴴ`, and the frame passage `cZ` of the other word is isometric. -/
theorem frontPass_copyNatural (c : Matrix (Yd × X) (X × Yd) ℂ) (hc : c * cᴴ = 1)
    (c₂ : Matrix ((Yd × Yd) × X) (X × (Yd × Yd)) ℂ)
    (hc₂ : ∀ A C, passageBlock c₂ A C = ∑ H, passageBlock c H C ⊗ₖ passageBlock c A H)
    (g : Matrix Yd (Yd × Yd) ℂ) (hg : ∀ A C, passageBlock c₂ A C * gᴴ = gᴴ * passageBlock c A C)
    (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (H : CopyMember c g cZ N) :
    MatrixPassNatural (successiveCablePassage (frontPass c N) (frontPass c N)) (frontPass c N) g := by
  rw [matrixPassNatural_iff_block]
  rintro v ⟨a, b⟩
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_successiveCablePassage, passageBlock_frontPass]
  exact copy_of_blockLaws (insideBlock N) (frameLabel c) g (frameLabel_coisometry c hc)
    (frameLabel_natural c c₂ hc₂ g hg) (insideBlock_copy_of_member c g cZ hcZ N H) v a b

/-- **The unit square of the full members** `N (η ⊗ 1) = (1 ⊗ 1 ⊗ η) (E ⊗ 1) ρ⁻¹ λ` for the uniform unit `η`, the
products associated as the full members of a composite are. -/
def UnitMember (cZ : Matrix (Yz × X) (X × Yz) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (E : Matrix (X × Yz) (X × Yz) ℂ) : Prop :=
  N * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ onesCol Yd) Yz =
    ltensorMat cZ ((1 : Matrix X X ℂ) ⊗ₖ onesCol Yd) * rtensorMat E Unit *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Yz)ᴴ *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Yz)

/-- **The unit square of the full members in blocks**: `UnitMember cZ N E` for the uniform unit `η` reads
`Σ_d N_(v d) = E`. -/
theorem insideBlock_unit_of_member (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1)
    (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (E : Matrix (X × Yz) (X × Yz) ℂ) (H₀ : UnitMember cZ N E)
    (v : Yd) : ∑ d, insideBlock N v d = E := by
  have H : N * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ onesCol Yd) Yz =
      ltensorMat cZ ((1 : Matrix X X ℂ) ⊗ₖ onesCol Yd) * (rtensorMat E Unit *
        (((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Yz)ᴴ *
          ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Yz))) := by
    rw [H₀]
    simp only [Matrix.mul_assoc]
  ext ⟨x, z⟩ ⟨x', z'⟩
  have h := congrFun (congrFun H (x, (z, v))) (x', ((), z'))
  rw [ltensorMat_one_kron_mul_apply cZ hcZ, mul_rtensorMat_one_kron_apply] at h
  have hu : ∀ (x₁ : X) (z₁ : Yz), (((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Yz)ᴴ *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Yz)) (x₁, (z₁, ())) (x', ((), z')) =
      if x₁ = x' ∧ z₁ = z' then 1 else 0 := by
    intro x₁ z₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₁, Finset.sum_eq_single z₁]
    · by_cases hx : x₁ = x' <;> by_cases hz : z₁ = z' <;>
        simp [CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.leftUnitorMat, Matrix.one_apply, hx, hz, eq_comm]
    · intro z₂ _ hz
      simp [CodeFamily.Carrier.rightUnitorMat, Ne.symm hz]
    · simp
    · intro x₂ _ hx
      simp [Matrix.one_apply, hx]
    · simp
  have hE : (rtensorMat E Unit * (((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Yz)ᴴ *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Yz))) (x, (z, ())) (x', ((), z')) =
      E (x, z) (x', z') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x']
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single z']
      · simp [rtensorMat, hu]
      · intro z₂ _ hz
        simp [rtensorMat, hu, hz]
      · simp
    · intro x₂ _ hx
      simp [rtensorMat, hu, hx]
    · simp
  simp only [onesCol, of_apply, mul_one, one_mul, Fintype.sum_unique, PUnit.default_eq_unit] at h
  rw [hE] at h
  simp only [Matrix.sum_apply, insideBlock, of_apply]
  exact h

/-- **The unit law of the front form**: its blocks at each output label sum to `E` when the blocks of `N` do and the
frame passage has carrier row sums. -/
theorem frontPass_unit (c : Matrix (Yd × X) (X × Yd) ℂ) (hcu : CarrierRowUnit c)
    (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (E : Matrix (X × Yz) (X × Yz) ℂ)
    (HU : ∀ v, ∑ d, insideBlock N v d = E) (v : Yd) : ∑ w, passageBlock (frontPass c N) v w = E := by
  have hθ : ∀ d, ∑ w, frameLabel (Yz := Yz) c w d = 1 := by
    intro d
    ext ⟨x, z⟩ ⟨x', z'⟩
    have h := hcu x' x d
    simp only [passageBlock] at h
    simp only [Matrix.sum_apply, frameLabel, of_apply, ← Finset.sum_mul, h]
    by_cases hx : x = x' <;> by_cases hz : z = z' <;> simp [Matrix.one_apply, hx, hz, eq_comm]
  simp only [passageBlock_frontPass]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← conjTranspose_sum, hθ, conjTranspose_one, Matrix.mul_one]
  exact HU v

/-- `N` lies in the range of `E ⊗ 1` on its output. -/
def RangeSupported (E : Matrix (X × Yz) (X × Yz) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) : Prop :=
  rtensorMat E Yd * N = N

/-- The blocks of `N` lie in the range of `E` when `N` does. -/
theorem insideBlock_support (E : Matrix (X × Yz) (X × Yz) ℂ) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (supp : RangeSupported E N) (v d : Yd) : E * insideBlock N v d = insideBlock N v d := by
  ext ⟨x, z⟩ ⟨x', z'⟩
  have h := congrFun (congrFun supp (x, (z, v))) (x', (d, z'))
  rw [rtensorMat_mul_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, insideBlock, of_apply]
  exact h

/-- The blocks of the front form lie in the range of `E` when `N` does. -/
theorem passageBlock_frontPass_support (c : Matrix (Yd × X) (X × Yd) ℂ) (E : Matrix (X × Yz) (X × Yz) ℂ)
    (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ) (supp : RangeSupported E N) (v w : Yd) :
    E * passageBlock (frontPass c N) v w = passageBlock (frontPass c N) v w := by
  rw [passageBlock_frontPass, Finset.mul_sum]
  simp_rw [← Matrix.mul_assoc, insideBlock_support E N supp]

section Restrict

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **The restricted full-frame passage is natural for `g`** (Lemma 15.16): on the range of `E`
through `ι`, when `N`
lies in that range and its front form is natural for `g`. -/
theorem rangePass_copyNatural (c : Matrix (Yd × X) (X × Yd) ℂ) (hc : c * cᴴ = 1)
    (c₂ : Matrix ((Yd × Yd) × X) (X × (Yd × Yd)) ℂ)
    (hc₂ : ∀ A C, passageBlock c₂ A C = ∑ H, passageBlock c H C ⊗ₖ passageBlock c A H)
    (g : Matrix Yd (Yd × Yd) ℂ) (hg : ∀ A C, passageBlock c₂ A C * gᴴ = gᴴ * passageBlock c A C)
    (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (H : CopyMember c g cZ N)
    (E : Matrix (X × Yz) (X × Yz) ℂ) (supp : RangeSupported E N) (ι : Matrix (X × Yz) K ℂ) (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = E) :
    MatrixPassNatural (successiveCablePassage (rangePass c N ι) (rangePass c N ι)) (rangePass c N ι) g := by
  rw [rangePass_eq_restrict]
  refine (frontPass_copyNatural c hc c₂ hc₂ g hg cZ hcZ N H).restrict_probe_product ι iso fun a b v => ?_
  refine ⟨ιᴴ *ᵥ (passageBlock (frontPass c N) a b *ᵥ (ι *ᵥ v)), ?_⟩
  calc passageBlock (frontPass c N) a b *ᵥ (ι *ᵥ v)
      = (E * passageBlock (frontPass c N) a b) *ᵥ (ι *ᵥ v) := by
        rw [passageBlock_frontPass_support c E N supp]
    _ = (ι * ιᴴ) *ᵥ (passageBlock (frontPass c N) a b *ᵥ (ι *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, range]
    _ = ι *ᵥ (ιᴴ *ᵥ (passageBlock (frontPass c N) a b *ᵥ (ι *ᵥ v))) := (Matrix.mulVec_mulVec _ _ _).symm

/-- **The restricted full-frame passage passes the uniform unit** (Lemma 15.16: the passage flips the unit). -/
theorem rangePass_unit (c : Matrix (Yd × X) (X × Yd) ℂ) (hcu : CarrierRowUnit c)
    (cZ : Matrix (Yz × X) (X × Yz) ℂ) (hcZ : cZᴴ * cZ = 1) (N : Matrix (X × (Yz × Yd)) (X × (Yd × Yz)) ℂ)
    (E : Matrix (X × Yz) (X × Yz) ℂ) (H : UnitMember cZ N E) (ι : Matrix (X × Yz) K ℂ) (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = E) (a : Yd) : ∑ x, passageBlock (rangePass c N ι) a x = 1 := by
  rw [rangePass_eq_restrict]
  simp only [restrictProbePassage_block]
  rw [show ∑ x, ιᴴ * passageBlock (frontPass c N) a x * ι = ιᴴ * (∑ x, passageBlock (frontPass c N) a x) * ι by
    rw [Matrix.mul_sum, Matrix.sum_mul]]
  rw [frontPass_unit c hcu N E (insideBlock_unit_of_member cZ hcZ N E H) a, ← range, ← Matrix.mul_assoc, iso,
    Matrix.one_mul, iso]

end Restrict

end Front

/-- **A natural map of carriers intertwines the blocks of the frame passages** (Lemma 13.19: the frame passes a carrier
slot by slot). -/
theorem framePassage_hom_block {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y Z : Type}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z} {M : Matrix Z Y ℂ}
    (h : CodeFamily.Carrier.Hom P Q M) {N : ℕ} (sort : Fin N → σ) (A C : F.Tup sort) :
    passageBlock (F.framePassage Q sort) A C * M = M * passageBlock (F.framePassage P sort) A C := by
  simp only [CodeFamily.framePassage, Opened.passageBlock_cablePass, Opened.cableBlocks]
  exact ofFn_prod_intertwines _ _ M fun i => h (sort i) (A i) (C i)

end SymPlGH.Evaluation.Odd.Fine
