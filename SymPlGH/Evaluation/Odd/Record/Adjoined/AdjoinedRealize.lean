module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage
public import SymPlGH.Evaluation.Odd.Fine.MergedCable

/-!
# The realization along the chain through the presentation over the old slots with the pairs (Section 15)

Lemma 15.17 (for a physical `T` the underlying `K'`-object of `F_A(T)` is
`A ⊗_(K') F_(K')(T)`, by the left-free contraction, the right `K'`-action being the inverse passage of `K'`;
`(A X^c) ⊗_A F_A(T) = X^c ⊗_(K') F_A(T)`), Lemma 13.19 and Section 15 (the right action of the
reference on the opening `K ⊗ Y` is `cᴴ (1 ⊗ R) c` through the passage `c`).

Let `i_R` present the regular frame `A` over the old slots with one pair for each new point, `K′ = T × pairs`, beside
the cell word `T_A` of the new points, and let `K` be the chain of the old reference into `A`.

* `mergedMap m f`: the copies of a map `f` of openings over the old reference carried by the merges `m c`,
  `Σ_c (m_c ⊗ 1) f (m_c ⊗ 1)ᴴ`; `mergedLetter_eq_mergedMap`: the cable form `mergedLetter` is the same map,
  reassociated;
* `conj_kron_assoc`, `kron_mul_indMat`: the induced map along a column map, carried by a presentation that carries
  the right multiplications by the images of the column map to an operator `ρ b`, is the sum of the `ρ` of its values
  at the unit;
* `presented_indMat`: **when `ρ b` is the right action through a passage `Π` of the merged right multiplications,
  `Πᴴ (1 ⊗ Σ_c m_c R_b m_cᴴ) Π`, the induced map of a left-linear `f` is carried to `Πᴴ (1 ⊗ mergedMap m f) Π`**;
* `FrameChain.cellWordPass` (`Π′`): the passage of the old frame with the pairs through the carrier of the cell word
  of the new points; it is the passage `adjoinedPass` of the frame with the pairs (`cellWordPass_eq`), unitary
  (`cellWordPass_iso`, `cellWordPass_coiso`) and natural for the merges (`cellWordPass_merge`);
* `FrameChain.adjoinedRight`: the right action `Π′ᴴ (1 ⊗ Σ_c m_c R_b m_cᴴ) Π′` of an element `b` of the old reference
  on `K′ ⊗ T_A`; `FrameChain.PresentRight`: `i_R` carries the right multiplication of `A` by `K b` to it, for every
  `b`;
* `FrameChain.adjoinedPresentReg_realizeMat`, `FrameChain.adjoinedPresentReg_realizeMat_letter`: **then `i_R`
  carries the realization of `f` along the chain to the merged map passed back through the cell word**:
  `(i_R ⊗ 1) realize f = (Π′ᴴ ⊗ 1)(1 ⊗ mergedMap m f)(Π′ ⊗ 1)(i_R ⊗ 1)`, in general coordinates and in the
  coordinates of `mergedLetter`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

/-! ### Carrying an induced map through a presentation -/

section Generic

variable {X X' K T Y Z ι : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype K]
  [DecidableEq K] [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype ι]

/-- A sum beside a matrix, in the Kronecker product. -/
theorem finsetSum_kron {κ A B C D : Type} (s : Finset κ) (f : κ → Matrix A B ℂ) (g : Matrix C D ℂ) :
    (∑ j ∈ s, f j) ⊗ₖ g = ∑ j ∈ s, f j ⊗ₖ g := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- A matrix beside a sum, in the Kronecker product. -/
theorem kron_finsetSum {κ A B C D : Type} (s : Finset κ) (g : Matrix C D ℂ) (f : κ → Matrix A B ℂ) :
    g ⊗ₖ (∑ j ∈ s, f j) = ∑ j ∈ s, g ⊗ₖ f j := by
  ext a b
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The copies of a map of openings carried by the merges**: `Σ_c (m_c ⊗ 1) f (m_c ⊗ 1)ᴴ`. -/
def mergedMap (m : ι → Matrix K X ℂ) (f : Matrix (X × Z) (X × Y) ℂ) : Matrix (K × Z) (K × Y) ℂ :=
  ∑ c, (m c ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ

/-- The merged copies of a map beside a matrix unit are the merged copies of the map, beside the unit. -/
theorem mergedMap_kron (m : ι → Matrix K X ℂ) (B : Matrix X X ℂ) (E : Matrix Z Y ℂ) :
    mergedMap m (B ⊗ₖ E) = (∑ c, m c * B * (m c)ᴴ) ⊗ₖ E := by
  unfold mergedMap
  rw [finsetSum_kron]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The merged copies of a map are additive in the map. -/
theorem mergedMap_add (m : ι → Matrix K X ℂ) (f g : Matrix (X × Z) (X × Y) ℂ) :
    mergedMap m (f + g) = mergedMap m f + mergedMap m g := by
  unfold mergedMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul]

/-- The merged copies of a finite sum of maps are the sum of the merged copies. -/
theorem mergedMap_sum {κ : Type} (s : Finset κ) (m : ι → Matrix K X ℂ) (f : κ → Matrix (X × Z) (X × Y) ℂ) :
    mergedMap m (∑ j ∈ s, f j) = ∑ j ∈ s, mergedMap m (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [mergedMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mergedMap_add, ih]

/-- **A conjugation by a passage beside an identity, reassociated, of a map beside a matrix unit.** -/
theorem conj_kron_assoc (Pi : Matrix (T × K) (K × T) ℂ) (B : Matrix K K ℂ) (E : Matrix Z Y ℂ) :
    ((Pi ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc T K Z).symm id)ᴴ *
        ((1 : Matrix T T ℂ) ⊗ₖ (B ⊗ₖ E)) * (Pi ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T K Y).symm id =
      (Piᴴ * ((1 : Matrix T T ℂ) ⊗ₖ B) * Pi) ⊗ₖ E := by
  have h1 : (1 : Matrix T T ℂ) ⊗ₖ (B ⊗ₖ E) = (((1 : Matrix T T ℂ) ⊗ₖ B) ⊗ₖ E).submatrix
      (Equiv.prodAssoc T K Z).symm (Equiv.prodAssoc T K Y).symm := by
    ext ⟨t, k, z⟩ ⟨t', k', y⟩
    simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply, mul_assoc]
  rw [h1, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **An induced map carried by a presentation**: if `i` carries the right multiplications by the images `K b` to
`ρ b`, it carries the induced map `indMat K f` to the sum of the `ρ` of the values of `f` at the unit. -/
theorem kron_mul_indMat (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (Kc : Matrix X' X ℂ)
    (i : Matrix K X' ℂ) (ρ : Matrix X Unit ℂ → Matrix K K ℂ) (h : ∀ b, i * frobRight m' (Kc * b) = ρ b * i)
    (f : Matrix (X × Z) (X × Y) ℂ) :
    (i ⊗ₖ (1 : Matrix Z Z ℂ)) * indMat m' η Kc f =
      (∑ y, ∑ z, ρ (fcol η f z y) ⊗ₖ Matrix.single z y (1 : ℂ)) * (i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold indMat
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul, Matrix.mul_one]

/-- **The induced map of a left-linear map through a presentation carrying the right multiplications to merged
right actions through a passage**: `(i ⊗ 1) indMat K f = (Πᴴ ⊗ 1)(1 ⊗ mergedMap m f)(Π ⊗ 1)(i ⊗ 1)`. -/
theorem presented_indMat {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (m' : Matrix X' (X' × X') ℂ) (Kc : Matrix X' X ℂ) (i : Matrix (K × T) X' ℂ) (Pi : Matrix (T × K) (K × T) ℂ)
    (mg : ι → Matrix K X ℂ)
    (h : ∀ b, i * frobRight m' (Kc * b) =
      (Piᴴ * ((1 : Matrix T T ℂ) ⊗ₖ ∑ c, mg c * frobRight m b * (mg c)ᴴ) * Pi) * i)
    {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    (i ⊗ₖ (1 : Matrix Z Z ℂ)) * indMat m' η Kc f =
      ((Pi ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc T K Z).symm id)ᴴ *
        ((1 : Matrix T T ℂ) ⊗ₖ mergedMap mg f) * (Pi ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T K Y).symm id *
        (i ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [kron_mul_indMat m' η Kc i _ h f]
  congr 1
  conv_rhs => rw [eq_sum_frobRight laws hf, mergedMap_sum]
  simp only [mergedMap_sum, mergedMap_kron, kron_finsetSum, Matrix.mul_sum, Matrix.sum_mul, conj_kron_assoc]

end Generic

/-! ### The passage of the cell word and the realization through the presentation -/

namespace FrameChain

section Cell

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The coordinates of the frame with the pairs of the new points as those of the numbered pairs. -/
abbrev newPairsEquiv : Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ≃
    Fin O.k × (Fin (Fintype.card (Σ t, C.X (Sum.inr t))) → F.X false × F.X true) :=
  (Equiv.refl (Fin O.k)).prodCongr (C.newEnum.arrowCongr (Equiv.refl _))

/-- **The passage of the old frame with the pairs through the cell word of the new points** (`Π′`; Lemma 15.17, the
right `K′`-action being the inverse passage of `K′`): the old regular frame passing the carrier of the cell word,
then the pairs, `(Π ⊗ 1)` followed by `slotPairsPass`. -/
def cellWordPass :
    Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × (Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)))
      ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  (successiveCablePassage (F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι)
    (slotPairsPass (Fine.wordCar Pcar (newCellWord F G M C lw)) (Fintype.card (Σ t, C.X (Sum.inr t))))).submatrix
    ((Equiv.refl _).prodCongr (newPairsEquiv F G M C O)) ((newPairsEquiv F G M C O).prodCongr (Equiv.refl _))

/-- **The passage of the cell word is the passage of the frame with the pairs.** -/
theorem cellWordPass_eq : cellWordPass F G M C O Pcar lw =
    (adjoinedPass F O (Fine.wordCar Pcar (newCellWord F G M C lw)) (Fintype.card (Σ t, C.X (Sum.inr t)))).submatrix
      ((Equiv.refl _).prodCongr (newPairsEquiv F G M C O)) ((newPairsEquiv F G M C O).prodCongr (Equiv.refl _)) := by
  rw [adjoinedPass_eq_successive]
  rfl

/-- The passage of the cell word is an isometry. -/
theorem cellWordPass_iso : (cellWordPass F G M C O Pcar lw)ᴴ * cellWordPass F G M C O Pcar lw = 1 := by
  rw [cellWordPass_eq, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    (adjoinedPass_unitary F O _ _).1, Matrix.submatrix_one_equiv]

/-- The passage of the cell word is a coisometry. -/
theorem cellWordPass_coiso : cellWordPass F G M C O Pcar lw * (cellWordPass F G M C O Pcar lw)ᴴ = 1 := by
  rw [cellWordPass_eq, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    (adjoinedPass_unitary F O _ _).2, Matrix.submatrix_one_equiv]

/-- **The passage of the cell word is natural for the merges**: `Π′ (m_c ⊗ 1) = (1 ⊗ m_c) Π`, `Π` the passage of
the old regular frame through the carrier of the cell word. -/
theorem cellWordPass_merge (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    cellWordPass F G M C O Pcar lw * (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c) *
        F.compPass (Fine.wordCar Pcar (newCellWord F G M C lw)) O.sort O.res.ι := by
  have h := adjoinedPass_merge F O (Fine.wordCar Pcar (newCellWord F G M C lw)) (Fintype.card (Σ t, C.X (Sum.inr t)))
    (c ∘ C.newEnum.symm)
  have e1 : mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) =
      (mergeCoordOn F O (Fintype.card (Σ t, C.X (Sum.inr t))) (c ∘ C.newEnum.symm) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        ((newPairsEquiv F G M C O).prodCongr (Equiv.refl _)) id := by
    rw [mergeCoord_eq]
    ext ⟨a, w⟩ ⟨b, w'⟩
    rfl
  have e2 : (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
      mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
        mergeCoordOn F O (Fintype.card (Σ t, C.X (Sum.inr t)))
          (c ∘ C.newEnum.symm)).submatrix
        ((Equiv.refl _).prodCongr (newPairsEquiv F G M C O)) id := by
    rw [mergeCoord_eq]
    ext ⟨w, a⟩ ⟨w', b⟩
    rfl
  rw [cellWordPass_eq, e1, e2, Matrix.submatrix_mul_equiv, h]
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, id]

/-- **The right action of an element of the old reference on `K′ ⊗ T_A`** (Section 15): the merged right
multiplications `Σ_c m_c R_b m_cᴴ` of the copies of the old reference, passed back through the cell word. -/
def adjoinedRight (b : Matrix (Fin O.k) Unit ℂ) :
    Matrix ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw))
      ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  (cellWordPass F G M C O Pcar lw)ᴴ *
    ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
      ∑ c, mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c * frobRight (F.compMulOf O.sort O.res.ι) b *
        (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c)ᴴ) *
    cellWordPass F G M C O Pcar lw

/-- **The presentation carries the right multiplications by the old reference** (Section 15): `i_R` carries the
right multiplication of the regular frame by the image `K b` of every element of the old reference to its right
action on `K′ ⊗ T_A`. -/
def PresentRight {k' : ℕ} (R'' : C.FrameResolution k') : Prop :=
  ∀ b : Matrix (Fin O.k) Unit ℂ, adjoinedPresentReg F G M C O Pcar emb lw eI R'' *
      frobRight (C.compMul R''.ι) ((frameChainOf F G M C O R'').K * b) =
    adjoinedRight F G M C O Pcar lw b * adjoinedPresentReg F G M C O Pcar emb lw eI R''

variable {F G M C O Pcar emb lw eI} {k' : ℕ} {R'' : C.FrameResolution k'}

/-- **The realization along the chain, through the presentation** (Lemma 15.17: `(A X^c) ⊗_A F_A(T) =
X^c ⊗_(K') F_A(T)`): `(i_R ⊗ 1) realize f = (Π′ᴴ ⊗ 1)(1 ⊗ mergedMap m f)(Π′ ⊗ 1)(i_R ⊗ 1)` for every map `f` of
the openings over the old reference commuting with its left multiplications. -/
theorem adjoinedPresentReg_realizeMat (h : PresentRight F G M C O Pcar emb lw eI R'') {Y Z : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] {f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ}
    (hf : LeftLin (F.compMulOf O.sort O.res.ι) f) :
    (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (frameChainOf F G M C O R'').realizeMat f =
      ((cellWordPass F G M C O Pcar lw ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc _ _ Z).symm id)ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ) ⊗ₖ
          mergedMap (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum) f) *
        (cellWordPass F G M C O Pcar lw ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc _ _ Y).symm id *
        (adjoinedPresentReg F G M C O Pcar emb lw eI R'' ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  presented_indMat O.res.specialDaggerFrobenius _ _ _ _ _ h hf

end Cell

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
