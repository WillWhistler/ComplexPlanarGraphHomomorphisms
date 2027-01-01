module

public import SymPlGH.Decision.Compile.Bal.BalProj

/-!
# The flat reading of the balanced word category

See Section 43. The balanced word category on the letters of a `BalData` is a flat
reading (`BalData.flatCat`): its maps are read in the row-major numbered Kronecker coordinates of
the letters (`BalData.bread`), identities are the flat balancing projections of the letter
lists, tensor products are Kronecker products cut down by them, the associator is the projection
and the unitors are the actions of the reference on the first and the last letter.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile
open scoped Kronecker

section Tree

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The left action of a bimodule tree is additive. -/
theorem treeL_add : ∀ (w : BimTree F) (a a' : K), BimTree.L w (a + a') = BimTree.L w a + BimTree.L w a'
  | .leaf M, a, a' => map_add M.bim.left a a'
  | .node u _, a, a' => by simp only [BimTree.L, treeL_add u, Matrix.add_kronecker]

/-- The left action of a bimodule tree commutes with scalars. -/
theorem treeL_smul : ∀ (w : BimTree F) (c : ℂ) (a : K), BimTree.L w (c • a) = c • BimTree.L w a
  | .leaf M, c, a => map_smul M.bim.left c a
  | .node u _, c, a => by simp only [BimTree.L, treeL_smul u, Matrix.smul_kronecker]

/-- The right action of a bimodule tree is additive. -/
theorem treeR_add : ∀ (w : BimTree F) (b b' : Kᵐᵒᵖ), BimTree.R w (b + b') = BimTree.R w b + BimTree.R w b'
  | .leaf M, b, b' => map_add M.bim.right b b'
  | .node _ v, b, b' => by simp only [BimTree.R, treeR_add v, Matrix.kronecker_add]

/-- The right action of a bimodule tree commutes with scalars. -/
theorem treeR_smul : ∀ (w : BimTree F) (c : ℂ) (b : Kᵐᵒᵖ), BimTree.R w (c • b) = c • BimTree.R w b
  | .leaf M, c, b => map_smul M.bim.right c b
  | .node _ v, c, b => by simp only [BimTree.R, treeR_smul v, Matrix.kronecker_smul]

/-- The left action of a bimodule tree is linear on finite linear combinations. -/
theorem treeL_sum (w : BimTree F) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → K) :
    BimTree.L w (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • BimTree.L w (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using treeL_smul w 0 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, treeL_add, treeL_smul, ih]

/-- The right action of a bimodule tree is linear on finite linear combinations. -/
theorem treeR_sum (w : BimTree F) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → K) :
    BimTree.R w (op (∑ i ∈ s, c i • x i)) = ∑ i ∈ s, c i • BimTree.R w (op (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using treeR_smul w 0 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.op_add, treeR_add, MulOpposite.op_smul,
      treeR_smul, ih]

/-- The left action of a bimodule tree at `a` expands over the basis with coefficients `τ(b_i a)`. -/
theorem treeL_expand (w : BimTree F) (a : K) :
    BimTree.L w a = ∑ i, F.τ (F.b i * a) • BimTree.L w (F.b i) := by
  conv_lhs => rw [← F.expand a]
  exact treeL_sum _ _ _ _

/-- The right action of a bimodule tree at `a` expands over the basis with coefficients `τ(b_i a)`. -/
theorem treeR_expand (w : BimTree F) (a : K) :
    BimTree.R w (op a) = ∑ i, F.τ (F.b i * a) • BimTree.R w (op (F.b i)) := by
  conv_lhs => rw [← F.expand a]
  exact treeR_sum _ _ _ _

end Tree

/-- Reindexing the boxed flat matrix `M` through the numberings and back gives `M`. -/
theorem matE_of_boxed {β α : Type*} [Fintype β] [Fintype α] [DecidableEq β] [DecidableEq α] {r c : ℕ} (eY : β ≃ Fin r)
    (eX : α ≃ Fin c) {M : FM} (h : Boxed r c M) :
    matE eY eX (Matrix.of fun y x => M (eY y) (eX x)) = M := by
  refine Boxed.ext (boxed_matE _ _ _) h fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj]
  simp

namespace BalData

variable (D : BalData)

/-- The inverse numbering of a tensor word splits an index into the quotient and remainder by the
    size of the second factor. -/
theorem bnum_tensor_symm (U V : Word ℕ) (j : ℕ) (hj : j < szL D.dimU (wflatU (.tensor U V))) :
    (D.bnum (.tensor U V)).symm ⟨j, hj⟩ =
      ((D.bnum U).symm ⟨j / szL D.dimU (wflatU V), by
        rw [wflatU_tensor, szL_append] at hj; exact div_lt_of_lt_mul' hj⟩,
       (D.bnum V).symm ⟨j % szL D.dimU (wflatU V), by
        rw [wflatU_tensor, szL_append] at hj; exact Nat.mod_lt _ (pos_of_lt_mul_right hj)⟩) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  erw [bnum_tensor]
  simp only [Equiv.apply_symm_apply]
  exact (Nat.mod_add_div j _).symm

/-- The flat left action times the flat projection of a word is the numbered left action times the
    balancing projection. -/
theorem flatL_mul_eq (W : Word ℕ) (i : Fin D.F.k) :
    fmul (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W))
      (D.fL (wflatU W) i) (D.fP (wflatU W)) =
      matE (D.bnum W) (D.bnum W) (BalObj.bL D.A W (D.F.b i) * BalObj.bP D.A W) := by
  rw [← flatL_eq, ← flatP_eq, matE_mul _ (D.bnum W), flatL, dite_eq_left i.isLt, flatP]

/-- The flat right action times the flat projection of a word is the numbered right action times
    the balancing projection. -/
theorem flatR_mul_eq (W : Word ℕ) (i : Fin D.F.k) :
    fmul (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W))
      (D.fR (wflatU W) i) (D.fP (wflatU W)) =
      matE (D.bnum W) (D.bnum W) (BalObj.bR D.A W (op (D.F.b i)) * BalObj.bP D.A W) := by
  rw [← flatR_eq, ← flatP_eq, matE_mul _ (D.bnum W), flatR, dite_eq_left i.isLt, flatP]

/-- The flat left action times the flat projection of a word at a natural index below `k` is the
    numbered left action times the balancing projection. -/
theorem flatL_mul_eq' (W : Word ℕ) (i : ℕ) (h : i < D.F.k) :
    fmul (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W))
      (D.fL (wflatU W) i) (D.fP (wflatU W)) =
      matE (D.bnum W) (D.bnum W) (BalObj.bL D.A W (D.F.b ⟨i, h⟩) * BalObj.bP D.A W) :=
  D.flatL_mul_eq W ⟨i, h⟩

/-- The flat right action times the flat projection of a word at a natural index below `k` is the
    numbered right action times the balancing projection. -/
theorem flatR_mul_eq' (W : Word ℕ) (i : ℕ) (h : i < D.F.k) :
    fmul (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W)) (szL D.dimU (wflatU W))
      (D.fR (wflatU W) i) (D.fP (wflatU W)) =
      matE (D.bnum W) (D.bnum W) (BalObj.bR D.A W (op (D.F.b ⟨i, h⟩)) * BalObj.bP D.A W) :=
  D.flatR_mul_eq W ⟨i, h⟩

/-- The numbered matrix of the left action map of a balanced object is the flat left action map. -/
theorem matE_bActL (X : BalObj D.A) :
    matE (D.bnum X.word) (D.bnum (.tensor .empty X.word)) (BalObj.bActL X) =
      fActL D.F.k (szL D.dimU (wflatU X.word)) fun i =>
        fmul (szL D.dimU (wflatU X.word)) (szL D.dimU (wflatU X.word)) (szL D.dimU (wflatU X.word))
          (D.fL (wflatU X.word) i) (D.fP (wflatU X.word)) := by
  have hs : szL D.dimU (wflatU (.tensor .empty X.word)) = D.F.k * szL D.dimU (wflatU X.word) := by
    simp [szL]
  refine Boxed.ext (boxed_matE _ _ _) ((boxed_fActL _ _ _).of_eq rfl hs.symm) fun m hm j hj => ?_
  have hj' : j < D.F.k * szL D.dimU (wflatU X.word) := hs ▸ hj
  have hi : j / szL D.dimU (wflatU X.word) < D.F.k := div_lt_of_lt_mul' hj'
  rw [matE_apply _ _ _ _ _ hm hj, bnum_tensor_symm, fActL, ite_eq_left ⟨hm, hj'⟩,
    D.flatL_mul_eq' X.word _ hi, matE_apply _ _ _ _ _ hm (Nat.mod_lt _ (pos_of_lt_mul_right hj'))]
  exact BalObj.bActL_apply X _ _ _

/-- The numbered matrix of the right action map of a balanced object is the flat right action map. -/
theorem matE_bActR (X : BalObj D.A) :
    matE (D.bnum X.word) (D.bnum (.tensor X.word .empty)) (BalObj.bActR X) =
      fActR D.F.k (szL D.dimU (wflatU X.word)) fun i =>
        fmul (szL D.dimU (wflatU X.word)) (szL D.dimU (wflatU X.word)) (szL D.dimU (wflatU X.word))
          (D.fR (wflatU X.word) i) (D.fP (wflatU X.word)) := by
  have hs : szL D.dimU (wflatU (.tensor X.word .empty)) = szL D.dimU (wflatU X.word) * D.F.k := by
    simp [szL]
  refine Boxed.ext (boxed_matE _ _ _) ((boxed_fActR _ _ _).of_eq rfl hs.symm) fun m hm j hj => ?_
  have hj' : j < szL D.dimU (wflatU X.word) * D.F.k := hs ▸ hj
  have hk : 0 < D.F.k := pos_of_lt_mul_right hj'
  have hi : j % D.F.k < D.F.k := Nat.mod_lt _ hk
  have hsz : szL D.dimU (wflatU .empty) = D.F.k := by simp [szL]
  rw [matE_apply _ _ _ _ _ hm hj, bnum_tensor_symm, fActR, ite_eq_left ⟨hm, hj'⟩]
  rw [D.flatR_mul_eq' X.word _ hi, matE_apply _ _ _ _ _ hm (div_lt_of_lt_mul' hj')]
  refine (BalObj.bActR_apply X _ _ _).trans ?_
  have e1 : ∀ (a : ℕ) (h : a < szL D.dimU (wflatU .empty)) (h' : a < D.F.k),
      (D.bnum .empty).symm ⟨a, h⟩ = (⟨a, h'⟩ : Fin D.F.k) := fun _ _ _ => rfl
  simp only [hsz] at *
  rw [e1 _ hi hi]

/-- The balancing projection of a word, numbered by the coordinates of the word, is the flat
    projection of its letter list. -/
theorem matE_bP (W : Word ℕ) : matE (D.bnum W) (D.bnum W) (BalObj.bP D.A W) = D.fP (wflatU W) :=
  D.flatP_eq W

/-- The reading of the balanced word category as a linear map. -/
def breadL {X Y : BalObj D.A} : (X ⟶ Y) →ₗ[ℂ] FM where
  toFun := D.bread
  map_add' f g := by simp only [bread, bflat_add, matE_add]
  map_smul' c f := by simp only [bread, bflat_smul, matE_smul]; rfl

/-- A matrix whose numbered form intertwines the flat left actions intertwines the left actions of
    the balanced objects. -/
theorem intertwine_of_flat {X Y : Word ℕ} (M' : Matrix (D.ix Y) (D.ix X) ℂ) (i : Fin D.F.k)
    (h : mL D.dimU (wflatU X) (wflatU X) (wflatU Y) (matE (D.bnum Y) (D.bnum X) M') (D.fL (wflatU X) i) =
      mL D.dimU (wflatU X) (wflatU Y) (wflatU Y) (D.fL (wflatU Y) i) (matE (D.bnum Y) (D.bnum X) M')) :
    M' * BalObj.bL D.A X (D.F.b i) = BalObj.bL D.A Y (D.F.b i) * M' := by
  apply matE_injective (D.bnum Y) (D.bnum X)
  rw [matE_mul _ (D.bnum X), matE_mul _ (D.bnum Y)]
  simp only [mL, ← flatL_eq, flatL, dite_eq_left i.isLt, Fin.eta] at h
  exact h

/-- A matrix whose numbered form intertwines the flat right actions intertwines the right actions
    of the balanced objects. -/
theorem intertwineR_of_flat {X Y : Word ℕ} (M' : Matrix (D.ix Y) (D.ix X) ℂ) (i : Fin D.F.k)
    (h : mL D.dimU (wflatU X) (wflatU X) (wflatU Y) (matE (D.bnum Y) (D.bnum X) M') (D.fR (wflatU X) i) =
      mL D.dimU (wflatU X) (wflatU Y) (wflatU Y) (D.fR (wflatU Y) i) (matE (D.bnum Y) (D.bnum X) M')) :
    M' * BalObj.bR D.A X (op (D.F.b i)) = BalObj.bR D.A Y (op (D.F.b i)) * M' := by
  apply matE_injective (D.bnum Y) (D.bnum X)
  rw [matE_mul _ (D.bnum X), matE_mul _ (D.bnum Y)]
  simp only [mL, ← flatR_eq, flatR, dite_eq_left i.isLt, Fin.eta] at h
  exact h

/-- **The flat reading of the balanced word category** (Section 43). -/
def flatCat : FlatCat (BalObj.monoidalDagger D.A) where
  dim := D.dimU
  u := 0
  ol X := wflatU X.word
  ol_tensor _ _ := rfl
  ol_unit := rfl
  fP := D.fP
  lact := D.fL
  ract := D.fR
  read := D.breadL
  read_injective h := BalObj.bflat_injective (matE_injective _ _ h)
  boxed _ := boxed_matE _ _ _
  read_id X := by
    change matE _ _ (BalObj.bflat (𝟙 X)) = _
    rw [BalObj.bflat_id]; exact D.matE_bP X.word
  read_comp {X Y Z} f g := by
    change matE _ _ (BalObj.bflat (f ≫ g)) = _
    rw [BalObj.bflat_comp, matE_mul _ (D.bnum Y.word)]; rfl
  read_tensor {X Y X' Y'} f g := by
    change matE (D.bnum (.tensor Y.word Y'.word)) (D.bnum (.tensor X.word X'.word))
      (BalObj.bflat (f ⊗ₘ g)) = _
    rw [BalObj.bflat_tensor, matE_mul _ (D.bnum (.tensor Y.word Y'.word)), D.matE_bnum_kron,
      D.matE_bP]
    rfl
  read_tensor' {X Y X' Y'} f g := by
    change matE (D.bnum (.tensor Y.word Y'.word)) (D.bnum (.tensor X.word X'.word))
      (BalObj.bflat (f ⊗ₘ g)) = _
    rw [BalObj.bflat_tensor', matE_mul _ (D.bnum (.tensor X.word X'.word)), D.matE_bnum_kron,
      D.matE_bP]
    rfl
  read_adjoint {X Y} f := by
    change matE (D.bnum X.word) (D.bnum Y.word) (BalObj.bflat ((BalObj.monoidalDagger D.A).adjoint f)) = _
    rw [BalObj.bflat_adjoint, matE_conjTranspose]; rfl
  read_assoc X Y Z := by
    change matE (D.bnum (.tensor X.word (.tensor Y.word Z.word)))
      (D.bnum (.tensor (.tensor X.word Y.word) Z.word)) (BalObj.bflat (α_ X Y Z).hom) = _
    rw [BalObj.bflat_associator]
    refine (matE_ofEquiv_mul (Equiv.prodAssoc (D.ix X.word) (D.ix Y.word) (D.ix Z.word))
      (D.bnum (.tensor (.tensor X.word Y.word) Z.word)) (D.bnum (.tensor X.word (.tensor Y.word Z.word)))
      (D.bnum (.tensor (.tensor X.word Y.word) Z.word)) _ ?_).trans ?_
    · rintro ⟨⟨a, b⟩, c⟩
      simp only [Equiv.prodAssoc_apply]
      erw [bnum_tensor, bnum_tensor, bnum_tensor, bnum_tensor]
      simp only [wflatU_tensor, szL_append]; ring
    · rw [D.matE_bP]
      simp only [wflatU_tensor, List.append_assoc]
  read_leftUnitor X := by
    change matE (D.bnum X.word) (D.bnum (.tensor .empty X.word)) (BalObj.bflat (λ_ X).hom) = _
    rw [BalObj.bflat_leftUnitor, matE_mul _ (D.bnum (.tensor .empty X.word)), matE_bActL, D.matE_bP]
    rfl
  read_rightUnitor X := by
    change matE (D.bnum X.word) (D.bnum (.tensor X.word .empty)) (BalObj.bflat (ρ_ X).hom) = _
    rw [BalObj.bflat_rightUnitor, matE_mul _ (D.bnum (.tensor X.word .empty)), matE_bActR, D.matE_bP]
    rfl
  read_lact {X Y} f i hi := by
    change i < D.F.k at hi
    have h := ((BalObj.exists_bflat_iff (BalObj.bflat f)).1 ⟨f, rfl⟩).2.1 (D.F.b ⟨i, hi⟩)
    change fmul _ _ _ (matE _ _ (BalObj.bflat f)) (D.fL _ i) = fmul _ _ _ (D.fL _ i) (matE _ _ (BalObj.bflat f))
    rw [← flatL_eq, ← flatL_eq, flatL, flatL, dite_eq_left hi, dite_eq_left hi, ← matE_mul,
      ← matE_mul, h]
  read_ract {X Y} f i hi := by
    change i < D.F.k at hi
    have h := ((BalObj.exists_bflat_iff (BalObj.bflat f)).1 ⟨f, rfl⟩).2.2 (MulOpposite.op (D.F.b ⟨i, hi⟩))
    change fmul _ _ _ (matE _ _ (BalObj.bflat f)) (D.fR _ i) = fmul _ _ _ (D.fR _ i) (matE _ _ (BalObj.bflat f))
    rw [← flatR_eq, ← flatR_eq, flatR, flatR, dite_eq_left hi, dite_eq_left hi, ← matE_mul,
      ← matE_mul, h]
  exists_read {X Y} M hb hP1 hP2 hl hr := by
    let M' : Matrix (D.ix Y.word) (D.ix X.word) ℂ := Matrix.of fun y x => M (D.bnum Y.word y) (D.bnum X.word x)
    have hM : matE (D.bnum Y.word) (D.bnum X.word) M' = M := matE_of_boxed _ _ hb
    have hbl : ∀ i : Fin D.F.k, M' * BalObj.bL D.A X.word (D.F.b i) = BalObj.bL D.A Y.word (D.F.b i) * M' :=
      fun i => D.intertwine_of_flat M' i (by rw [hM]; exact hl i i.isLt)
    have hbr : ∀ i : Fin D.F.k, M' * BalObj.bR D.A X.word (op (D.F.b i)) =
        BalObj.bR D.A Y.word (op (D.F.b i)) * M' :=
      fun i => D.intertwineR_of_flat M' i (by rw [hM]; exact hr i i.isLt)
    have h1 : BalObj.bP D.A Y.word * M' * BalObj.bP D.A X.word = M' := by
      apply matE_injective (D.bnum Y.word) (D.bnum X.word)
      rw [matE_mul _ (D.bnum X.word), matE_mul _ (D.bnum Y.word), D.matE_bP, D.matE_bP, hM]
      simp only [mL] at hP1 hP2
      rw [hP1, hP2]
    have h2 : ∀ a : D.K, M' * BalObj.bL D.A X.word a = BalObj.bL D.A Y.word a * M' := by
      intro a
      show M' * BimTree.L _ a = BimTree.L _ a * M'
      rw [treeL_expand, treeL_expand, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg _ (hbl i)
    have h3 : ∀ b : D.Kᵐᵒᵖ, M' * BalObj.bR D.A X.word b = BalObj.bR D.A Y.word b * M' := by
      intro b
      show M' * BimTree.R _ b = BimTree.R _ b * M'
      rw [← op_unop b, treeR_expand, treeR_expand, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg _ (hbr i)
    obtain ⟨f, hf⟩ := (BalObj.exists_bflat_iff M').2 ⟨h1, h2, h3⟩
    exact ⟨f, by change matE _ _ (BalObj.bflat f) = M; rw [hf, hM]⟩

end BalData

end SymPlGH.Decision.Compile.Bal
