module

public import SymPlGH.Evaluation.Odd.Record.ChainOps

/-!
# The loop lemma on chain maps

Theorem 15.20 (a coupon attached at one letter of a tree state is one
bounded vertex; the reference wire it uses is one slot line), Lemma 13.25 (the tensor rule).

A coupon `X : F(u) → F(V)`, twisted by `h` and right-linear, applied at one letter of a word by the
tensor rule, `((c_l^{-1}(I_l ⊗ X)c_l) ⊗ I_r)`, acts on chain maps locally: on distributed vectors
it applies `X` at the letter position, writes the output on `canon V`, and twists every position
to its left by `α_h` (`chainCol_grow`).

* `extendRight`: `X ⊗ I_W` on `F(Y) ⊗ W`; `extendRight_catMat`.
* `rightLin_loopMap`.
* `chainUnit_append`, `catMat_trivial_apply`.
* `assemble`: the chain of `s_1 · m · c · s_2` in terms of the chains of the four parts.
* `growOp`, `growOp_assemble`, `growKer`, `chainCol_grow`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Extend

variable {Y V W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W]
  [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- `X ⊗ I_W` for `X : F(Y) → F(V)`. -/
def extendRight (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) (W : Type) [DecidableEq W] :
    Matrix (R.Reg × (V × W)) (R.Reg × (Y × W)) L.K :=
  Matrix.of fun p q => X (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- **`(X ⊗ I)(θ ⋆ ψ) = (X θ) ⋆ ψ`** for right-linear `X`. -/
theorem extendRight_catMat (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg V L.K)
    {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hX : RightLin (R.regAlgebra laws) P P' X)
    (θ : R.Reg × Y → L.K) :
    R.extendRight X W * R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P' (X *ᵥ θ) W := by
  ext ⟨r, v, w⟩ ⟨σ, w₂⟩
  have h := congrArg (fun M => (M *ᵥ θ) (r, v)) (hX (Pi.single σ 1))
  simp only [← Matrix.mulVec_mulVec] at h
  simp only [extendRight, catMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The loop of a right-linear map is right-linear.** -/
theorem rightLin_loopMap (P : RefPassage R.Reg Y L.K) (PW : RefPassage R.Reg W L.K)
    (PW' : RefPassage R.Reg W' L.K) {Z : Matrix (R.Reg × W') (R.Reg × W) L.K}
    (hZ : RightLin (R.regAlgebra laws) PW PW' Z) :
    RightLin (R.regAlgebra laws) (P.cable PW) (P.cable PW') (R.loopMap P Z) := by
  intro z
  have hL : R.loopMap P Z * passRightAct (R.regAlgebra laws) (P.cable PW) z =
      passFirstInv P W' * onSecond Y (Z * passRightAct (R.regAlgebra laws) PW z) * passFirst P W := by
    rw [loopMap, rightAct_cable_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (passFirst P W) (passFirstInv P W), passFirst_mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (onSecond Y Z), onSecond_mul]
  have hR : passRightAct (R.regAlgebra laws) (P.cable PW') z * R.loopMap P Z =
      passFirstInv P W' * onSecond Y (passRightAct (R.regAlgebra laws) PW' z * Z) * passFirst P W := by
    rw [loopMap, rightAct_cable_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (passFirst P W') (passFirstInv P W'), passFirst_mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (onSecond Y (passRightAct (R.regAlgebra laws) PW' z)), onSecond_mul]
  rw [hL, hR, hZ z]

end Extend

/-- **The chain at the unit of a concatenation**. -/
theorem chainUnit_append {l w : List (Fin R.letters)} (s : SlotWord l) (t : SlotWord w)
    (d : R.SIdx (s.append t)) (r : R.Reg) (x : WordIdx R.letterDim (l ++ w)) :
    R.chainUnit laws (s.append t) d (r, x) =
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l)
          (R.chainUnit laws s (R.sAppend s t d).1) (WordIdx R.letterDim w) *ᵥ
        R.chainUnit laws t (R.sAppend s t d).2) (r, appendEquiv R.letterDim l w x) := by
  simp only [chainUnit, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R.chainCol_append laws,
    R.catMat_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⋆` over the empty word is left multiplication. -/
theorem catMat_trivial_apply {W : Type} [Fintype W] [DecidableEq W] (μ : R.Reg × Unit → L.K)
    (φ : R.Reg × W → L.K) (r : R.Reg) (w : W) :
    (R.catMat (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) μ W *ᵥ φ) (r, ((), w)) =
      ((leftMulR (R.regAlgebra laws) (fun i => μ (i, ())) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ φ) (r, w) := by
  rw [R.catMat_mulVec_apply, kron_one_mulVec_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [R.passRightAct_trivial laws]
  simp only [rightMulR, leftMulR, regAlgebra, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The chain of `s_1 · (m · c) · s_2`** from the chains of the parts: `θ_1 ⋆ ((μ ⋆ φ) ⋆ ψ)`. -/
def assemble {l V r : List (Fin R.letters)} (θ₁ : R.Reg × WordIdx R.letterDim l → L.K)
    (μ : R.Reg × Unit → L.K) (φ : R.Reg × WordIdx R.letterDim V → L.K)
    (ψ : R.Reg × WordIdx R.letterDim r → L.K) : R.Reg × WordIdx R.letterDim ((l ++ V) ++ r) → L.K :=
  fun p => (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) (l ++ V))
      (fun q => (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ₁
          (WordIdx R.letterDim V) *ᵥ
        (fun q' => (R.catMat (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) μ
          (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l V q.2))
      (WordIdx R.letterDim r) *ᵥ ψ) (p.1, appendEquiv R.letterDim (l ++ V) r p.2)

/-- Assembling a chain column from three slot words. -/
theorem chainCol_assemble {l V r : List (Fin R.letters)} (s₁ : SlotWord l) (m : SlotWord [])
    (c : SlotWord V) (s₂ : SlotWord r) (d : R.SIdx ((s₁.append (m.append c)).append s₂)) (τ : R.Reg) :
    R.chainCol laws ((s₁.append (m.append c)).append s₂) d τ =
      R.assemble laws
        (R.chainUnit laws s₁ (R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).1)
        (R.chainUnit laws m (R.sAppend m c
          (R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).2).1)
        (R.chainUnit laws c (R.sAppend m c
          (R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).2).2)
        (R.chainCol laws s₂ (R.sAppend (s₁.append (m.append c)) s₂ d).2 τ) := by
  funext ⟨r₀, x⟩
  rw [R.chainCol_append laws]
  unfold assemble
  congr 2
  funext ⟨r₁, x₁⟩
  rw [R.chainUnit_append laws]
  congr 2
  funext ⟨r₂, x₂⟩
  rw [R.chainUnit_append laws]
  rfl

/-- **The coupon `X` applied at the gap between `l` and `r` by the tensor rule**:
`(c_l^{-1}(I_l ⊗ X)c_l) ⊗ I_r`, reindexed by the concatenations. -/
def growOp (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ((l ++ V) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) L.K :=
  (R.extendRight ((R.loopMap (wordPassage (R.refPassage laws) l) X).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l V))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l u))) (WordIdx R.letterDim r)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (l ++ V) r))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim (l ++ u) r))

/-- **The loop lemma on assembled chains**: the coupon twists the parts to its left and acts on its
own part. -/
theorem growOp_assemble {l r u V : List (Fin R.letters)} {h : R.Perms}
    {X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K}
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (θ₁ : R.Reg × WordIdx R.letterDim l → L.K) (μ : R.Reg × Unit → L.K)
    (φ : R.Reg × WordIdx R.letterDim u → L.K) (ψ : R.Reg × WordIdx R.letterDim r → L.K) :
    R.growOp laws l r X *ᵥ R.assemble laws θ₁ μ φ ψ =
      R.assemble laws
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim l) (WordIdx R.letterDim l) L.K)) *ᵥ θ₁)
        ((R.slotAction h ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ μ) (X *ᵥ φ) ψ := by
  set A := R.regAlgebra laws
  set Y := (R.loopMap (wordPassage (R.refPassage laws) l) X).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l V))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim l u)) with hYdef
  have hY : RightLin A (wordPassage (R.refPassage laws) (l ++ u))
      (wordPassage (R.refPassage laws) (l ++ V)) Y :=
    RightLin.reindex _ _ (R.passRightAct_append laws l u) (R.passRightAct_append laws l V)
      (R.rightLin_loopMap laws _ _ _ hXr)
  -- the middle part
  have hm : ∀ (μ' : R.Reg × Unit → L.K) (φ' : R.Reg × WordIdx R.letterDim u → L.K),
      (fun q' : R.Reg × WordIdx R.letterDim u =>
        (R.catMat A (RefPassage.trivial R.Reg L.K) μ' (WordIdx R.letterDim u) *ᵥ φ') (q'.1, ((), q'.2))) =
      (leftMulR A (fun i => μ' (i, ())) ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ φ' := by
    intro μ' φ'
    funext ⟨r', x'⟩
    exact R.catMat_trivial_apply laws μ' φ' r' x'
  have hm' : ∀ (μ' : R.Reg × Unit → L.K) (φ' : R.Reg × WordIdx R.letterDim V → L.K),
      (fun q' : R.Reg × WordIdx R.letterDim V =>
        (R.catMat A (RefPassage.trivial R.Reg L.K) μ' (WordIdx R.letterDim V) *ᵥ φ') (q'.1, ((), q'.2))) =
      (leftMulR A (fun i => μ' (i, ())) ⊗ₖ (1 : Matrix (WordIdx R.letterDim V) (WordIdx R.letterDim V) L.K)) *ᵥ φ' := by
    intro μ' φ'
    funext ⟨r', x'⟩
    exact R.catMat_trivial_apply laws μ' φ' r' x'
  have hαμ : (fun i => ((R.slotAction h ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ μ) (i, ())) =
      R.slotAction h *ᵥ fun i => μ (i, ()) := by
    funext i
    rw [kron_one_mulVec_apply]
    rfl
  have hXm : X *ᵥ ((leftMulR A (fun i => μ (i, ())) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ φ) =
      (leftMulR A (R.slotAction h *ᵥ fun i => μ (i, ())) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim V) (WordIdx R.letterDim V) L.K)) *ᵥ (X *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  -- the inner part `θ₁ ⋆ (μ ⋆ φ)` through `Y`
  have hinner : Y *ᵥ (fun q => (R.catMat A (wordPassage (R.refPassage laws) l) θ₁
        (WordIdx R.letterDim u) *ᵥ (fun q' => (R.catMat A (RefPassage.trivial R.Reg L.K) μ
          (WordIdx R.letterDim u) *ᵥ φ) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l u q.2)) =
      fun q => (R.catMat A (wordPassage (R.refPassage laws) l)
          ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim l) (WordIdx R.letterDim l) L.K)) *ᵥ θ₁)
          (WordIdx R.letterDim V) *ᵥ (fun q' => (R.catMat A (RefPassage.trivial R.Reg L.K)
            ((R.slotAction h ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ μ)
          (WordIdx R.letterDim V) *ᵥ (X *ᵥ φ)) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l V q.2) := by
    rw [hYdef, Matrix.submatrix_mulVec_equiv]
    have e1 : ((fun q => (R.catMat A (wordPassage (R.refPassage laws) l) θ₁
        (WordIdx R.letterDim u) *ᵥ (fun q' => (R.catMat A (RefPassage.trivial R.Reg L.K) μ
          (WordIdx R.letterDim u) *ᵥ φ) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l u q.2)) ∘
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u)).symm) =
        R.catMat A (wordPassage (R.refPassage laws) l) θ₁ (WordIdx R.letterDim u) *ᵥ
          (fun q' => (R.catMat A (RefPassage.trivial R.Reg L.K) μ
            (WordIdx R.letterDim u) *ᵥ φ) (q'.1, ((), q'.2))) := by
      funext ⟨r', x'⟩
      simp [Equiv.prodCongr_symm]
    rw [e1, Matrix.mulVec_mulVec, R.loopMap_catMat laws _ θ₁ hX (R.slotComm_word laws h l),
      ← Matrix.mulVec_mulVec, hm, hm', hXm, hαμ]
    rfl
  rw [growOp, Matrix.submatrix_mulVec_equiv]
  have e2 : (R.assemble laws θ₁ μ φ ψ ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim (l ++ u) r)).symm) =
      R.catMat A (wordPassage (R.refPassage laws) (l ++ u))
        (fun q => (R.catMat A (wordPassage (R.refPassage laws) l) θ₁
          (WordIdx R.letterDim u) *ᵥ (fun q' => (R.catMat A (RefPassage.trivial R.Reg L.K) μ
            (WordIdx R.letterDim u) *ᵥ φ) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l u q.2))
        (WordIdx R.letterDim r) *ᵥ ψ := by
    funext ⟨r', x'⟩
    simp [assemble, Equiv.prodCongr_symm, A]
  rw [e2, Matrix.mulVec_mulVec, R.extendRight_catMat laws _ _ hY, hinner]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
