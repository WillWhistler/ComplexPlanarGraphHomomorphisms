module

public import SymPlGH.Paper.Section15GradesWithLoopFull
public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# Loops with a frame law, and the Gram of the product of the pairs of loops

Let `A` be the algebra of a matching cut with block units `p_a` (`CentralBlocks`) and let `L` be a star
subalgebra of the matrices, with the loops `L_{ag} = p_a (L ∩ C_g) p_a` (`LoopSystem.loopSpace`). The loops
of grade zero need not be scalars. They are replaced by a frame law:

* `FrameLoops Z L w`: over every trace-orthonormal basis `u` of a nonzero loop space `L_{ag}`, the two frame
  sums `∑ u_k u_kᴴ` and `∑ u_kᴴ u_k` are `w⁻¹ p_a`, with one number `w` for all summands and grades;
* `FrameLoops.full_loops`: a frame law with `w > 0` makes the loops full, so the grades with a loop at a
  summand form a group (`gradesWithLoopFull`);
* `pairRange Z L a b`: the span of the flat pairs `xᵀ ⊗ y` of loops `x ∈ L_{ag}`, `y ∈ L_{b,-g}`, over all
  grades, and `pairRangeAll Z L`, the sum of these ranges over all pairs of summands;
* `pairRange_gram`: **the Gram of the product of the pairs of loops is a scalar on every `(a, b)`**: for a
  trace-orthonormal basis `e` of the range of all the pairs, `∑_{k,l} ⟨e_k e_l, z⟩ e_k e_l` is
  `|Γ_a ∩ Γ_b| / w²` times `z` for `z` in the range over `(a, b)`, the count of the live grades of the pair.

The trace form is `⟨x, y⟩ = tr(xᴴ y)`, and the pairs multiply as matrices,
`(x₁ᵀ ⊗ y₁)(x₂ᵀ ⊗ y₂) = (x₂ x₁)ᵀ ⊗ (y₁ y₂)`. The Gram does not depend on the basis `e`: it is
`z ↦ z ∑_i f_iᴴ f_i` for any Parseval family `f` of the range lying in it (`traceGram_eq_mul`), and the
products `u_iᵀ ⊗ v_j` of orthonormal bases of the loop spaces are one.

Paper: Lemma 15.17(b), Section 15.12, Step 4 and (5a) (the Gram of the product of the pairs of loops; the
frame sums of the loops, the same at every summand and grade, by (P) in the form for tables).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

/-! ### Frames for the trace form -/

section TraceFrames

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The sum `∑_k ⟨e_k, X⟩ e_k` over a finite family of matrices, for the trace form; the orthogonal
projection onto the span when the family is orthonormal. -/
def traceFrameProj {κ : Type} [Fintype κ] (e : κ → Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := ∑ k, ((e k)ᴴ * X).trace • e k
  map_add' X Y := by
    simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem traceFrameProj_apply {κ : Type} [Fintype κ] (e : κ → Matrix β β ℂ) (X : Matrix β β ℂ) :
    traceFrameProj e X = ∑ k, ((e k)ᴴ * X).trace • e k := rfl

/-- An orthonormal family fixes its span. -/
theorem traceFrameProj_of_orthonormal {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → Matrix β β ℂ}
    (he : ∀ k l, ((e k)ᴴ * e l).trace = if k = l then 1 else 0) {X : Matrix β β ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range e)) : traceFrameProj e X = X := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  rw [traceFrameProj_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The Gram of the product on a subspace closed under products and adjoints**: for an orthonormal basis
`e` of `J` and any family `f` in `J` fixing `J`, `∑_{k,l} ⟨e_k e_l, z⟩ e_k e_l = z ∑_i f_iᴴ f_i` on `J`. -/
theorem traceGram_eq_mul {n : ℕ} {κ : Type} [Fintype κ] {J : Submodule ℂ (Matrix β β ℂ)}
    (hmul : ∀ X ∈ J, ∀ Y ∈ J, X * Y ∈ J) (hstar : ∀ X ∈ J, Xᴴ ∈ J)
    {e : Fin n → Matrix β β ℂ} (he : ∀ k l, ((e k)ᴴ * e l).trace = if k = l then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range e) = J)
    {f : κ → Matrix β β ℂ} (hf : ∀ i, f i ∈ J) (hfJ : ∀ X ∈ J, traceFrameProj f X = X)
    {z : Matrix β β ℂ} (hz : z ∈ J) :
    ∑ k, ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l) = z * ∑ i, (f i)ᴴ * f i := by
  have hek : ∀ k, e k ∈ J := fun k => hspan ▸ Submodule.subset_span ⟨k, rfl⟩
  have hQe : ∀ X ∈ J, traceFrameProj e X = X := fun X hX =>
    traceFrameProj_of_orthonormal he (hspan.symm ▸ hX)
  have step1 : ∀ k, ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l) =
      ∑ i, ((f i)ᴴ * ((e k)ᴴ * z)).trace • (e k * f i) := by
    intro k
    have hJ : (e k)ᴴ * z ∈ J := hmul _ (hstar _ (hek k)) _ hz
    calc ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l)
        = e k * traceFrameProj e ((e k)ᴴ * z) := by
          rw [traceFrameProj_apply, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_smul]
      _ = e k * traceFrameProj f ((e k)ᴴ * z) := by rw [hQe _ hJ, hfJ _ hJ]
      _ = ∑ i, ((f i)ᴴ * ((e k)ᴴ * z)).trace • (e k * f i) := by
          rw [traceFrameProj_apply, Matrix.mul_sum]
          simp only [Matrix.mul_smul]
  rw [Finset.sum_congr rfl fun k _ => step1 k, Finset.sum_comm, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hJ : z * (f i)ᴴ ∈ J := hmul _ hz _ (hstar _ (hf i))
  calc ∑ k, ((f i)ᴴ * ((e k)ᴴ * z)).trace • (e k * f i)
      = traceFrameProj e (z * (f i)ᴴ) * f i := by
        rw [traceFrameProj_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_mul, trace_mul_comm (f i)ᴴ, Matrix.mul_assoc]
    _ = z * ((f i)ᴴ * f i) := by rw [hQe _ hJ, Matrix.mul_assoc]

open SymPlGH.Evaluation.Odd.Fine in
/-- **Every subspace of matrices has a trace-orthonormal basis.** -/
theorem exists_traceOrthonormalBasis (V : Submodule ℂ (Matrix β β ℂ)) :
    ∃ (n : ℕ) (u : Fin n → Matrix β β ℂ),
      (∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0) ∧
        Submodule.span ℂ (Set.range u) = V := by
  let V' : Submodule ℂ (EuclideanSpace ℂ (β × β)) := V.map (hsFlat (ι := β)).toLinearMap
  let ob := stdOrthonormalBasis ℂ V'
  have hmem : ∀ k, hsFlat.symm (ob k : EuclideanSpace ℂ (β × β)) ∈ V := by
    intro k
    obtain ⟨y, hy, e⟩ := Submodule.mem_map.mp (ob k).2
    rw [← e]
    simpa using hy
  refine ⟨Module.finrank ℂ V', fun k => hsFlat.symm (ob k : EuclideanSpace ℂ (β × β)), ?_, ?_⟩
  · intro k l
    rw [← inner_hsFlat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← Submodule.coe_inner, orthonormal_iff_ite.mp ob.orthonormal]
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
    · rintro _ ⟨k, rfl⟩
      exact hmem k
    · have hx' : hsFlat x ∈ V' := Submodule.mem_map_of_mem hx
      have h := ob.sum_repr' (⟨hsFlat x, hx'⟩ : V')
      have h2 := congrArg (Subtype.val) h
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      have hx2 : x = ∑ k, ((hsFlat.symm (ob k : EuclideanSpace ℂ (β × β)))ᴴ * x).trace •
          hsFlat.symm (ob k : EuclideanSpace ℂ (β × β)) := by
        apply hsFlat.injective
        rw [map_sum]
        conv_lhs => rw [← h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, LinearEquiv.apply_symm_apply, Submodule.coe_inner, ← inner_hsFlat,
          LinearEquiv.apply_symm_apply]
      rw [hx2]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end TraceFrames

/-! ### The frame law -/

section Frames

variable {A : MatchingCutAlgebra}

/-- **The frame law of the loops**: over every trace-orthonormal basis `u` of a nonzero loop space
`L_{ag}`, the two frame sums `∑ u_k u_kᴴ` and `∑ u_kᴴ u_k` are `w⁻¹ p_a`, with one number `w` for all
summands and grades. -/
def FrameLoops (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)) (w : ℝ) : Prop :=
  ∀ a g, LoopSystem.loopSpace Z L a g ≠ ⊥ → ∀ (n : ℕ) (u : Fin n → Matrix A.ι A.ι ℂ),
    (∀ k, u k ∈ LoopSystem.loopSpace Z L a g) →
    (∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0) →
    Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace Z L a g →
    ∑ k, u k * (u k)ᴴ = ((w : ℂ)⁻¹) • Z.p a ∧ ∑ k, (u k)ᴴ * u k = ((w : ℂ)⁻¹) • Z.p a

variable (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))

/-- The size of the chosen trace-orthonormal basis of the loop space `L_{ag}`. -/
def loopBasisCard (a : Fin Z.r) (g : A.G) : ℕ :=
  Classical.choose (exists_traceOrthonormalBasis (LoopSystem.loopSpace Z L a g))

/-- **A chosen trace-orthonormal basis of the loop space** `L_{ag}`. -/
def loopBasis (a : Fin Z.r) (g : A.G) : Fin (loopBasisCard Z L a g) → Matrix A.ι A.ι ℂ :=
  Classical.choose (Classical.choose_spec (exists_traceOrthonormalBasis (LoopSystem.loopSpace Z L a g)))

variable {Z L}

theorem loopBasis_orthonormal (a : Fin Z.r) (g : A.G) (k l : Fin (loopBasisCard Z L a g)) :
    ((loopBasis Z L a g k)ᴴ * loopBasis Z L a g l).trace = if k = l then 1 else 0 :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_traceOrthonormalBasis (LoopSystem.loopSpace Z L a g)))).1 k l

theorem loopBasis_span (a : Fin Z.r) (g : A.G) :
    Submodule.span ℂ (Set.range (loopBasis Z L a g)) = LoopSystem.loopSpace Z L a g :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_traceOrthonormalBasis (LoopSystem.loopSpace Z L a g)))).2

theorem loopBasis_mem (a : Fin Z.r) (g : A.G) (k : Fin (loopBasisCard Z L a g)) :
    loopBasis Z L a g k ∈ LoopSystem.loopSpace Z L a g :=
  loopBasis_span (Z := Z) (L := L) a g ▸ Submodule.subset_span ⟨k, rfl⟩

theorem loopBasis_expand {a : Fin Z.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) :
    ∑ k, ((loopBasis Z L a g k)ᴴ * x).trace • loopBasis Z L a g k = x :=
  traceFrameProj_of_orthonormal (loopBasis_orthonormal a g) ((loopBasis_span a g).symm ▸ hx)

theorem loopBasis_eq_zero {a : Fin Z.r} {g : A.G} (h : LoopSystem.loopSpace Z L a g = ⊥)
    (k : Fin (loopBasisCard Z L a g)) : loopBasis Z L a g k = 0 := by
  have := loopBasis_mem (Z := Z) (L := L) a g k
  rw [h] at this
  exact (Submodule.mem_bot ℂ).mp this

variable {w : ℝ}

/-- **A frame law makes the loops full**: `√w u_k` over a trace-orthonormal basis `u` of a nonzero loop
space multiply back onto the block unit. -/
theorem FrameLoops.full_loops (hw : 0 < w) (hF : FrameLoops Z L w) : FullLoops Z L := by
  intro a g hg
  have h2 := (hF a g hg _ (loopBasis Z L a g) (loopBasis_mem a g) (loopBasis_orthonormal a g)
    (loopBasis_span a g)).2
  refine ⟨_, fun k => ((Real.sqrt w : ℝ) : ℂ) • loopBasis Z L a g k,
    fun k => (LoopSystem.loopSpace Z L a g).smul_mem _ (loopBasis_mem a g k), ?_⟩
  have hs : ((Real.sqrt w : ℝ) : ℂ) * star ((Real.sqrt w : ℝ) : ℂ) = (w : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, h2]
  rw [hs, mul_inv_cancel₀ hw0, one_smul]

end Frames

/-! ### The ranges of the pairs of loops -/

section Pairs

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))

/-- **The flat range of the pairs of loops over `(a, b)`**: the span of `xᵀ ⊗ y` with `x ∈ L_{ag}` and
`y ∈ L_{b,-g}`, over all grades `g`. -/
def pairRange (a b : Fin Z.r) : Submodule ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  ⨆ g, Submodule.span ℂ {M | ∃ x ∈ LoopSystem.loopSpace Z L a g, ∃ y ∈ LoopSystem.loopSpace Z L b (-g),
    M = xᵀ ⊗ₖ y}

/-- **The flat range of all the pairs of loops**, over all pairs of summands. -/
def pairRangeAll : Submodule ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  ⨆ a, ⨆ b, pairRange Z L a b

/-- The flat pairs of loops over `(a, b)`. -/
def pairGens (a b : Fin Z.r) : Set (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  ⋃ g, {M | ∃ x ∈ LoopSystem.loopSpace Z L a g, ∃ y ∈ LoopSystem.loopSpace Z L b (-g), M = xᵀ ⊗ₖ y}

/-- The flat pairs of loops over all pairs of summands. -/
def allPairGens : Set (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) := ⋃ a, ⋃ b, pairGens Z L a b

theorem pairRange_eq_span (a b : Fin Z.r) :
    pairRange Z L a b = Submodule.span ℂ (pairGens Z L a b) := by
  rw [pairRange, pairGens, Submodule.iSup_span]

theorem pairRangeAll_eq_span : pairRangeAll Z L = Submodule.span ℂ (allPairGens Z L) := by
  simp only [pairRangeAll, pairRange_eq_span, allPairGens, Submodule.span_iUnion]

variable {Z L}

theorem pairRange_le_all (a b : Fin Z.r) : pairRange Z L a b ≤ pairRangeAll Z L :=
  le_iSup_of_le a (le_iSup (fun b => pairRange Z L a b) b)

/-! #### Loops of different summands -/

theorem block_mul_loop {a c : Fin Z.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) : Z.p c * x = if c = a then x else 0 := by
  split_ifs with h
  · subst h; exact hx.2.2.1
  · rw [← hx.2.2.1, ← Matrix.mul_assoc, Z.orth h, Matrix.zero_mul]

theorem loop_mul_block {a c : Fin Z.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) : x * Z.p c = if c = a then x else 0 := by
  split_ifs with h
  · subst h; exact hx.2.2.2
  · rw [← hx.2.2.2, Matrix.mul_assoc, Z.orth (Ne.symm h), Matrix.mul_zero]

theorem loop_mul_loop_of_ne {a c : Fin Z.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) (hy : y ∈ LoopSystem.loopSpace Z L c h) (hac : a ≠ c) :
    x * y = 0 := by
  rw [← hx.2.2.2, ← hy.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc (Z.p a), Z.orth hac,
    Matrix.zero_mul, Matrix.mul_zero]

/-- Loops of different summands or grades are orthogonal for the trace form. -/
theorem trace_loop_orth {a c : Fin Z.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) (hy : y ∈ LoopSystem.loopSpace Z L c h)
    (hne : (a, g) ≠ (c, h)) : (xᴴ * y).trace = 0 := by
  by_cases hac : a = c
  · subst hac
    have hgh : g ≠ h := fun e => hne (by rw [e])
    exact A.orthogonal hgh hx.1 hy.1
  · rw [loop_mul_loop_of_ne (LoopSystem.loopSpace_star_mem hx) hy hac, trace_zero]

/-- The trace form of two flat pairs. -/
theorem trace_pair (x y x' y' : Matrix A.ι A.ι ℂ) :
    (((xᵀ ⊗ₖ y)ᴴ * (x'ᵀ ⊗ₖ y')).trace) = (xᴴ * x').trace * (yᴴ * y').trace := by
  rw [MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, trace_kronecker, trace_transpose,
    trace_mul_comm x']

theorem transpose_sum_kronecker_sum {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    (X : κ₁ → Matrix A.ι A.ι ℂ) (Y : κ₂ → Matrix A.ι A.ι ℂ) :
    (∑ i, X i)ᵀ ⊗ₖ (∑ j, Y j) = ∑ p : κ₁ × κ₂, (X p.1)ᵀ ⊗ₖ Y p.2 := by
  ext s t
  simp only [kroneckerMap_apply, transpose_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-! #### The range of the pairs is closed under products and adjoints -/

theorem star_mem_allPairGens {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ allPairGens Z L) :
    Mᴴ ∈ allPairGens Z L := by
  simp only [allPairGens, pairGens, Set.mem_iUnion, Set.mem_ofPred_eq] at hM ⊢
  obtain ⟨a, b, g, x, hx, y, hy, rfl⟩ := hM
  exact ⟨a, b, -g, xᴴ, LoopSystem.loopSpace_star_mem hx, yᴴ, LoopSystem.loopSpace_star_mem hy,
    MatchingCutAlgebra.pairOp_star x y⟩

theorem mul_mem_span_allPairGens {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ allPairGens Z L)
    (hN : N ∈ allPairGens Z L) : M * N ∈ Submodule.span ℂ (allPairGens Z L) := by
  simp only [allPairGens, pairGens, Set.mem_iUnion, Set.mem_ofPred_eq] at hM hN
  obtain ⟨a, b, g, x, hx, y, hy, rfl⟩ := hM
  obtain ⟨a', b', g', x', hx', y', hy', rfl⟩ := hN
  rw [MatchingCutAlgebra.pairOp_mul]
  by_cases ha : a' = a
  · by_cases hb : b = b'
    · subst ha hb
      refine Submodule.subset_span ?_
      simp only [allPairGens, pairGens, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨a', b, g' + g, x' * x, LoopSystem.loopSpace_mul_mem hx' hx, y * y', ?_, rfl⟩
      have := LoopSystem.loopSpace_mul_mem hy hy'
      rwa [← neg_add, add_comm g g'] at this
    · rw [loop_mul_loop_of_ne hy hy' hb, kronecker_zero]
      exact Submodule.zero_mem _
  · rw [loop_mul_loop_of_ne hx' hx ha, transpose_zero, zero_kronecker]
    exact Submodule.zero_mem _

theorem pairRangeAll_mul_mem {X Y : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hX : X ∈ pairRangeAll Z L)
    (hY : Y ∈ pairRangeAll Z L) : X * Y ∈ pairRangeAll Z L := by
  rw [pairRangeAll_eq_span] at hX hY ⊢
  have h := Submodule.mul_mem_mul hX hY
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨M, hM, N, hN, rfl⟩
  exact mul_mem_span_allPairGens hM hN

theorem pairRangeAll_star_mem {X : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hX : X ∈ pairRangeAll Z L) :
    Xᴴ ∈ pairRangeAll Z L := by
  rw [pairRangeAll_eq_span] at hX ⊢
  induction hX using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (star_mem_allPairGens hM)
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add M N _ _ hM hN => rw [conjTranspose_add]; exact Submodule.add_mem _ hM hN
  | smul c M _ hM => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hM

/-! #### The products of the bases of the loops: a Parseval family of the range -/

variable (Z L) in
/-- The index of the products of the chosen bases of the loops: a pair of summands `(a, b)`, a grade `g`,
and an index of each of the bases of `L_{ag}` and `L_{b,-g}`. -/
abbrev PairBasisIndex : Type :=
  Σ t : Fin Z.r × Fin Z.r × A.G, Fin (loopBasisCard Z L t.1 t.2.2) × Fin (loopBasisCard Z L t.2.1 (-t.2.2))

variable (Z L) in
/-- **The flat pairs of the chosen bases of the loops**, `u_iᵀ ⊗ v_j` for the bases `u` of `L_{ag}` and
`v` of `L_{b,-g}`. -/
def pairBasis (s : PairBasisIndex Z L) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  (loopBasis Z L s.1.1 s.1.2.2 s.2.1)ᵀ ⊗ₖ loopBasis Z L s.1.2.1 (-s.1.2.2) s.2.2

theorem pairBasis_mem (s : PairBasisIndex Z L) : pairBasis Z L s ∈ pairRangeAll Z L := by
  rw [pairRangeAll_eq_span]
  refine Submodule.subset_span ?_
  simp only [allPairGens, pairGens, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨s.1.1, s.1.2.1, s.1.2.2, _, loopBasis_mem _ _ s.2.1, _, loopBasis_mem _ _ s.2.2, rfl⟩

/-- The flat pairs of the bases fix every flat pair of loops. -/
theorem traceFrameProj_pairBasis_gen {a b : Fin Z.r} {g : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a g) (hy : y ∈ LoopSystem.loopSpace Z L b (-g)) :
    traceFrameProj (pairBasis Z L) (xᵀ ⊗ₖ y) = xᵀ ⊗ₖ y := by
  rw [traceFrameProj_apply, Fintype.sum_sigma, Finset.sum_eq_single (a, b, g)]
  · simp only [pairBasis, trace_pair]
    conv_rhs => rw [← loopBasis_expand hx, ← loopBasis_expand hy]
    rw [transpose_sum_kronecker_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [transpose_smul, smul_kronecker, kronecker_smul, smul_smul]
  · rintro ⟨a', b', h⟩ _ hne
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [pairBasis, trace_pair]
    by_cases h1 : (a', h) = (a, g)
    · have h2 : (b', -h) ≠ (b, -g) := by
        intro e
        apply hne
        simp only [Prod.mk.injEq] at h1 e ⊢
        exact ⟨h1.1, e.1, h1.2⟩
      rw [trace_loop_orth (loopBasis_mem _ _ p.2) hy h2, mul_zero, zero_smul]
    · rw [trace_loop_orth (loopBasis_mem _ _ p.1) hx h1, zero_mul, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem traceFrameProj_pairBasis {X : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hX : X ∈ pairRangeAll Z L) :
    traceFrameProj (pairBasis Z L) X = X := by
  rw [pairRangeAll_eq_span] at hX
  induction hX using Submodule.span_induction with
  | mem M hM =>
    simp only [allPairGens, pairGens, Set.mem_iUnion, Set.mem_ofPred_eq] at hM
    obtain ⟨a, b, g, x, hx, y, hy, rfl⟩ := hM
    exact traceFrameProj_pairBasis_gen hx hy
  | zero => exact map_zero _
  | add M N _ _ hM hN => rw [map_add, hM, hN]
  | smul c M _ hM => rw [map_smul, hM]

/-! #### The frame sum of the pairs -/

variable {w : ℝ}

/-- **The frame sum of the flat pairs of the bases**: `∑ f_sᴴ f_s = w⁻² ∑ p_aᵀ ⊗ p_b` over the live
grades of every pair of summands. -/
theorem sum_pairBasis_gram (hF : FrameLoops Z L w) :
    ∑ s, (pairBasis Z L s)ᴴ * pairBasis Z L s =
      ∑ t : Fin Z.r × Fin Z.r × A.G, if t.2.2 ∈ LoopSystem.pairLive Z L t.1 t.2.1 then
        ((w : ℂ)⁻¹ * (w : ℂ)⁻¹) • ((Z.p t.1)ᵀ ⊗ₖ Z.p t.2.1) else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨a, b, g⟩ := t
  simp only [pairBasis, MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul]
  rw [← transpose_sum_kronecker_sum (fun i => loopBasis Z L a g i * (loopBasis Z L a g i)ᴴ)
    (fun j => (loopBasis Z L b (-g) j)ᴴ * loopBasis Z L b (-g) j)]
  split_ifs with hl
  · rw [LoopSystem.mem_pairLive] at hl
    rw [(hF a g hl.1 _ _ (loopBasis_mem a g) (loopBasis_orthonormal a g) (loopBasis_span a g)).1,
      (hF b (-g) hl.2 _ _ (loopBasis_mem b (-g)) (loopBasis_orthonormal b (-g)) (loopBasis_span b (-g))).2,
      transpose_smul, smul_kronecker, kronecker_smul, smul_smul]
  · rw [LoopSystem.mem_pairLive, not_and_or, not_not, not_not] at hl
    rcases hl with hl | hl
    · simp only [loopBasis_eq_zero hl, Matrix.zero_mul, Finset.sum_const_zero, transpose_zero,
        zero_kronecker]
    · simp only [loopBasis_eq_zero hl, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
        kronecker_zero]

/-- On the range over `(a, b)` the block units `p_cᵀ ⊗ p_d` act by the indicator of `(c, d) = (a, b)`. -/
theorem pairRange_mul_blocks {a b : Fin Z.r} {z : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hz : z ∈ pairRange Z L a b) (c d : Fin Z.r) :
    z * ((Z.p c)ᵀ ⊗ₖ Z.p d) = (if c = a ∧ d = b then (1 : ℂ) else 0) • z := by
  rw [pairRange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem M hM =>
    simp only [pairGens, Set.mem_iUnion, Set.mem_ofPred_eq] at hM
    obtain ⟨g, x, hx, y, hy, rfl⟩ := hM
    rw [MatchingCutAlgebra.pairOp_mul, block_mul_loop hx, loop_mul_block hy]
    by_cases hc : c = a
    · by_cases hd : d = b
      · simp [hc, hd]
      · simp [hd]
    · simp [hc]
  | zero => rw [Matrix.zero_mul, smul_zero]
  | add M N _ _ hM hN => rw [Matrix.add_mul, hM, hN, smul_add]
  | smul c' M _ hM => rw [Matrix.smul_mul, hM, smul_comm]

/-- **The Gram of the product of the pairs of loops is a scalar on every `(a, b)`**: for a
trace-orthonormal basis `e` of the range of all the pairs of loops, `∑_{k,l} ⟨e_k e_l, z⟩ e_k e_l` is
`pairCount a b / w²` times `z` on the range over `(a, b)`. -/
theorem pairRange_gram (hw : 0 < w) (hF : FrameLoops Z L w) (n : ℕ)
    (e : Fin n → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (he : (∀ k l, ((e k)ᴴ * e l).trace = if k = l then 1 else 0))
    (hspan : Submodule.span ℂ (Set.range e) = pairRangeAll Z L) (a b : Fin Z.r)
    (z : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) (hz : z ∈ pairRange Z L a b) :
    ∑ k, ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l) =
      ((LoopSystem.pairCount Z L a b : ℂ) / ((w : ℂ) ^ 2)) • z := by
  have _hw := hw
  rw [traceGram_eq_mul (fun _ hX _ hY => pairRangeAll_mul_mem hX hY) (fun _ hX => pairRangeAll_star_mem hX)
    he hspan pairBasis_mem (fun _ hX => traceFrameProj_pairBasis hX) (pairRange_le_all a b hz),
    sum_pairBasis_gram hF, Matrix.mul_sum]
  have hterm : ∀ t : Fin Z.r × Fin Z.r × A.G,
      z * (if t.2.2 ∈ LoopSystem.pairLive Z L t.1 t.2.1 then
        ((w : ℂ)⁻¹ * (w : ℂ)⁻¹) • ((Z.p t.1)ᵀ ⊗ₖ Z.p t.2.1) else 0) =
      if t.1 = a ∧ t.2.1 = b ∧ t.2.2 ∈ LoopSystem.pairLive Z L a b then
        ((w : ℂ)⁻¹ * (w : ℂ)⁻¹) • z else 0 := by
    rintro ⟨c, d, g⟩
    dsimp only
    split_ifs with h1 h2 h2
    · rw [Matrix.mul_smul, pairRange_mul_blocks hz]
      simp only [h2.1, h2.2.1, and_self, ite_true, one_smul]
    · rw [Matrix.mul_smul, pairRange_mul_blocks hz]
      have : ¬ (c = a ∧ d = b) := fun h => h2 ⟨h.1, h.2, h.1 ▸ h.2 ▸ h1⟩
      simp only [this, ite_false, zero_smul, smul_zero]
    · obtain ⟨rfl, rfl, h3⟩ := h2
      exact absurd h3 h1
    · rw [Matrix.mul_zero]
  rw [Finset.sum_congr rfl fun t _ => hterm t, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [true_and]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, ← LoopSystem.pairCount_eq_card,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      ring
    · intro d _ hd
      exact Finset.sum_eq_zero fun g _ => by simp [hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun t _ => by simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

end Pairs

end SymPlGH.Paper.Section15
