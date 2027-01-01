module

public import SymPlGH.Paper.Section15StepsLoops

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.64 (Step 4): the product of the spaces of loops `L_{iγ} ⊗_{L_{i0}} L_{iγ'} → L_{i,γ+γ'}`

Let `A` be the algebra of a matching cut with block units `p_i`, `L` a star subalgebra of the matrices with the loops
`L_{iγ} = p_i (L ∩ C_γ) p_i`, and suppose the frame law with the one number `g_L = w⁻¹`: over every trace-orthonormal
basis `(x_k)` of a nonzero `L_{iγ}`, `Σ x_k x_k^† = g_L p_i = Σ x_k^† x_k`.

* `loopBalance`: the balancing relations `x b ⊗ y - x ⊗ b y`, `b ∈ L_{i0}`, in `L_{iγ} ⊗ L_{iγ'}`; the quotient by
  them is the product `L_{iγ} ⊗_{L_{i0}} L_{iγ'}` over `L_{i0}`.
* `loopTensorMul`, `loopProduct`: the multiplication `x ⊗ y ↦ x y` into `L_{i,γ+γ'}`, and the map it induces on the
  product over `L_{i0}`.
* `loopProduct_bijective`: **the product `L_{iγ} ⊗_{L_{i0}} L_{iγ'} → L_{i,γ+γ'}` is a bijection** for `γ` with a
  nonzero loop at `i`; its inverse is `z ↦ g_L⁻¹ Σ_k x_k ⊗ x_k^† z`.
* `loopProduct_gram`: **its Gram is `g_L`**: for trace-orthonormal bases `(x_k)` of `L_{iγ}` and `(y_l)` of
  `L_{iγ'}`, `Σ_{k,l} ⟨x_k y_l, z⟩ x_k y_l = g_L z` on `L_{i,γ+γ'}`.
* `loopProducts_eq`: **`L_{i,-γ} L_{iγ} = L_{i0}`**: the span of the products is `L_{i0}`.
* `loopProduct_at_cut`: the three statements at a component of the fine opening with the numbering of the centre
  adjoined, with `g_L = 1/(|Γ| b)` (`loops_frameLaw`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 Matrix SymPlGH.Evaluation.Odd.Selection TensorProduct

section Generic

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A) (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))
  (a : Fin Z.r) (g g' : A.G)

/-- The space of loops `L_{ag}` as a type, with its structure of a vector space. -/
def LoopsAt (a : Fin Z.r) (g : A.G) : Type := ↥(LoopSystem.loopSpace Z L a g)

instance (a : Fin Z.r) (g : A.G) : AddCommGroup (LoopsAt Z L a g) := Submodule.addCommGroup _
instance (a : Fin Z.r) (g : A.G) : Module ℂ (LoopsAt Z L a g) := Submodule.module _

/-- The matrix of a loop. -/
def loopsAtVal (a : Fin Z.r) (g : A.G) : LoopsAt Z L a g →ₗ[ℂ] Matrix A.ι A.ι ℂ := (LoopSystem.loopSpace Z L a g).subtype

variable {Z L a g g'}

/-- A loop from a matrix in `L_{ag}`. -/
def loopsAtMk {x : Matrix A.ι A.ι ℂ} (hx : x ∈ LoopSystem.loopSpace Z L a g) : LoopsAt Z L a g :=
  (⟨x, hx⟩ : ↥(LoopSystem.loopSpace Z L a g))

@[simp] theorem loopsAtVal_mk {x : Matrix A.ι A.ι ℂ} (hx : x ∈ LoopSystem.loopSpace Z L a g) :
    loopsAtVal Z L a g (loopsAtMk hx) = x := rfl

theorem loopsAtVal_mem (x : LoopsAt Z L a g) : loopsAtVal Z L a g x ∈ LoopSystem.loopSpace Z L a g :=
  (show ↥(LoopSystem.loopSpace Z L a g) from x).2

theorem loopsAtExt {x y : LoopsAt Z L a g} (h : loopsAtVal Z L a g x = loopsAtVal Z L a g y) : x = y :=
  Subtype.ext (p := fun m => m ∈ LoopSystem.loopSpace Z L a g) h

theorem loop_mul_mem' {h₁ h₂ h : A.G} (e : h₁ + h₂ = h) {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ LoopSystem.loopSpace Z L a h₁) (hy : y ∈ LoopSystem.loopSpace Z L a h₂) :
    x * y ∈ LoopSystem.loopSpace Z L a h := e ▸ LoopSystem.loopSpace_mul_mem hx hy

/-- The right action of `L_{a0}` on `L_{ag}`. -/
def loopRMul (x : LoopsAt Z L a g) (b : LoopsAt Z L a 0) : LoopsAt Z L a g :=
  loopsAtMk (loop_mul_mem' (add_zero g) (loopsAtVal_mem x) (loopsAtVal_mem b))

/-- The left action of `L_{a0}` on `L_{ag'}`. -/
def loopLMul (b : LoopsAt Z L a 0) (y : LoopsAt Z L a g') : LoopsAt Z L a g' :=
  loopsAtMk (loop_mul_mem' (zero_add g') (loopsAtVal_mem b) (loopsAtVal_mem y))

variable (Z L a g g')

/-- **The balancing relations** `x b ⊗ y - x ⊗ b y`, `b ∈ L_{a0}`, in `L_{ag} ⊗ L_{ag'}`. -/
def loopBalance : Submodule ℂ (LoopsAt Z L a g ⊗[ℂ] LoopsAt Z L a g') :=
  Submodule.span ℂ {t | ∃ (x : LoopsAt Z L a g) (b : LoopsAt Z L a 0) (y : LoopsAt Z L a g'),
    t = loopRMul x b ⊗ₜ y - x ⊗ₜ loopLMul b y}

/-- The product of two loops as a bilinear map into `L_{a,g+g'}`. -/
def loopMulBil : LoopsAt Z L a g →ₗ[ℂ] LoopsAt Z L a g' →ₗ[ℂ] LoopsAt Z L a (g + g') :=
  LinearMap.mk₂ ℂ (fun x y => loopsAtMk (LoopSystem.loopSpace_mul_mem (loopsAtVal_mem x) (loopsAtVal_mem y)))
    (fun _ _ _ => loopsAtExt (by simp only [loopsAtVal_mk, map_add, Matrix.add_mul]))
    (fun _ _ _ => loopsAtExt (by simp only [loopsAtVal_mk, map_smul, Matrix.smul_mul]))
    (fun _ _ _ => loopsAtExt (by simp only [loopsAtVal_mk, map_add, Matrix.mul_add]))
    (fun _ _ _ => loopsAtExt (by simp only [loopsAtVal_mk, map_smul, Matrix.mul_smul]))

/-- **The multiplication `x ⊗ y ↦ x y`** of `L_{ag} ⊗ L_{ag'}` into `L_{a,g+g'}`. -/
def loopTensorMul : LoopsAt Z L a g ⊗[ℂ] LoopsAt Z L a g' →ₗ[ℂ] LoopsAt Z L a (g + g') :=
  TensorProduct.lift (loopMulBil Z L a g g')

theorem loopTensorMul_tmul (x : LoopsAt Z L a g) (y : LoopsAt Z L a g') :
    loopsAtVal Z L a (g + g') (loopTensorMul Z L a g g' (x ⊗ₜ y)) = loopsAtVal Z L a g x * loopsAtVal Z L a g' y := by
  simp only [loopTensorMul, TensorProduct.lift.tmul]
  rfl

theorem loopBalance_le_ker : loopBalance Z L a g g' ≤ LinearMap.ker (loopTensorMul Z L a g g') := by
  refine Submodule.span_le.mpr ?_
  rintro t ⟨x, b, y, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  refine sub_eq_zero.mpr (loopsAtExt ?_)
  rw [loopTensorMul_tmul, loopTensorMul_tmul]
  simp only [loopRMul, loopLMul, loopsAtVal_mk]
  exact Matrix.mul_assoc _ _ _

/-- **The product of the spaces of loops over `L_{a0}`**: the map `L_{ag} ⊗_{L_{a0}} L_{ag'} → L_{a,g+g'}` induced by
the multiplication on the quotient by the balancing relations. -/
def loopProduct : (LoopsAt Z L a g ⊗[ℂ] LoopsAt Z L a g') ⧸ loopBalance Z L a g g' →ₗ[ℂ] LoopsAt Z L a (g + g') :=
  (loopBalance Z L a g g').liftQ (loopTensorMul Z L a g g') (loopBalance_le_ker Z L a g g')

/-- Left multiplication by the adjoint of a loop of grade `g` carries `L_{a,g+g'}` to `L_{ag'}`. -/
def loopLeftMul (u : Matrix A.ι A.ι ℂ) (hu : u ∈ LoopSystem.loopSpace Z L a g) :
    LoopsAt Z L a (g + g') →ₗ[ℂ] LoopsAt Z L a g' where
  toFun z := loopsAtMk (loop_mul_mem' (neg_add_cancel_left g g') (LoopSystem.loopSpace_star_mem hu) (loopsAtVal_mem z))
  map_add' _ _ := loopsAtExt (by simp only [loopsAtVal_mk, map_add, Matrix.mul_add])
  map_smul' _ _ := loopsAtExt (by simp only [loopsAtVal_mk, map_smul, Matrix.mul_smul, RingHom.id_apply])

/-- The inverse of the product: `z ↦ w Σ_k x_k ⊗ x_k^† z` over the chosen basis of `L_{ag}`. -/
def loopProductInv (w : ℝ) : LoopsAt Z L a (g + g') →ₗ[ℂ]
    (LoopsAt Z L a g ⊗[ℂ] LoopsAt Z L a g') ⧸ loopBalance Z L a g g' :=
  (loopBalance Z L a g g').mkQ ∘ₗ ∑ k, (w : ℂ) •
    ((TensorProduct.mk ℂ (LoopsAt Z L a g) (LoopsAt Z L a g') (loopsAtMk (loopBasis_mem a g k))) ∘ₗ
      loopLeftMul Z L a g g' _ (loopBasis_mem a g k))

variable {Z L a g g'}

theorem loopFrame_left {w : ℝ} (hF : FrameLoops Z L w) (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    ∑ k, loopBasis Z L a g k * (loopBasis Z L a g k)ᴴ = ((w : ℂ)⁻¹) • Z.p a :=
  (hF a g hg _ (loopBasis Z L a g) (loopBasis_mem a g) (loopBasis_orthonormal a g) (loopBasis_span a g)).1

theorem loopProductInv_left {w : ℝ} (hw : 0 < w) (hF : FrameLoops Z L w)
    (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    loopProductInv Z L a g g' w ∘ₗ loopProduct Z L a g g' = LinearMap.id := by
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hfr := loopFrame_left (a := a) hF hg
  refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x y => ?_)
  have hb : ∀ k, (loopBasis Z L a g k)ᴴ * loopsAtVal Z L a g x ∈ LoopSystem.loopSpace Z L a 0 := fun k =>
    loop_mul_mem' (neg_add_cancel g) (LoopSystem.loopSpace_star_mem (loopBasis_mem a g k)) (loopsAtVal_mem x)
  have key : ∀ k : Fin (loopBasisCard Z L a g),
      (loopBalance Z L a g g').mkQ (loopsAtMk (loopBasis_mem a g k) ⊗ₜ
        loopLeftMul Z L a g g' _ (loopBasis_mem a g k) (loopTensorMul Z L a g g' (x ⊗ₜ y))) =
      (loopBalance Z L a g g').mkQ (loopRMul (loopsAtMk (loopBasis_mem a g k)) (loopsAtMk (hb k)) ⊗ₜ y) := by
    intro k
    symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.subset_span ⟨loopsAtMk (loopBasis_mem a g k), loopsAtMk (hb k), y, ?_⟩
    congr 2
    refine loopsAtExt ?_
    simp only [loopLeftMul, loopLMul, LinearMap.coe_mk, AddHom.coe_mk, loopsAtVal_mk]
    rw [loopTensorMul_tmul, Matrix.mul_assoc]
  have e1 : (loopProductInv Z L a g g' w ∘ₗ loopProduct Z L a g g' ∘ₗ (loopBalance Z L a g g').mkQ) (x ⊗ₜ y) =
      ∑ k, (w : ℂ) • (loopBalance Z L a g g').mkQ (loopsAtMk (loopBasis_mem a g k) ⊗ₜ
        loopLeftMul Z L a g g' _ (loopBasis_mem a g k) (loopTensorMul Z L a g g' (x ⊗ₜ y))) := by
    simp only [loopProductInv, loopProduct, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
  rw [LinearMap.comp_assoc, e1]
  simp only [key, ← map_smul, ← map_sum, LinearMap.id_comp]
  congr 1
  simp only [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul]
  congr 1
  refine loopsAtExt ?_
  simp only [map_sum, map_smul, loopRMul, loopsAtVal_mk]
  simp only [← Matrix.mul_assoc]
  rw [← Finset.smul_sum, ← Matrix.sum_mul, hfr, Matrix.smul_mul, (loopsAtVal_mem x).2.2.1, smul_smul,
    mul_inv_cancel₀ hw0, one_smul]

theorem loopProduct_right {w : ℝ} (hw : 0 < w) (hF : FrameLoops Z L w)
    (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    loopProduct Z L a g g' ∘ₗ loopProductInv Z L a g g' w = LinearMap.id := by
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hfr := loopFrame_left (a := a) hF hg
  refine LinearMap.ext fun z => loopsAtExt ?_
  simp only [LinearMap.comp_apply, loopProductInv, loopProduct, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.id_apply]
  rw [LinearMap.sum_apply, map_sum, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, TensorProduct.mk_apply, loopTensorMul_tmul,
    loopsAtVal_mk, loopLeftMul, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [← Matrix.mul_assoc]
  rw [← Finset.smul_sum, ← Matrix.sum_mul, hfr, Matrix.smul_mul, (loopsAtVal_mem z).2.2.1, smul_smul,
    mul_inv_cancel₀ hw0, one_smul]

/-- **The product `L_{ag} ⊗_{L_{a0}} L_{ag'} → L_{a,g+g'}` is a bijection** (Lemma 15.64), for a grade `g` with a
nonzero loop at `a`, under the frame law. -/
theorem loopProduct_bijective {w : ℝ} (hw : 0 < w) (hF : FrameLoops Z L w)
    (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) : Function.Bijective (loopProduct Z L a g g') := by
  refine ⟨fun q₁ q₂ h => ?_, fun z => ⟨loopProductInv Z L a g g' w z, ?_⟩⟩
  · have h1 := LinearMap.congr_fun (loopProductInv_left (g' := g') hw hF hg) q₁
    have h2 := LinearMap.congr_fun (loopProductInv_left (g' := g') hw hF hg) q₂
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, h]
  · have h1 := LinearMap.congr_fun (loopProduct_right (g' := g') hw hF hg) z
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h1

/-- **The Gram of the product of the spaces of loops is `g_L = w⁻¹`** (Lemma 15.64): for trace-orthonormal bases
`(x_k)` of `L_{ag}` and `(y_l)` of `L_{ag'}`, `Σ_{k,l} ⟨x_k y_l, z⟩ x_k y_l = g_L z` for every `z ∈ L_{a,g+g'}`. -/
theorem loopProduct_gram {w : ℝ} (hF : FrameLoops Z L w) (hg : LoopSystem.loopSpace Z L a g ≠ ⊥)
    {n m : ℕ} (u : Fin n → Matrix A.ι A.ι ℂ) (hu : ∀ k, u k ∈ LoopSystem.loopSpace Z L a g)
    (hou : ∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0)
    (hsu : Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace Z L a g)
    (v : Fin m → Matrix A.ι A.ι ℂ) (hov : ∀ k l, ((v k)ᴴ * v l).trace = if k = l then 1 else 0)
    (hsv : Submodule.span ℂ (Set.range v) = LoopSystem.loopSpace Z L a g')
    (z : Matrix A.ι A.ι ℂ) (hz : z ∈ LoopSystem.loopSpace Z L a (g + g')) :
    ∑ k, ∑ l, (((u k * v l)ᴴ * z).trace) • (u k * v l) = ((w : ℂ)⁻¹) • z := by
  have hfr := (hF a g hg n u hu hou hsu).1
  have inner : ∀ k, ∑ l, (((u k * v l)ᴴ * z).trace) • (u k * v l) = u k * ((u k)ᴴ * z) := by
    intro k
    have hX : (u k)ᴴ * z ∈ Submodule.span ℂ (Set.range v) :=
      hsv ▸ loop_mul_mem' (neg_add_cancel_left g g') (LoopSystem.loopSpace_star_mem (hu k)) hz
    have e := traceFrameProj_of_orthonormal hov hX
    rw [traceFrameProj_apply] at e
    conv_rhs => rw [← e]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, conjTranspose_mul, Matrix.mul_assoc]
  simp only [inner, ← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, hfr, Matrix.smul_mul, hz.2.2.1]

/-- **`L_{a,-g} L_{ag} = L_{a0}`** (Lemma 15.64): the span of the products of loops of the grades `-g` and `g` at `a`
is `L_{a0}`, for a grade `g` with a nonzero loop at `a`. -/
theorem loopProducts_eq {w : ℝ} (hw : 0 < w) (hF : FrameLoops Z L w) (hg : LoopSystem.loopSpace Z L a g ≠ ⊥) :
    Submodule.span ℂ {M | ∃ x ∈ LoopSystem.loopSpace Z L a (-g), ∃ y ∈ LoopSystem.loopSpace Z L a g, M = x * y} =
      LoopSystem.loopSpace Z L a 0 := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro M ⟨x, hx, y, hy, rfl⟩
    exact loop_mul_mem' (neg_add_cancel g) hx hy
  · intro z hz
    have hg' : LoopSystem.loopSpace Z L a (-g) ≠ ⊥ := by
      intro h
      apply hg
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      have := LoopSystem.loopSpace_star_mem hx
      rw [h] at this
      have h0 := (Submodule.mem_bot ℂ).mp this
      rw [← conjTranspose_conjTranspose x, h0, conjTranspose_zero]
    have hz' : z ∈ LoopSystem.loopSpace Z L a (-g + g) := by rwa [neg_add_cancel]
    obtain ⟨q, hq⟩ := (loopProduct_bijective (g' := g) hw hF hg').2 (loopsAtMk hz')
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have e : loopsAtVal Z L a (-g + g) (loopTensorMul Z L a (-g) g t) = z := by
      have := congrArg (loopsAtVal Z L a (-g + g)) hq
      simpa only [loopProduct, Submodule.liftQ_apply, loopsAtVal_mk] using this
    rw [← e]
    clear e hq
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [loopTensorMul_tmul]
      exact Submodule.subset_span ⟨_, loopsAtVal_mem x, _, loopsAtVal_mem y, rfl⟩
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

end Generic

section AtCut

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "ZC" => centreCutBlocks (FineCut.centreCutCopiesAt c)

/-- **Lemma 15.64, the product of the spaces of loops, at a component of the fine opening** with the numbering of the
centre adjoined: for grades `γ` with a nonzero loop at the summand `i` and every `γ'`, the product
`L_{iγ} ⊗_{L_{i0}} L_{iγ'} → L_{i,γ+γ'}` is a bijection with the Gram `g_L = 1/(|Γ| b)`, and `L_{i,-γ} L_{iγ} = L_{i0}`. -/
theorem loopProduct_at_cut (i : Fin (ZC).r) (γ γ' : (AC).cutAlg.G)
    (hγ : LoopSystem.loopSpace (ZC) (AC).loopAlg i γ ≠ ⊥) :
    Function.Bijective (loopProduct (ZC) (AC).loopAlg i γ γ') ∧
    (∀ {n m : ℕ} (u : Fin n → Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ), (∀ k, u k ∈ LoopSystem.loopSpace (ZC) (AC).loopAlg i γ) →
      (∀ k l, ((u k)ᴴ * u l).trace = if k = l then 1 else 0) →
      Submodule.span ℂ (Set.range u) = LoopSystem.loopSpace (ZC) (AC).loopAlg i γ →
      ∀ (v : Fin m → Matrix (AC).cutAlg.ι (AC).cutAlg.ι ℂ), (∀ k l, ((v k)ᴴ * v l).trace = if k = l then 1 else 0) →
      Submodule.span ℂ (Set.range v) = LoopSystem.loopSpace (ZC) (AC).loopAlg i γ' →
      ∀ z ∈ LoopSystem.loopSpace (ZC) (AC).loopAlg i (γ + γ'),
      ∑ k, ∑ l, (((u k * v l)ᴴ * z).trace) • (u k * v l) =
        ((((c.vacuum.V.dB * (Fintype.card (c.strands.KR.ι × c.strands.KL.ι) : ℝ)) : ℝ) : ℂ)⁻¹) • z) ∧
    Submodule.span ℂ {M | ∃ x ∈ LoopSystem.loopSpace (ZC) (AC).loopAlg i (-γ),
      ∃ y ∈ LoopSystem.loopSpace (ZC) (AC).loopAlg i γ, M = x * y} = LoopSystem.loopSpace (ZC) (AC).loopAlg i 0 := by
  obtain ⟨hw, hF⟩ := loops_frameLaw c
  exact ⟨loopProduct_bijective hw hF hγ,
    fun u hu hou hsu v hov hsv z hz => loopProduct_gram hF hγ u hu hou hsu v hov hsv z hz,
    loopProducts_eq hw hF hγ⟩

end AtCut

end SymPlGH.Paper.Section15Steps
