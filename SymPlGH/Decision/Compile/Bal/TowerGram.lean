module

public import SymPlGH.Decision.Compile.Bal.EncReplicate
public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Odd.Chains.CornerCutRecast

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of the encoder of the tested word at a central unit component

See Section 43.

Left multiplication by the projection `p = V Vᴴ` of a corner of the reference is a map of bimodules, natural and
idempotent (`comp_leftP`, `leftP_idem`). On a balanced product it is left multiplication on the first factor; when
`p` acts in the same way on both sides of the first factor, so is the product of the two left multiplications, since
the balanced classes move `p` across the join (`leftP_tensor_leftP`).

At a central unit component `o` of the component of a detector ambient the realized left and right actions of `o`
agree on the realization of every object (`leftP_eq_rightP_tc`), so the realized compression of a whole object is
left multiplication by the projection of the link (`map_cproj_central`). The Gram of the chart of a range of the
corner whose realized projection is left multiplication by the projection is left multiplication by the projection on
the realization of each summand (`towerChart_gram_of_leftP`); for the product `L ⊗ L` the realized projection is the
product of the two compressions, carried by the tensorator (`towerChart_two_gram`). The powers of a unitary
identification of `L` with a realized letter are isometries (`powMap_iso`), and the chart of the realized word is an
isometry, so the Gram of the encoder of the tested word `L L` is the encoder read against left multiplication by the
projection (`towerWordEnc_gram_two`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.RefFrobenius

open Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K)

/-- **The vector of `1` reads left multiplication as the trace.** -/
theorem refOne_leftMat (a : K) :
    ((SymPlGH.Evaluation.Odd.Fine.refOne F)ᴴ * F.leftMat a * SymPlGH.Evaluation.Odd.Fine.refOne F) () () = F.τ a := by
  have hreal : ∀ i, star (F.τ (F.b i)) = F.τ (F.b i) := fun i => by rw [← F.trace_star, F.sa]
  have hrow : ∀ i, (F.leftMat a * SymPlGH.Evaluation.Odd.Fine.refOne F) i () = F.τ (F.b i * a) := by
    intro i
    rw [Matrix.mul_apply]
    have h := F.sum_tau_tau (F.b i * a) 1
    simp only [mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change F.τ (F.b i * (a * F.b j)) * F.τ (F.b j) = _
    rw [← mul_assoc]
  have hsum : ∑ i, F.τ (F.b i) * F.τ (F.b i * a) = F.τ a := by
    have h := F.sum_tau_tau 1 a
    simp only [one_mul] at h
    exact h
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow i, conjTranspose_apply]
  change star (F.τ (F.b i)) * _ = _
  rw [hreal]

/-- **The trace of a nonzero projection is not zero**: it is the squared norm of its coordinates. -/
theorem tau_ne_zero_of_proj {p : K} (hpp : p * p = p) (hps : star p = p) (hp0 : p ≠ 0) : F.τ p ≠ 0 := by
  have hsum : ∑ l, star (F.τ (F.b l * p)) * F.τ (F.b l * p) = F.τ p := by
    have h := F.sum_tau_tau (star p) p
    rw [hps, hpp] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [← F.trace_star, star_mul, F.sa, hps]
  intro h0
  apply hp0
  have hz : ∀ l, F.τ (F.b l * p) = 0 := by
    have hre : ∑ l, Complex.normSq (F.τ (F.b l * p)) = 0 := by
      have e : ((∑ l, Complex.normSq (F.τ (F.b l * p)) : ℝ) : ℂ) = 0 := by
        rw [← h0, ← hsum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Complex.normSq_eq_conj_mul_self]
        rfl
      exact_mod_cast e
    intro l
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp hre l (Finset.mem_univ l)
    exact Complex.normSq_eq_zero.mp hl
  rw [← F.expand p]
  exact Finset.sum_eq_zero fun l _ => by rw [hz l, zero_smul]

end SymPlGH.Evaluation.Odd.Chains.RefFrobenius

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Diagram
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

section BimP

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {F : RefFrobenius A}

/-- **Left multiplication by the projection is natural** for maps of bimodules. -/
theorem comp_leftP {M N : BimCat F} (f : M ⟶ N) :
    f ≫ CornerBim.leftP N hp hV = CornerBim.leftP M hp hV ≫ f :=
  BimHom.ext (leftP_mat_comm (hV := hV) (hp := hp) f)

/-- Left multiplication by the projection is idempotent. -/
theorem leftP_idem (M : BimCat F) :
    CornerBim.leftP M hp hV ≫ CornerBim.leftP M hp hV = CornerBim.leftP M hp hV := by
  apply BimHom.ext
  change M.bim.left (Supported.pA hp) * M.bim.left (Supported.pA hp) = M.bim.left (Supported.pA hp)
  rw [← map_mul, pA_idem hV hp]

/-- **Left multiplication by the projection on both factors of a balanced product** is left multiplication on the
product, when the projection acts in the same way on both sides of the first factor: the balanced classes move it
across the join. -/
theorem leftP_tensor_leftP {M N : BimCat F}
    (hM : mat (CornerBim.leftP M hp hV) = mat (CornerBim.rightP M hp hV)) :
    CornerBim.leftP M hp hV ⊗ₘ CornerBim.leftP N hp hV = CornerBim.leftP (M ⊗ N) hp hV := by
  apply BimHom.ext
  change (bc M N).Eᴴ * (M.bim.left (Supported.pA hp) ⊗ₖ N.bim.left (Supported.pA hp)) * (bc M N).E =
    (bc M N).Eᴴ * (M.bim.left (Supported.pA hp) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) * (bc M N).E
  have hk : M.bim.left (Supported.pA hp) ⊗ₖ N.bim.left (Supported.pA hp) =
      ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.left (Supported.pA hp)) *
        (M.bim.left (Supported.pA hp) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hR : M.bim.right (MulOpposite.op (Supported.pA hp)) = M.bim.left (Supported.pA hp) := hM.symm
  rw [hk, ← Matrix.mul_assoc, ← (bc M N).adj_balanced, hR, Matrix.mul_assoc (bc M N).Eᴴ,
    ← mul_kronecker_mul, Matrix.mul_one, ← map_mul, pA_idem hV hp]

/-- **A product of two left multiplications carried by an isomorphism** is left multiplication by the projection. -/
theorem iso_tensor_leftP {M N : BimCat F} (e : M ⊗ M ≅ N)
    (hM : mat (CornerBim.leftP M hp hV) = mat (CornerBim.rightP M hp hV)) {f : M ⟶ M}
    (hf : f = CornerBim.leftP M hp hV) : e.inv ≫ (f ⊗ₘ f) ≫ e.hom = CornerBim.leftP N hp hV := by
  subst hf
  rw [leftP_tensor_leftP hM, ← comp_leftP e.hom, Iso.inv_hom_id_assoc]

end BimP

section Powers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The powers of an isometry are isometries.** -/
theorem powMap_iso (d : MonoidalDagger C) {Λ : Type} {B : C} (L : Λ → C) (ℓ : Λ) (w : B ⟶ L ℓ)
    (hw : w ≫ d.adjoint w = 𝟙 B) : ∀ n, powMap L ℓ w n ≫ d.adjoint (powMap L ℓ w n) = 𝟙 _
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 _
    rw [d.adjoint_id, Category.comp_id]
  | 1 => hw
  | n + 2 => by
    change (w ⊗ₘ powMap L ℓ w (n + 1)) ≫ d.adjoint (w ⊗ₘ powMap L ℓ w (n + 1)) = 𝟙 _
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom, hw,
      powMap_iso d L ℓ w hw (n + 1), MonoidalCategory.id_tensorHom_id]

variable {d : MonoidalDagger C} {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor d F)

/-- **The realized map of an isometry is an isometry.** -/
theorem mat_map_iso {Y₁ Y₂ : C} (p : Y₁ ⟶ Y₂) (hp : p ≫ d.adjoint p = 𝟙 Y₁) :
    (mat (G.map p))ᴴ ⬝ mat (G.map p) = 1 := by
  rw [← mat_adj, ← G.map_adjoint, ← mat_comp, ← G.map_comp, hp, G.map_id, mat_id]

end Powers

/-- The Gram of an encoder after an isometric chart and an isometric map. -/
theorem gram_enc_step {a b c e f : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    [DecidableEq b] [DecidableEq c] {B : Matrix a b ℂ} {P : Matrix b c ℂ} {T : Matrix c e ℂ} {E : Matrix e f ℂ}
    {Lm : Matrix e e ℂ} (hB : Bᴴ ⬝ B = 1) (hP : Pᴴ ⬝ P = 1) (hT : Tᴴ ⬝ T = Lm) :
    (B ⬝ (P ⬝ T ⬝ E))ᴴ ⬝ (B ⬝ (P ⬝ T ⬝ E)) = Eᴴ ⬝ Lm ⬝ E := by
  calc (B ⬝ (P ⬝ T ⬝ E))ᴴ ⬝ (B ⬝ (P ⬝ T ⬝ E)) = Eᴴ ⬝ (Tᴴ ⬝ (Pᴴ ⬝ (Bᴴ ⬝ B) ⬝ P) ⬝ T) ⬝ E := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one, hP, Matrix.mul_one, hT]

/-- The last step of the Gram of a chart with a left projection. -/
theorem gram_left_step {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {T : Matrix b a ℂ} {X : Matrix b b ℂ} {κ : Matrix c a ℂ} {Y Lb : Matrix c c ℂ} {La : Matrix a a ℂ}
    (h1 : Tᴴ ⬝ X ⬝ T = κᴴ ⬝ Y ⬝ κ) (h0 : X = 1) (hG : Y = Lb) (hL : Lb ⬝ κ = κ ⬝ La) (hκ : κᴴ ⬝ κ = 1) :
    Tᴴ ⬝ T = La := by
  rw [h0, Matrix.mul_one, hG, Matrix.mul_assoc, hL, ← Matrix.mul_assoc, hκ, Matrix.one_mul] at h1
  exact h1

/-- **A left inverse of a flat matrix with a scalar Gram**: its adjoint divided by the scalar. -/
theorem flat_dec_inv {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] {n m : ℕ}
    (eB : γ ≃ Fin n) (eb : β ≃ Fin m) (E : Matrix γ β ℂ) {σ : ℂ} (hσ : σ ≠ 0) (hG : Eᴴ ⬝ E = σ • 1) :
    fmul m n m (matE eb eB (σ⁻¹ • Eᴴ)) (matE eB eb E) = fid m := by
  rw [← matE_mul, Matrix.smul_mul, hG, smul_smul, inv_mul_cancel₀ hσ, one_smul, matE_one]

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  {G : BimFunctor d F} {o : 𝟙_ C ⟶ 𝟙_ C} {r : ℕ} {V : Matrix X (Fin r) ℂ} {hp : V * Vᴴ ∈ A}

/-- **The projection of the link of a nonzero unit projection is not zero.** -/
theorem pA_ne_zero_of_link (hl : CornerLink G o hp) (ho : o ≠ 0) : Supported.pA hp ≠ 0 := by
  intro h0
  apply ho
  apply G.injective
  rw [map_zero]
  have h := hl.link
  rw [h0, map_zero] at h
  have h1 : G.ε.hom ≫ G.map o ≫ G.ε.inv = 0 := BimHom.ext h
  calc G.map o = G.ε.inv ≫ (G.ε.hom ≫ G.map o ≫ G.ε.inv) ≫ G.ε.hom := by simp
    _ = 0 := by rw [h1, Limits.zero_comp, Limits.comp_zero]

end Link

section Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
/-- The left action of `o` on a whole range is its left action on the object. -/
theorem lact_incl_f (Y : NaturalComponent Xs gens) :
    (lact (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) Y)).hom.f = unitLeftAct o Y := by
  rw [lact_f]
  change (λ_ Y).inv ≫ (o ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = _
  rw [MonoidalCategory.tensorHom_id]
  rfl

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
/-- The right action of `o` on a whole range is its right action on the object. -/
theorem ract_incl_f (Y : NaturalComponent Xs gens) :
    (ract (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) Y)).hom.f = unitRightAct o Y := by
  rw [ract_f]
  change (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ o) ≫ (ρ_ Y).hom = _
  rw [MonoidalCategory.id_tensorHom]
  rfl

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
/-- The realized projection of a whole range is the identity. -/
theorem rq_incl (Y : NaturalComponent Xs gens) :
    (towerR G Z Xs gens).rq (incl (tcDagger Xs gens) Y) = 𝟙 _ :=
  (towerR G Z Xs gens).map_id Y

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
include hl in
/-- **At a central unit component the two realized actions of the unit projection agree** on the realization of
every object of the component. -/
theorem leftP_eq_rightP_tc (hc : IsCentralUnit o) (Y : NaturalComponent Xs gens) :
    CornerBim.leftP ((towerR G Z Xs gens).obj Y) hp hV = CornerBim.rightP ((towerR G Z Xs gens).obj Y) hp hV := by
  have h1 := map_lact_f (towerR G Z Xs gens) (hV := hV) hl (incl (tcDagger Xs gens) Y)
  have h2 := map_ract_f (towerR G Z Xs gens) (hV := hV) hl (incl (tcDagger Xs gens) Y)
  rw [lact_incl_f, hc Y, ← ract_incl_f, h2, rq_incl, Category.comp_id, Category.comp_id] at h1
  exact h1.symm

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
include hl in
/-- **At a central unit component the realized compression of a whole object is left multiplication by the
projection of the link.** -/
theorem map_cproj_central (hc : IsCentralUnit o) (Y : NaturalComponent Xs gens) :
    (towerR G Z Xs gens).map (cproj o (incl (tcDagger Xs gens) Y)).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj Y) hp hV := by
  rw [map_cproj_f (towerR G Z Xs gens) (hV := hV) hl, rq_incl, Category.comp_id, Category.comp_id]
  change CornerBim.leftP ((towerR G Z Xs gens).obj Y) hp hV ≫ CornerBim.rightP ((towerR G Z Xs gens).obj Y) hp hV = _
  rw [← leftP_eq_rightP_tc G hl hc Y, leftP_idem]

include hl in
/-- **The realized projection of the compression of a whole object** at a central unit component, read through the
identity of its range of the corner. -/
theorem map_cornerUnder_cmp (hc : IsCentralUnit o) (Y : NaturalComponent Xs gens) :
    (towerR G Z Xs gens).map (cornerUnderHom (𝟙 (incl (Corner.dagger (d := tcDagger Xs gens) (o := o))
        (Pair.cmp o (incl (tcDagger Xs gens) Y))))).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder (incl (Corner.dagger (d := tcDagger Xs gens) (o := o))
        (Pair.cmp o (incl (tcDagger Xs gens) Y)))).obj.X) hp hV :=
  map_cproj_central G hl hc Y

/-- **The Gram of the chart of a range of the corner whose realized projection is left multiplication by the
projection of the link** (Section 44): on the realization of each summand it is left multiplication by the projection.
The projection is read off an endomorphism `f` of the range realized as the identity. -/
theorem towerChart_gram_of_leftP (Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (f : Q ⟶ Q) (hf : mat ((cornerFunctor Fo hl).rmap f) = 1) (i : (towerSum Xs gens o Q).ι)
    (hπ : (towerR G Z Xs gens).map (cornerUnderHom f).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (hB : (tcUnder (cornerUnder Q)).obj.p = 𝟙 _) :
    (towerChart G Fo hl Q i)ᴴ ⬝ towerChart G Fo hl Q i =
      mat (CornerBim.leftP (G.obj ((towerSum Xs gens o Q).X i)) hp hV) := by
  have h1 := (rmap_chart (cornerFunctor Fo hl) f (tcChartT G (cornerUnder Q) i)
      (tcChartT G (cornerUnder Q) i)).trans
    (rmap_chart (towerR G Z Xs gens) (cornerUnderHom f) (envChartT G (tcUnder (cornerUnder Q)) i)
      (envChartT G (tcUnder (cornerUnder Q)) i))
  have hκ := envChartT_iso G (tcUnder (cornerUnder Q)) hB i
  have hL := comm_two_step
    (leftP_mat_comm (hV := hV) (hp := hp) (adj (G.envelope.rι (tcUnder (cornerUnder Q)))))
    (leftP_mat_comm (hV := hV) (hp := hp) (inclOf (G.summ (tcUnder (cornerUnder Q)).obj.X) i))
  exact gram_left_step h1 hf (congrArg mat hπ) hL hκ

omit [Fact (UnitProj (tcDagger Xs gens) o)] in
/-- The range of the envelope under a product of ranges of the component has the product projection. -/
theorem tcUnder_tensor_p (P Q : TargetRanges (tcDagger Xs gens)) :
    (tcUnder (P ⊗ Q)).obj.p = (tcUnder P).obj.p ⊗ₘ (tcUnder Q).obj.p := rfl

/-- The underlying map of the product of two identities of ranges of the corner. -/
theorem cornerUnderHom_id_tensor_f (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) :
    (cornerUnderHom (𝟙 L ⊗ₘ 𝟙 L)).hom.f = (cornerUnderHom (𝟙 L)).hom.f ⊗ₘ (cornerUnderHom (𝟙 L)).hom.f := rfl

/-- **The Gram of the chart of the product `L ⊗ L`** of a range `L` of the corner whose realized projection is left
multiplication by the projection of the link, acting in the same way on both sides: left multiplication by the
projection on the realization of the summand. -/
theorem towerChart_two_gram (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (idxL : (towerSum Xs gens o L).ι)
    (hLπ : (towerR G Z Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV))
    (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _) :
    (towerChart G Fo hl (L ⊗ L) (idxL, idxL))ᴴ ⬝ towerChart G Fo hl (L ⊗ L) (idxL, idxL) =
      mat (CornerBim.leftP (G.obj ((towerSum Xs gens o (L ⊗ L)).X (idxL, idxL))) hp hV) := by
  have hf : mat ((cornerFunctor Fo hl).rmap (𝟙 L ⊗ₘ 𝟙 L)) = 1 :=
    (congrArg (fun g => mat ((cornerFunctor Fo hl).rmap g)) (MonoidalCategory.id_tensorHom_id L L)).trans
      ((congrArg mat ((cornerFunctor Fo hl).ranges.map_id _)).trans (mat_id _))
  have hπ : (towerR G Z Xs gens).map (cornerUnderHom (𝟙 L ⊗ₘ 𝟙 L)).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder (L ⊗ L)).obj.X) hp hV :=
    (congrArg (towerR G Z Xs gens).map (cornerUnderHom_id_tensor_f L)).trans
      (((towerR G Z Xs gens).map_tensor _ _).trans (iso_tensor_leftP _ hLR hLπ))
  have e2 : (tcUnder (cornerUnder L)).obj.p ⊗ₘ (tcUnder (cornerUnder L)).obj.p = 𝟙 _ := by
    rw [hLB, MonoidalCategory.id_tensorHom_id]
  exact towerChart_gram_of_leftP G Fo hl (L ⊗ L) (𝟙 L ⊗ₘ 𝟙 L) hf (idxL, idxL) hπ
    ((tcUnder_tensor_p (cornerUnder L) (cornerUnder L)).trans e2)

section OneLetter

variable (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]

/-- **The Gram of the encoder of the tested word `L L`** (Section 43): for a unitary identification `w` of `L` with a
realized letter, at a range `L` of the corner whose realized projection is left multiplication by the projection of
the link and acts in the same way on both sides, the Gram of the encoder of `L L` in the chart of the realized word
is the encoder of the base realization read against left multiplication by the projection. -/
theorem towerWordEnc_gram_two (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR G Z Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR G Z Xs gens).obj (cornerUnder L).obj.X) hp hV))
    (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _) :
    (towerWordEnc G Fo hl L idxL D w enc z 2)ᴴ ⬝ towerWordEnc G Fo hl L idxL D w enc z 2 =
      (enc (towerWordSum Xs gens o L idxL (.inr iA) 2))ᴴ ⬝
        mat (CornerBim.leftP (G.obj (towerWordSum Xs gens o L idxL (.inr iA) 2)) hp hV) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) 2) :=
  gram_enc_step (bimChart_iso _ _ _ _ _)
    (mat_map_iso (cornerFunctor Fo hl).ranges _ (powMap_iso _ (gl Rm D) (.inr iA) w hw 2))
    (towerChart_two_gram G Fo hl L idxL hLπ hLR hLB)

variable (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y) (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ}
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- The literal size of two copies of a letter with `q` literal coordinates. -/
theorem repSz_two (q c : ℕ) : repSz q 2 c = q * q := by
  simp [repSz]

/-- **The encoding of the letter** read off the encoder of `L` in the chart of the realized letter. -/
def towerWordJ (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) : FM :=
  matE ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
      (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 1)).word)
    (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 1)
    (towerWordEnc G Fo hl L idxL D w enc z 1)

/-- **The decoding of the tested word `L L`**: the adjoint of the encoder of `L L` in the chart of the realized
word, divided by `σ`, in the row-major numbering of two copies of the letter. -/
def towerWordDec (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) (σ : ℂ) : FM :=
  matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 2).trans
      (finCongr (repSz_two q _)))
    ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
      (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 2)).word)
    (σ⁻¹ • (towerWordEnc G Fo hl L idxL D w enc z 2)ᴴ)

/-- **The decoding is a left inverse of the encoding of the tested word** (Rows (T)): for encoders of the base
realization that are monoidal and read the unit of the reference at the unit, and an encoder of `L L` with a scalar
Gram `σ ≠ 0`, the decoding is a left inverse of the encoding `encV` of two copies of the code of the letter. -/
theorem towerWord_dec_inv (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) {σ : ℂ} (hσ : σ ≠ 0)
    (hG : (towerWordEnc G Fo hl L idxL D w enc z 2)ᴴ ⬝ towerWordEnc G Fo hl L idxL D w enc z 2 = σ • 1) :
    fmul (q * q) (fsz (cornerFunctor Fo hl).ranges Rm D hz
        [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) (q * q)
      (towerWordDec G Fo hl L idxL D w eβ e0 e1 enc hz σ)
      (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
        (fun _ => q) [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) = fid (q * q) := by
  have hE := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz 2
  have hsz : szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
      (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 2)).word) =
      fsz (cornerFunctor Fo hl).ranges Rm D hz
        [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] :=
    congrArg (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU)
      (wflatU_bimP_lwA (cornerFunctor Fo hl).ranges Rm D (.inr iA) 2 (by decide))
  refine (fmul_congr' rfl hsz.symm rfl rfl (hE.trans (matE_finCongr
    ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
      (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 2)).word)
    (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 2) (repSz_two q _)
    (towerWordEnc G Fo hl L idxL D w enc z 2)).symm)).trans ?_
  exact flat_dec_inv _ _ _ hσ hG

end OneLetter

end Tower

end SymPlGH.Decision.Compile.Bal
