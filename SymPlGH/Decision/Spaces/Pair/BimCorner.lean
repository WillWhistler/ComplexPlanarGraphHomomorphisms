module

public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Decision.Spaces.Pair.Corner
public import SymPlGH.Evaluation.Odd.Chains.BimRecast

/-!
# The simple-unit corner realized over the corner of the reference

Section 44 (for a path `X : i → j`, `L(X) = D'_i X D_j` over `e_o K`) and Lemma 43.6 (the
pair criterion in the corner of a simple unit). Let `G` realize a monoidal dagger category in the
bimodules over a reference `A` (a star algebra of matrices), and let a self-adjoint idempotent `o` of
the unit be realized as left multiplication by a central projection `p = V Vᴴ` of `A`
(`CornerLink`). The ranges absorbed by `o` are realized by ranges on which `p` acts as the identity
(`supported_of_absorbs`), and these are bimodules over the corner `cornerAlg hV`; with any
normalization of the corner, the corner `Corner d o` is realized in the bimodules over the corner of
the reference (`BimFunctor.corner`): the unit range goes to the regular bimodule of the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents Matrix MulOpposite
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A}
  {F : RefFrobenius A}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

namespace CornerBim

/-- Left multiplication by the projection, a map of bimodules. -/
def leftP (M : BimCat F) (hp : V * Vᴴ ∈ A) (hV : CornerData A V) : M ⟶ M :=
  ⟨M.bim.left (Supported.pA hp), fun a => by
      rw [← map_mul, ← map_mul, central_pA (hV := hV) (hp := hp)],
    fun b => M.bim.commute _ _⟩

/-- Right multiplication by the projection, a map of bimodules. -/
def rightP (M : BimCat F) (hp : V * Vᴴ ∈ A) (hV : CornerData A V) : M ⟶ M :=
  ⟨M.bim.right (op (Supported.pA hp)), fun a => (M.bim.commute _ _).symm, fun b => by
      rw [← map_mul, ← map_mul]
      congr 1
      apply MulOpposite.unop_injective
      simp only [unop_mul, unop_op]
      exact (central_pA (hV := hV) (hp := hp) (unop b)).symm⟩

/-- The right action of the corner projection of the reference is its left action. -/
theorem rightMat_pA (hV : CornerData A V) :
    F.rightMat (op (Supported.pA hp)) = F.leftMat (Supported.pA hp) := by
  ext i j
  change F.τ (F.b i * (F.b j * Supported.pA hp)) = F.τ (F.b i * (Supported.pA hp * F.b j))
  rw [central_pA (hV := hV) (hp := hp)]

/-- A left action intertwining `X` and `Y` intertwines the compressed `X` with `Y`. -/
theorem lam_step {m k d' : Type*} [Fintype m] [Fintype k] [Fintype d'] [DecidableEq d']
    (AL : Matrix m (k × m) ℂ) (E : Matrix (k × m) d' ℂ) (Xm : Matrix (k × m) (k × m) ℂ)
    (Ym : Matrix m m ℂ) (Pm : Matrix (k × m) (k × m) ℂ) (hE : E * Eᴴ = Pm) (hX : Pm * Xm = Xm * Pm)
    (hPE : Pm * E = E) (hA : AL * Xm = Ym * AL) :
    AL * E * (Eᴴ * Xm * E) = Ym * (AL * E) := by
  calc AL * E * (Eᴴ * Xm * E) = AL * (Pm * Xm) * E := by rw [← hE]; simp only [Matrix.mul_assoc]
    _ = AL * Xm * (Pm * E) := by rw [hX]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPE, hA, Matrix.mul_assoc]

/-- Multiplying by the support projection of the unit on the left corresponds under the left unitor
    to the left support projection. -/
theorem leftUnitor_P (M : BimCat F) (Pu : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (hP : mat Pu = F.leftMat (Supported.pA hp)) :
    (Pu ⊗ₘ 𝟙 M) ≫ (λ_ M).hom = (λ_ M).hom ≫ leftP M hp hV := by
  apply BimHom.ext
  change actL M * (bc (𝟙_ (BimCat F)) M).E * ((bc (𝟙_ (BimCat F)) M).Eᴴ *
    (mat Pu ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (bc (𝟙_ (BimCat F)) M).E) =
      M.bim.left (Supported.pA hp) * (actL M * (bc (𝟙_ (BimCat F)) M).E)
  exact lam_step _ _ _ _ _ (bc (𝟙_ (BimCat F)) M).range
    (RefBimodule.balancing_tensor_comm F.toSeparability Pu (𝟙 M)) (bc (𝟙_ (BimCat F)) M).balancing_E
    (by rw [hP]; exact actL_left M (Supported.pA hp))

/-- A right action intertwining `X` and `Y` intertwines the compressed `X` with `Y`. -/
theorem rho_step {m k d' : Type*} [Fintype m] [Fintype k] [Fintype d'] [DecidableEq d']
    (AR : Matrix m (m × k) ℂ) (E : Matrix (m × k) d' ℂ) (Xm : Matrix (m × k) (m × k) ℂ)
    (Ym : Matrix m m ℂ) (Pm : Matrix (m × k) (m × k) ℂ) (hE : E * Eᴴ = Pm) (hX : Pm * Xm = Xm * Pm)
    (hPE : Pm * E = E) (hA : AR * Xm = Ym * AR) :
    AR * E * (Eᴴ * Xm * E) = Ym * (AR * E) := by
  calc AR * E * (Eᴴ * Xm * E) = AR * (Pm * Xm) * E := by rw [← hE]; simp only [Matrix.mul_assoc]
    _ = AR * Xm * (Pm * E) := by rw [hX]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPE, hA, Matrix.mul_assoc]

/-- Multiplying by the support projection of the unit on the right corresponds under the right
    unitor to the right support projection. -/
theorem rightUnitor_P (M : BimCat F) (Pu : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (hP : mat Pu = F.leftMat (Supported.pA hp)) :
    (𝟙 M ⊗ₘ Pu) ≫ (ρ_ M).hom = (ρ_ M).hom ≫ rightP M hp hV := by
  apply BimHom.ext
  change actR M * (bc M (𝟙_ (BimCat F))).E * ((bc M (𝟙_ (BimCat F))).Eᴴ *
    ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat Pu) * (bc M (𝟙_ (BimCat F))).E) =
      M.bim.right (op (Supported.pA hp)) * (actR M * (bc M (𝟙_ (BimCat F))).E)
  exact rho_step _ _ _ _ _ (bc M (𝟙_ (BimCat F))).range
    (RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 M) Pu) (bc M (𝟙_ (BimCat F))).balancing_E
    (by rw [hP, ← rightMat_pA (F := F) hV]; exact actR_right M (op (Supported.pA hp)))

end CornerBim

variable (G : BimFunctor d F) (o : 𝟙_ C ⟶ 𝟙_ C)

/-- **The realized unit projection is left multiplication by the projection of the reference.** -/
structure CornerLink (hp : V * Vᴴ ∈ A) : Prop where
  link : mat (G.ε.hom ≫ G.map o ≫ G.ε.inv) = F.leftMat (Supported.pA hp)

variable {G o}

/-- The left corner projection fixes the range projection of an absorbed range. -/
theorem left_absorbs (hl : CornerLink G o hp) (P : TargetRanges d) (habs : Absorbs d o P) :
    CornerBim.leftP (G.obj P.obj.X) hp hV ≫ G.rq P = G.rq P := by
  have h1 := congrArg G.map habs.1
  rw [G.map_comp, G.map_comp, G.map_tensor, G.map_leftUnitor] at h1
  have h2 : (G.map o ⊗ₘ G.map P.obj.p) ≫ (G.ε.inv ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫
      (λ_ (G.obj P.obj.X)).hom =
      (G.ε.inv ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫ (λ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_id] at h1 ⊢
    exact (cancel_epi _).1 h1
  have hlam := CornerBim.leftUnitor_P (hV := hV) (G.obj P.obj.X) _ hl.link
  apply (cancel_epi (λ_ (G.obj P.obj.X)).hom).1
  calc (λ_ (G.obj P.obj.X)).hom ≫ CornerBim.leftP (G.obj P.obj.X) hp hV ≫ G.map P.obj.p
      = ((G.ε.hom ≫ G.map o ≫ G.ε.inv) ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫ (λ_ (G.obj P.obj.X)).hom ≫
          G.map P.obj.p := by rw [← Category.assoc, ← hlam, Category.assoc]
    _ = ((G.ε.hom ≫ G.map o ≫ G.ε.inv) ⊗ₘ G.map P.obj.p) ≫ (λ_ (G.obj P.obj.X)).hom := by
        rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.id_tensorHom,
          ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    _ = (G.ε.hom ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫ (G.map o ⊗ₘ G.map P.obj.p) ≫
          (G.ε.inv ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫ (λ_ (G.obj P.obj.X)).hom := by
        simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    _ = (G.ε.hom ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫ (G.ε.inv ⊗ₘ 𝟙 (G.obj P.obj.X)) ≫
          (λ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by rw [h2]
    _ = (λ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by
        simp only [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id,
          id_tensorHom_id, Category.id_comp]

/-- The right corner projection fixes the range projection of an absorbed range. -/
theorem right_absorbs (hl : CornerLink G o hp) (P : TargetRanges d) (habs : Absorbs d o P) :
    CornerBim.rightP (G.obj P.obj.X) hp hV ≫ G.rq P = G.rq P := by
  have h1 := congrArg G.map habs.2
  rw [G.map_comp, G.map_comp, G.map_tensor, G.map_rightUnitor] at h1
  have h2 : (G.map P.obj.p ⊗ₘ G.map o) ≫ (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.inv) ≫
      (ρ_ (G.obj P.obj.X)).hom =
      (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.inv) ≫ (ρ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.id_tensorHom] at h1 ⊢
    exact (cancel_epi _).1 h1
  have hrho := CornerBim.rightUnitor_P (hV := hV) (G.obj P.obj.X) _ hl.link
  apply (cancel_epi (ρ_ (G.obj P.obj.X)).hom).1
  calc (ρ_ (G.obj P.obj.X)).hom ≫ CornerBim.rightP (G.obj P.obj.X) hp hV ≫ G.map P.obj.p
      = (𝟙 (G.obj P.obj.X) ⊗ₘ (G.ε.hom ≫ G.map o ≫ G.ε.inv)) ≫ (ρ_ (G.obj P.obj.X)).hom ≫
          G.map P.obj.p := by rw [← Category.assoc, ← hrho, Category.assoc]
    _ = (G.map P.obj.p ⊗ₘ (G.ε.hom ≫ G.map o ≫ G.ε.inv)) ≫ (ρ_ (G.obj P.obj.X)).hom := by
        rw [← MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.tensorHom_id,
          ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    _ = (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.hom) ≫ (G.map P.obj.p ⊗ₘ G.map o) ≫
          (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.inv) ≫ (ρ_ (G.obj P.obj.X)).hom := by
        simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    _ = (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.hom) ≫ (𝟙 (G.obj P.obj.X) ⊗ₘ G.ε.inv) ≫
          (ρ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by rw [h2]
    _ = (ρ_ (G.obj P.obj.X)).hom ≫ G.map P.obj.p := by
        simp only [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.comp_id,
          id_tensorHom_id, Category.id_comp]

include hV in
/-- **The ranges absorbed by `o` are supported on the projection.** -/
theorem supported_of_absorbs (hl : CornerLink G o hp) (P : TargetRanges d) (habs : Absorbs d o P) :
    Supported hp (G.robj P).bim where
  left_p := by
    have h := congrArg BimHom.mat (left_absorbs (hV := hV) hl P habs)
    change mat (G.rq P) * (G.obj P.obj.X).bim.left (Supported.pA hp) = mat (G.rq P) at h
    rw [(G.rq P).left_comm] at h
    change rc (G.rq P) ((G.obj P.obj.X).bim.left (Supported.pA hp)) = 1
    unfold rc
    rw [← range_q_v (G.rq P) (G.rq_idem P) (G.rq_sa P), ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (mat (G.rq P)), h, Matrix.mul_assoc, range_q_v _ (G.rq_idem P) (G.rq_sa P),
      (range_spec _ (G.rq_idem P) (G.rq_sa P)).1]
  right_p := by
    have h := congrArg BimHom.mat (right_absorbs (hV := hV) hl P habs)
    change mat (G.rq P) * (G.obj P.obj.X).bim.right (op (Supported.pA hp)) = mat (G.rq P) at h
    rw [(G.rq P).right_comm] at h
    change rc (G.rq P) ((G.obj P.obj.X).bim.right (op (Supported.pA hp))) = 1
    unfold rc
    rw [← range_q_v (G.rq P) (G.rq_idem P) (G.rq_sa P), ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (mat (G.rq P)), h, Matrix.mul_assoc, range_q_v _ (G.rq_idem P) (G.rq_sa P),
      (range_spec _ (G.rq_idem P) (G.rq_sa P)).1]

section CoreCorner

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- The corner left unitor rearranges through the corner unit. -/
theorem corner_left_core {T Z Iu Yx Ur Yr : D} (ιT : T ⟶ Z) (m : Iu ⊗ Yx ≅ Z) (go : Iu ⟶ Iu)
    (gp : Yx ⟶ Yx) (e : Iu ⟶ 𝟙_ D) (j : Yx ⟶ Yr) (aU : Iu ⟶ Ur) (iU : Ur ⟶ Iu)
    (hU : aU ≫ iU = go) (hj : gp ≫ j = j) :
    ιT ≫ ((m.inv ≫ (go ⊗ₘ gp) ≫ m.hom) ≫ m.inv ≫ (e ▷ Yx) ≫ (λ_ Yx).hom) ≫ j =
      (ιT ≫ m.inv ≫ (aU ⊗ₘ j)) ≫ ((iU ≫ e) ▷ Yr) ≫ (λ_ Yr).hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [rng_left_core (go ≫ e) gp j hj, ← Category.assoc aU, hU]

/-- The corner right unitor rearranges through the corner unit. -/
theorem corner_right_core {T Z Iu Yx Ur Yr : D} (ιT : T ⟶ Z) (m : Yx ⊗ Iu ≅ Z) (go : Iu ⟶ Iu)
    (gp : Yx ⟶ Yx) (e : Iu ⟶ 𝟙_ D) (j : Yx ⟶ Yr) (aU : Iu ⟶ Ur) (iU : Ur ⟶ Iu)
    (hU : aU ≫ iU = go) (hj : gp ≫ j = j) :
    ιT ≫ ((m.inv ≫ (gp ⊗ₘ go) ≫ m.hom) ≫ m.inv ≫ (Yx ◁ e) ≫ (ρ_ Yx).hom) ≫ j =
      (ιT ≫ m.inv ≫ (j ⊗ₘ aU)) ≫ (Yr ◁ (iU ≫ e)) ≫ (ρ_ Yr).hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [rng_right_core (go ≫ e) gp j hj, ← Category.assoc aU, hU]

end CoreCorner

namespace CornerBim

variable {Fo : RefFrobenius (cornerAlg hV)}

/-- An isomorphism of supported bimodules as an isomorphism over the corner. -/
def recastIso {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) (e : M ≅ N) :
    recastObj Fo M hM ≅ recastObj Fo N hN where
  hom := recastHom hM hN e.hom
  inv := recastHom hN hM e.inv
  hom_inv_id := by rw [← recastHom_comp, e.hom_inv_id, recastHom_id]
  inv_hom_id := by rw [← recastHom_comp, e.inv_hom_id, recastHom_id]

/-- An isometry followed by a unitary inverse is an isometry. -/
theorem iso_comp_adj {M N R : BimCat F} (ι : R ⟶ M) (e : N ≅ M) (hι : ι ≫ adj ι = 𝟙 R)
    (he : adj e.hom = e.inv) : (ι ≫ e.inv) ≫ adj (ι ≫ e.inv) = 𝟙 R := by
  rw [BimWordRealization.adj_comp, show adj e.inv = e.hom by rw [← he, BimWordRealization.adj_adj],
    Category.assoc, Iso.inv_hom_id_assoc, hι]

/-- The range projection of an isometry followed by a unitary inverse is the conjugated range
    projection. -/
theorem adj_comp_iso {M N R : BimCat F} (ι : R ⟶ M) (e : N ≅ M) (he : adj e.hom = e.inv) :
    adj (ι ≫ e.inv) ≫ (ι ≫ e.inv) = e.hom ≫ (adj ι ≫ ι) ≫ e.inv := by
  rw [BimWordRealization.adj_comp, show adj e.inv = e.hom by rw [← he, BimWordRealization.adj_adj]]
  simp only [Category.assoc]

/-- The recast tensor isomorphism is unitary. -/
theorem recastTensor_unitary {M N : BimCat F} (hM : Supported hp M.bim) (hN : Supported hp N.bim) :
    adj (recastTensor (Fo := Fo) hM hN).hom = (recastTensor hM hN).inv :=
  BimHom.ext (by
    change ((bc M N).Eᴴ * ((bc (recastObj Fo M hM) (recastObj Fo N hN)).E :
      Matrix (M.bim.ι × N.bim.ι) _ ℂ))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose]; rfl)

end CornerBim

section CornerFunctor

variable [ho : Fact (UnitProj d o)]

attribute [local instance] Corner.monoidal

variable (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink G o hp)

include hV hl in
/-- The realized ranges of the corner are supported. -/
theorem csupp (Y : Corner d o) : Supported hp (G.robj Y.obj).bim :=
  supported_of_absorbs (hV := hV) hl Y.obj Y.property

/-- The isometry of the realized unit range onto the multiples of the projection. -/
def cu : G.robj (unitObj ho.out) ⟶ 𝟙_ (BimCat F) := G.rι (unitObj ho.out) ≫ G.ε.inv

/-- The corner unit matrix is an isometry. -/
theorem cu_iso : (mat (cu (G := G) (o := o)))ᴴ * mat (cu (G := G) (o := o)) = 1 := by
  have h : cu (G := G) (o := o) ≫ adj (cu (G := G) (o := o)) = 𝟙 _ :=
    CornerBim.iso_comp_adj _ G.ε (G.rι_iso _) G.ε_unitary
  exact congrArg BimHom.mat h

include hl in
/-- The range projection of the corner unit matrix is the left action of the corner projection. -/
theorem cu_range : mat (cu (G := G) (o := o)) * (mat (cu (G := G) (o := o)))ᴴ =
    F.leftMat (Supported.pA hp) := by
  have h : adj (cu (G := G) (o := o)) ≫ cu (G := G) (o := o) = G.ε.hom ≫ G.map o ≫ G.ε.inv :=
    (CornerBim.adj_comp_iso _ G.ε G.ε_unitary).trans
      (congrArg (fun k : G.obj (𝟙_ C) ⟶ G.obj (𝟙_ C) => G.ε.hom ≫ k ≫ G.ε.inv)
        (G.rι_range (unitObj ho.out)))
  rw [← hl.link, ← h]
  rfl

/-- The underlying map of the left unitor of the corner is the unit projection tensored with the
    range projection, then the left unitor. -/
theorem cornerLeft_f (Y : Corner d o) :
    (λ_ Y).hom.hom.hom.f = (o ⊗ₘ Y.obj.obj.p) ≫ (λ_ Y.obj.obj.X).hom := rfl

/-- The underlying map of the right unitor of the corner is the range projection tensored with the
    unit projection, then the right unitor. -/
theorem cornerRight_f (Y : Corner d o) :
    (ρ_ Y).hom.hom.hom.f = (Y.obj.obj.p ⊗ₘ o) ≫ (ρ_ Y.obj.obj.X).hom := rfl

/-- The realized range of the corner left unitor is the tensorator, the corner unit and the left
    unitor. -/
theorem rmap_cornerLeft (Y : Corner d o) :
    G.rmap (λ_ Y).hom.hom = (G.rμ (unitObj ho.out) Y.obj).inv ≫ (cu ▷ G.robj Y.obj) ≫
      (λ_ (G.robj Y.obj)).hom := by
  simp only [BimFunctor.rmap, cornerLeft_f, BimFunctor.rμ, cu]
  erw [G.map_comp, G.map_tensor, G.map_leftUnitor]
  exact corner_left_core _ _ _ _ _ _ _ _ (G.rι_range (unitObj ho.out)) (G.rq_rιadj Y.obj)

/-- The realized range of the corner right unitor is the tensorator, the corner unit and the right
    unitor. -/
theorem rmap_cornerRight (Y : Corner d o) :
    G.rmap (ρ_ Y).hom.hom = (G.rμ Y.obj (unitObj ho.out)).inv ≫ (G.robj Y.obj ◁ cu) ≫
      (ρ_ (G.robj Y.obj)).hom := by
  simp only [BimFunctor.rmap, cornerRight_f, BimFunctor.rμ, cu]
  erw [G.map_comp, G.map_tensor, G.map_rightUnitor]
  exact corner_right_core _ _ _ _ _ _ _ _ (G.rι_range (unitObj ho.out)) (G.rq_rιadj Y.obj)

/-- **The corner realized over the corner of the reference.** -/
def cornerFunctor : BimFunctor (Corner.dagger (d := d) (o := o)) Fo where
  obj Y := recastObj Fo (G.robj Y.obj) (csupp (hV := hV) hl Y)
  map {Y Z} :=
    { toFun := fun f => recastHom (csupp (hV := hV) hl Y) (csupp (hV := hV) hl Z) (G.rmap f.hom)
      map_add' := fun f g => by
        apply BimHom.ext
        have h := congrArg BimHom.mat (G.ranges.map.map_add f.hom g.hom)
        exact h
      map_smul' := fun c f => by
        apply BimHom.ext
        have h := congrArg BimHom.mat (G.ranges.map.map_smul c f.hom)
        exact h }
  injective {Y Z} f g h := by
    apply ObjectProperty.hom_ext
    apply G.ranges.injective
    apply BimHom.ext
    have h' := congrArg BimHom.mat h
    exact h'
  map_id Y := by
    change recastHom _ _ (G.ranges.map (𝟙 Y.obj)) = _
    rw [G.ranges.map_id]; rfl
  map_comp f g := by
    change recastHom _ _ (G.ranges.map (f.hom ≫ g.hom)) = _
    rw [G.ranges.map_comp]; rfl
  map_adjoint f := by
    change recastHom _ _ (G.ranges.map ((DaggerKaroubi.monoidalDagger d).adjoint f.hom)) = _
    rw [G.ranges.map_adjoint]; rfl
  μ Y Z := BimCat.recastTensor (csupp (hV := hV) hl Y) (csupp (hV := hV) hl Z) ≪≫
    CornerBim.recastIso (BimCat.tensor_supported (csupp (hV := hV) hl Y) (csupp (hV := hV) hl Z)) (csupp (hV := hV) hl (Y ⊗ Z))
      (G.rμ Y.obj Z.obj)
  μ_unitary Y Z := by
    simp only [Iso.trans_hom, Iso.trans_inv, CornerBim.recastIso]
    rw [BimWordRealization.adj_comp, ← recastHom_adj, CornerBim.recastTensor_unitary]
    congr 1
    exact congrArg (recastHom _ _) (G.ranges.μ_unitary Y.obj Z.obj)
  ε := recastUnit (csupp (hV := hV) hl (𝟙_ (Corner d o))) cu cu_iso (cu_range hl)
  ε_unitary := BimWordRealization.adj_adj _
  map_tensor f g := by
    change recastHom _ _ (G.ranges.map (f.hom ⊗ₘ g.hom)) = _
    rw [G.ranges.map_tensor]
    change recastHom _ _ ((G.rμ _ _).inv ≫ BimCat.tensorHom (G.rmap f.hom) (G.rmap g.hom) ≫
      (G.rμ _ _).hom) = _
    rw [recastHom_comp (hV := hV) _ (BimCat.tensor_supported (csupp (hV := hV) hl _) (csupp (hV := hV) hl _)),
      recastHom_comp (hV := hV) _ (BimCat.tensor_supported (csupp (hV := hV) hl _) (csupp (hV := hV) hl _)),
      BimCat.recastTensor_natural (hV := hV) (csupp (hV := hV) hl _) (csupp (hV := hV) hl _) (csupp (hV := hV) hl _) (csupp (hV := hV) hl _)]
    simp only [Iso.trans_hom, Iso.trans_inv, CornerBim.recastIso, Category.assoc]
    rfl
  map_associator Y Z W := by
    have sY := csupp (hV := hV) hl Y
    have sZ := csupp (hV := hV) hl Z
    have sW := csupp (hV := hV) hl W
    have sYZ := csupp (hV := hV) hl (Y ⊗ Z)
    have sZW := csupp (hV := hV) hl (Z ⊗ W)
    change recastHom _ _ (G.ranges.map (α_ Y.obj Z.obj W.obj).hom) = _
    rw [G.ranges.map_associator]
    change recastHom _ _ ((G.rμ (Y.obj ⊗ Z.obj) W.obj).inv ≫
      BimCat.tensorHom (G.rμ Y.obj Z.obj).inv (𝟙 (G.robj W.obj)) ≫
      (α_ (G.robj Y.obj) (G.robj Z.obj) (G.robj W.obj)).hom ≫
      BimCat.tensorHom (𝟙 (G.robj Y.obj)) (G.rμ Z.obj W.obj).hom ≫ (G.rμ Y.obj (Z.obj ⊗ W.obj)).hom) = _
    rw [recastHom_comp (hV := hV) _ (BimCat.tensor_supported sYZ sW),
      recastHom_comp (hV := hV) _ (BimCat.tensor_supported (BimCat.tensor_supported sY sZ) sW),
      recastHom_comp (hV := hV) _ (BimCat.tensor_supported sY (BimCat.tensor_supported sZ sW)),
      recastHom_comp (hV := hV) _ (BimCat.tensor_supported sY sZW),
      BimCat.recastTensor_natural (hV := hV) sYZ sW (BimCat.tensor_supported sY sZ) sW,
      BimCat.recastTensor_assoc (hV := hV) sY sZ sW,
      BimCat.recastTensor_natural (hV := hV) sY (BimCat.tensor_supported sZ sW) sY sZW]
    simp only [Iso.trans_hom, Iso.trans_inv, CornerBim.recastIso, Category.assoc, Iso.hom_inv_id_assoc,
      recastHom_id, ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rfl
  map_leftUnitor Y := by
    change recastHom _ _ (G.rmap (λ_ Y).hom.hom) = _
    rw [rmap_cornerLeft, recastHom_comp (hV := hV) _ (BimCat.tensor_supported
      (csupp (hV := hV) hl (𝟙_ (Corner d o))) (csupp (hV := hV) hl Y)), recast_leftUnitor (hV := hV)]
    simp only [Iso.trans_inv, CornerBim.recastIso, Category.assoc]
    rfl
  map_rightUnitor Y := by
    change recastHom _ _ (G.rmap (ρ_ Y).hom.hom) = _
    rw [rmap_cornerRight, recastHom_comp (hV := hV) _ (BimCat.tensor_supported (csupp (hV := hV) hl Y)
      (csupp (hV := hV) hl (𝟙_ (Corner d o)))), recast_rightUnitor (hV := hV)]
    simp only [Iso.trans_inv, CornerBim.recastIso, Category.assoc]
    rfl

end CornerFunctor

end SymPlGH.Decision.Spaces.Pair
