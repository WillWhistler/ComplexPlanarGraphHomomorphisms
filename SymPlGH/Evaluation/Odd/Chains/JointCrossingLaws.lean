module

public import SymPlGH.Evaluation.Odd.Chains.JointCrossing
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip

/-!
# The laws of the joint crossing (Lemma 15.16)

See the proof of Lemma 15.16 (a unique unitary `K`-bimodule map `C : P Q -> Q P` with `e`-corner
`e F(tau)`, which is a special dagger Frobenius algebra; `tau` is natural for the COPY of `D_L` and of `D_R`, with
both unit flips). For a joint crossing `C` whose restriction to the
corners `A ⊗ B` of a joint corner is the crossing `τ`, every identity of `C` with maps natural through `W` is decided
on the corners (`CrossCut.eq_of_corner`), where it is an identity of `τ`:

* `JointCrossing.natural_slotP`, `natural_slotQ`: maps of one probe natural for its chain through `W`, restricting
  on the corner to maps that pass `τ`, pass `C` (the bimodule property of `C`); `CrossCut.lact_slotP`,
  `lact_slotQ`: central positions pass every crossing;
* `JointCrossing.twistPassage`: if `τ` passes the products and the units of the corners (`Fine.TwistPassage`), then
  `C` passes those of the probes. The products move through the inclusions of the corners, which carry them
  (`CrossCut.mulPass_of_corner`); the unit flips are those of the corner crossing (`τ_unit_A`, `τ_unit_B`) and need
  no hypothesis on `τ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

namespace CrossCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Identities on the corners -/

section Corners

variable {P Q A B : C}

/-- The range projection of a tensor product of isometries onto cuts is the cut of the tensor product. -/
theorem range_tensor (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e) {X₁ Y₁ X₂ Y₂ : C} {j₁ : X₁ ⟶ Y₁} {j₂ : X₂ ⟶ Y₂}
    (h₁ : lact e Y₁ = ract e Y₁) (r₁ : d.adjoint j₁ ≫ j₁ = lact e Y₁) (r₂ : d.adjoint j₂ ≫ j₂ = lact e Y₂) :
    d.adjoint (j₁ ⊗ₘ j₂) ≫ (j₁ ⊗ₘ j₂) = lact e (Y₁ ⊗ Y₂) := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, r₁, r₂, CornerCross.lact_tensorHom e he h₁]

/-- **The restriction of the adjoint**: if `c` restricts to `t` on the corners and commutes with the range
projections, then `c^*` restricts to `t^*`. -/
theorem adjoint_corner {iA : A ⟶ P} {iB : B ⟶ Q} {c : P ⊗ Q ⟶ Q ⊗ P} {t : A ⊗ B ⟶ B ⊗ A}
    (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA)) (hiso : (iB ⊗ₘ iA) ≫ d.adjoint (iB ⊗ₘ iA) = 𝟙 _)
    (hcomm : d.adjoint c ≫ (d.adjoint (iA ⊗ₘ iB) ≫ (iA ⊗ₘ iB)) =
      (d.adjoint (iB ⊗ₘ iA) ≫ (iB ⊗ₘ iA)) ≫ d.adjoint c) :
    (iB ⊗ₘ iA) ≫ d.adjoint c = d.adjoint t ≫ (iA ⊗ₘ iB) := by
  have h1 : d.adjoint c ≫ d.adjoint (iA ⊗ₘ iB) = d.adjoint (iB ⊗ₘ iA) ≫ d.adjoint t := by
    rw [← adjoint_comp', ← adjoint_comp', hc]
  calc (iB ⊗ₘ iA) ≫ d.adjoint c
      = (iB ⊗ₘ iA) ≫ ((d.adjoint (iB ⊗ₘ iA) ≫ (iB ⊗ₘ iA)) ≫ d.adjoint c) := by
        rw [← Category.assoc, ← Category.assoc, hiso, Category.id_comp]
    _ = (iB ⊗ₘ iA) ≫ (d.adjoint c ≫ d.adjoint (iA ⊗ₘ iB)) ≫ (iA ⊗ₘ iB) := by
        rw [← hcomm, Category.assoc]
    _ = (iB ⊗ₘ iA) ≫ (d.adjoint (iB ⊗ₘ iA) ≫ d.adjoint t) ≫ (iA ⊗ₘ iB) := by rw [h1]
    _ = d.adjoint t ≫ (iA ⊗ₘ iB) := by
        rw [Category.assoc, ← Category.assoc (iB ⊗ₘ iA), hiso, Category.id_comp]

/-- **The passage of a product, moved from the corners** (Lemma 15.16): if `c` restricts to `t` on the corners, the
inclusion of `B` carries the products, and `t` passes the product of `B`, then on the corners `A ⊗ (B ⊗ B)` the map
`c` passes the product of `Q`. -/
theorem mulPass_of_corner (mQ : Q ⊗ Q ⟶ Q) (mB : B ⊗ B ⟶ B) (iA : A ⟶ P) (iB : B ⟶ Q) (c : P ⊗ Q ⟶ Q ⊗ P)
    (t : A ⊗ B ⟶ B ⊗ A) (hm : (iB ⊗ₘ iB) ≫ mQ = mB ≫ iB) (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA))
    (ht : (A ◁ mB) ≫ t =
      ((α_ A B B).inv ≫ (t ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ t) ≫ (α_ B B A).inv) ≫ (mB ▷ A)) :
    (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ (P ◁ mQ) ≫ c =
      (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ ((α_ P Q Q).inv ≫ (c ▷ Q) ≫ (α_ Q P Q).hom ≫ (Q ◁ c) ≫ (α_ Q Q P).inv) ≫
        (mQ ▷ P) := by
  have hc' : (iA ▷ B) ≫ (P ◁ iB) ≫ c = t ≫ (iB ▷ A) ≫ (Q ◁ iA) := by
    simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using hc
  have hm' : (iB ▷ B) ≫ (Q ◁ iB) ≫ mQ = mB ≫ iB := by
    simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using hm
  have lhs : (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ (P ◁ mQ) ≫ c = (A ◁ mB) ≫ t ≫ (iB ▷ A) ≫ (Q ◁ iA) := by
    calc (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ (P ◁ mQ) ≫ c
        = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (iA ▷ (B ⊗ B)) ⊗≫ (P ◁ ((iB ▷ B) ≫ (Q ◁ iB) ≫ mQ)) ⊗≫ c := by
          simp only [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (iA ▷ (B ⊗ B)) ⊗≫ (P ◁ (mB ≫ iB)) ⊗≫ c := by rw [hm']
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ ((iA ▷ (B ⊗ B)) ≫ (P ◁ mB)) ⊗≫ (P ◁ iB) ⊗≫ c := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ ((A ◁ mB) ≫ (iA ▷ B)) ⊗≫ (P ◁ iB) ⊗≫ c := by rw [← whisker_exchange]
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (A ◁ mB) ⊗≫ ((iA ▷ B) ≫ (P ◁ iB) ≫ c) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (A ◁ mB) ⊗≫ (t ≫ (iB ▷ A) ≫ (Q ◁ iA)) := by rw [hc']
      _ = (A ◁ mB) ≫ t ≫ (iB ▷ A) ≫ (Q ◁ iA) := by monoidal
  have rhs : (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ ((α_ P Q Q).inv ≫ (c ▷ Q) ≫ (α_ Q P Q).hom ≫ (Q ◁ c) ≫
      (α_ Q Q P).inv) ≫ (mQ ▷ P) =
      (((α_ A B B).inv ≫ (t ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ t) ≫ (α_ B B A).inv) ≫ (mB ▷ A)) ≫
        (iB ▷ A) ≫ (Q ◁ iA) := by
    calc _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (iA ▷ (B ⊗ B)) ⊗≫ ((P ◁ iB) ▷ B) ⊗≫ (((P ⊗ Q) ◁ iB) ≫ (c ▷ Q)) ⊗≫
          (Q ◁ c) ⊗≫ (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by
          simp only [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (iA ▷ (B ⊗ B)) ⊗≫ ((P ◁ iB) ▷ B) ⊗≫ ((c ▷ B) ≫ ((Q ⊗ P) ◁ iB)) ⊗≫
          (Q ◁ c) ⊗≫ (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by rw [whisker_exchange]
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (((iA ▷ B) ≫ (P ◁ iB) ≫ c) ▷ B) ⊗≫ (Q ◁ ((P ◁ iB) ≫ c)) ⊗≫ (mQ ▷ P) ⊗≫
          𝟙 (Q ⊗ P) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ ((t ≫ (iB ▷ A) ≫ (Q ◁ iA)) ▷ B) ⊗≫ (Q ◁ ((P ◁ iB) ≫ c)) ⊗≫
          (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by rw [hc']
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (iB ▷ (A ⊗ B)) ⊗≫ (Q ◁ ((iA ▷ B) ≫ (P ◁ iB) ≫ c)) ⊗≫
          (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (iB ▷ (A ⊗ B)) ⊗≫ (Q ◁ (t ≫ (iB ▷ A) ≫ (Q ◁ iA))) ⊗≫
          (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by rw [hc']
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ ((iB ▷ (A ⊗ B)) ≫ (Q ◁ t)) ⊗≫
          (Q ◁ ((iB ▷ A) ≫ (Q ◁ iA))) ⊗≫ (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ ((B ◁ t) ≫ (iB ▷ (B ⊗ A))) ⊗≫
          (Q ◁ ((iB ▷ A) ≫ (Q ◁ iA))) ⊗≫ (mQ ▷ P) ⊗≫ 𝟙 (Q ⊗ P) := by rw [← whisker_exchange]
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (B ◁ t) ⊗≫ ((iB ▷ B) ▷ A) ⊗≫ ((Q ◁ iB) ▷ A) ⊗≫
          (((Q ⊗ Q) ◁ iA) ≫ (mQ ▷ P)) ⊗≫ 𝟙 (Q ⊗ P) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (B ◁ t) ⊗≫ ((iB ▷ B) ▷ A) ⊗≫ ((Q ◁ iB) ▷ A) ⊗≫
          ((mQ ▷ A) ≫ (Q ◁ iA)) ⊗≫ 𝟙 (Q ⊗ P) := by rw [whisker_exchange]
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (B ◁ t) ⊗≫ (((iB ▷ B) ≫ (Q ◁ iB) ≫ mQ) ▷ A) ⊗≫ (Q ◁ iA) ⊗≫
          𝟙 (Q ⊗ P) := by monoidal
      _ = 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (t ▷ B) ⊗≫ (B ◁ t) ⊗≫ ((mB ≫ iB) ▷ A) ⊗≫ (Q ◁ iA) ⊗≫ 𝟙 (Q ⊗ P) := by
          rw [hm']
      _ = _ := by monoidal
  calc (iA ⊗ₘ (iB ⊗ₘ iB)) ≫ (P ◁ mQ) ≫ c = (A ◁ mB) ≫ t ≫ (iB ▷ A) ≫ (Q ◁ iA) := lhs
    _ = (((α_ A B B).inv ≫ (t ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ t) ≫ (α_ B B A).inv) ≫ (mB ▷ A)) ≫
          (iB ▷ A) ≫ (Q ◁ iA) := by rw [← ht, Category.assoc]
    _ = _ := rhs.symm

/-- **A map of the left factor passing the crossing, moved from the corners**: if `c` restricts to `t` on the
corners and `f` restricts to `g` on the corner `A`, with `(g ⊗ 1) t = t (1 ⊗ g)`, then
`(f ⊗ 1) c = c (1 ⊗ f)` on the corners. -/
theorem slotP_of_corner (iA : A ⟶ P) (iB : B ⟶ Q) (c : P ⊗ Q ⟶ Q ⊗ P) (t : A ⊗ B ⟶ B ⊗ A)
    (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA)) (f : P ⟶ P) (g : A ⟶ A) (hf : iA ≫ f = g ≫ iA)
    (ht : (g ▷ B) ≫ t = t ≫ (B ◁ g)) :
    (iA ⊗ₘ iB) ≫ (f ▷ Q) ≫ c = (iA ⊗ₘ iB) ≫ c ≫ (Q ◁ f) := by
  have e1 : (iA ⊗ₘ iB) ≫ (f ▷ Q) = (g ▷ B) ≫ (iA ⊗ₘ iB) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  have e2 : (iB ⊗ₘ iA) ≫ (Q ◁ f) = (B ◁ g) ≫ (iB ⊗ₘ iA) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  rw [reassoc_of% e1, hc, reassoc_of% ht, ← e2, reassoc_of% hc]

/-- **A map of the right factor passing the crossing, moved from the corners**: if `c` restricts to `t` on the
corners and `f` restricts to `g` on the corner `B`, with `(1 ⊗ g) t = t (g ⊗ 1)`, then `(1 ⊗ f) c = c (f ⊗ 1)` on
the corners. -/
theorem slotQ_of_corner (iA : A ⟶ P) (iB : B ⟶ Q) (c : P ⊗ Q ⟶ Q ⊗ P) (t : A ⊗ B ⟶ B ⊗ A)
    (hc : (iA ⊗ₘ iB) ≫ c = t ≫ (iB ⊗ₘ iA)) (f : Q ⟶ Q) (g : B ⟶ B) (hf : iB ≫ f = g ≫ iB)
    (ht : (A ◁ g) ≫ t = t ≫ (g ▷ A)) :
    (iA ⊗ₘ iB) ≫ (P ◁ f) ≫ c = (iA ⊗ₘ iB) ≫ c ≫ (f ▷ P) := by
  have e1 : (iA ⊗ₘ iB) ≫ (P ◁ f) = (A ◁ g) ≫ (iA ⊗ₘ iB) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  have e2 : (iB ⊗ₘ iA) ≫ (f ▷ P) = (g ▷ A) ≫ (iB ⊗ₘ iA) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
      Category.comp_id, Category.id_comp]
  rw [reassoc_of% e1, hc, reassoc_of% ht, ← e2, reassoc_of% hc]

end Corners

end CrossCut

/-! ### The laws of a joint crossing with the crossing of the corners -/

section Words

open SymPlGH.Decision.Spaces

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}

/-- **Equal restrictions to the range of an isometry onto a cut give equal cut maps.** -/
theorem CrossCut.lact_eq_of_range (z : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read))
    {M N : ReadWords.Words read} {X : BimCat F} (I : X ⟶ Words.real read M)
    (hI : (BimCat.bimMonoidalDagger (F := F)).adjoint I ≫ I = lact z.hom (Words.real read M))
    {f g : M ⟶ N} (h : I ≫ f.hom = I ≫ g.hom) : lact z M ≫ f = lact z M ≫ g := by
  ext
  change lact z.hom (Words.real read M) ≫ f.hom = lact z.hom (Words.real read M) ≫ g.hom
  rw [← hI, Category.assoc, Category.assoc, h]

namespace JointCrossing

variable {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (X : JointCrossing D)
  (J : D.JointCorner) (hX : (J.iA ⊗ₘ J.iB) ≫ X.C.hom = J.τ ≫ (J.iB ⊗ₘ J.iA))

include hX in
/-- The `e`-corner of a joint crossing restricting to `τ` on the corners is the corner crossing. -/
theorem lact_C : lact J.e (D.P.obj ⊗ D.Q.obj) ≫ X.C = J.cross := (J.corner_iff X.C).1 hX

include hX in
/-- **The joint crossing passes the maps of `P`** natural for its chain through `W` whose restrictions to the corner
pass `τ` (Lemma 15.16: `C` is a `K`-bimodule map). -/
theorem natural_slotP {f : D.P.obj ⟶ D.P.obj} (hf : ObjNatural D.R D.R f) {g : J.A.obj ⟶ J.A.obj}
    (hfg : J.iA ≫ f.hom = g ≫ J.iA) (hg : (g ▷ J.B.obj) ≫ J.τ = J.τ ≫ (J.B.obj ◁ g)) :
    (f ▷ D.Q.obj) ≫ X.C = X.C ≫ (D.Q.obj ◁ f) := by
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerRight D.S hf).comp X.natural_W)
    (X.natural_W.comp (ObjNatural.whiskerLeft D.S hf)) ?_
  refine CrossCut.lact_eq_of_range (M := D.P.obj ⊗ D.Q.obj) J.e (J.iA ⊗ₘ J.iB)
    (CornerCross.tensor_range J.e_idem_hom J.e_P_hom J.iA_range J.iB_range) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom]
  exact CrossCut.slotP_of_corner J.iA J.iB X.C.hom J.τ hX f.hom g hfg hg

include hX in
/-- **The joint crossing passes the maps of `Q`** natural for its chain through `W` whose restrictions to the corner
pass `τ` (Lemma 15.16: `C` is a `K`-bimodule map). -/
theorem natural_slotQ {f : D.Q.obj ⟶ D.Q.obj} (hf : ObjNatural D.S D.S f) {g : J.B.obj ⟶ J.B.obj}
    (hfg : J.iB ≫ f.hom = g ≫ J.iB) (hg : (J.A.obj ◁ g) ≫ J.τ = J.τ ≫ (g ▷ J.A.obj)) :
    (D.P.obj ◁ f) ≫ X.C = X.C ≫ (f ▷ D.P.obj) := by
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerLeft D.R hf).comp X.natural_W)
    (X.natural_W.comp (ObjNatural.whiskerRight D.R hf)) ?_
  refine CrossCut.lact_eq_of_range (M := D.P.obj ⊗ D.Q.obj) J.e (J.iA ⊗ₘ J.iB)
    (CornerCross.tensor_range J.e_idem_hom J.e_P_hom J.iA_range J.iB_range) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom]
  exact CrossCut.slotQ_of_corner J.iA J.iB X.C.hom J.τ hX f.hom g hfg hg

include hX in
/-- The adjoint of the joint crossing restricts to `τ^*` on the corners. -/
theorem adjoint_corner :
    (J.iB ⊗ₘ J.iA) ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint X.C.hom =
      (BimCat.bimMonoidalDagger (F := F)).adjoint J.τ ≫ (J.iA ⊗ₘ J.iB) := by
  have hr : (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iA ⊗ₘ J.iB) ≫ (J.iA ⊗ₘ J.iB) =
      lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.Q.obj) :=
    CornerCross.tensor_range J.e_idem_hom J.e_P_hom J.iA_range J.iB_range
  have hr' : (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iB ⊗ₘ J.iA) ≫ (J.iB ⊗ₘ J.iA) =
      lact J.e.hom (Words.real read D.Q.obj ⊗ Words.real read D.P.obj) :=
    CornerCross.tensor_range J.e_idem_hom J.e_Q_hom J.iB_range J.iA_range
  refine CrossCut.adjoint_corner hX (CornerCross.tensor_iso J.iB_iso J.iA_iso) ?_
  rw [hr, hr']
  exact (lact_natural _ _).symm

include hX in
/-- **`C` passes the product of `Q`** (Lemma 15.16), from the passage of the product of the corner `B` through `τ`. -/
theorem natR (hτ : Fine.TwistPassage J.B J.A J.τ) :
    (D.P.obj ◁ D.Q.mul) ≫ X.C = ((α_ D.P.obj D.Q.obj D.Q.obj).inv ≫ (X.C ▷ D.Q.obj) ≫
      (α_ D.Q.obj D.P.obj D.Q.obj).hom ≫ (D.Q.obj ◁ X.C) ≫ (α_ D.Q.obj D.Q.obj D.P.obj).inv) ≫
        (D.Q.mul ▷ D.P.obj) := by
  have hS := (mulNatural_iff _ _).1 D.S_mul
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerLeft D.R hS).comp X.natural_W)
    (((ObjNatural.associator_inv D.R D.S D.S).comp ((ObjNatural.whiskerRight D.S X.natural_W).comp
      ((ObjNatural.associator D.S D.R D.S).comp ((ObjNatural.whiskerLeft D.S X.natural_W).comp
        (ObjNatural.associator_inv D.S D.S D.R))))).comp (ObjNatural.whiskerRight D.R hS)) ?_
  refine CrossCut.lact_eq_of_range (M := D.P.obj ⊗ (D.Q.obj ⊗ D.Q.obj)) J.e (J.iA ⊗ₘ (J.iB ⊗ₘ J.iB))
    (CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_P_hom J.iA_range
      (CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_Q_hom J.iB_range J.iB_range)) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom,
    ReadWords.associator_hom_hom, ReadWords.associator_inv_hom]
  exact CrossCut.mulPass_of_corner D.Q.mul.hom J.B.mul J.iA J.iB X.C.hom J.τ J.iB_mul hX hτ.natR

include hX in
/-- **`C^*` passes the product of `P`** (Lemma 15.16), from the passage of the product of the corner `A` through
`τ^*`. -/
theorem natL' (hτ : Fine.TwistPassage J.B J.A J.τ) :
    (D.Q.obj ◁ D.P.mul) ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C =
      ((α_ D.Q.obj D.P.obj D.P.obj).inv ≫
        ((ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C ▷ D.P.obj) ≫
        (α_ D.P.obj D.Q.obj D.P.obj).hom ≫
        (D.P.obj ◁ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C) ≫
        (α_ D.P.obj D.P.obj D.Q.obj).inv) ≫ (D.P.mul ▷ D.Q.obj) := by
  have hR := (mulNatural_iff _ _).1 D.R_mul
  have hW := X.natural_W.adjoint
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem ((ObjNatural.whiskerLeft D.S hR).comp hW)
    (((ObjNatural.associator_inv D.S D.R D.R).comp ((ObjNatural.whiskerRight D.R hW).comp
      ((ObjNatural.associator D.R D.S D.R).comp ((ObjNatural.whiskerLeft D.R hW).comp
        (ObjNatural.associator_inv D.R D.R D.S))))).comp (ObjNatural.whiskerRight D.S hR)) ?_
  refine CrossCut.lact_eq_of_range (M := D.Q.obj ⊗ (D.P.obj ⊗ D.P.obj)) J.e (J.iB ⊗ₘ (J.iA ⊗ₘ J.iA))
    (CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_Q_hom J.iB_range
      (CrossCut.range_tensor J.e.hom J.e_idem_hom J.e_P_hom J.iA_range J.iA_range)) ?_
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom,
    ReadWords.associator_hom_hom, ReadWords.associator_inv_hom, ReadWords.dagger_adjoint_hom]
  exact CrossCut.mulPass_of_corner D.P.mul.hom J.A.mul J.iB J.iA _ _ J.iA_mul (X.adjoint_corner J hX)
    hτ.natL'

include hX in
/-- **The unit of `Q` flips through `C`** (Lemma 15.16), from the unit flip of the corner
crossing. -/
theorem unitR :
    (D.P.obj ◁ D.Q.unit) ≫ X.C = ((ρ_ D.P.obj).hom ≫ (λ_ D.P.obj).inv) ≫ (D.Q.unit ▷ D.P.obj) := by
  have hS := (unitFlip_iff _ _).1 D.S_unit
  have key : (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) ≫ X.C = (λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj) := by
    refine CrossCut.eq_of_corner J.gram_inverse J.e_idem
      ((ObjNatural.rightUnitor_inv D.R).comp ((ObjNatural.whiskerLeft D.R hS).comp X.natural_W))
      ((ObjNatural.leftUnitor_inv D.R).comp (ObjNatural.whiskerRight D.R hS)) ?_
    have hn := lact_natural J.e ((ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit))
    rw [reassoc_of% hn, X.lact_C J hX, J.cross_unitQ]
  rw [Category.assoc, ← key, Iso.hom_inv_id_assoc]

include hX in
/-- The unit of `P` flips through `C`, from the unit flip of the corner crossing. -/
theorem unitP_flip :
    (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) ≫ X.C = (ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit) := by
  have hR := (unitFlip_iff _ _).1 D.R_unit
  refine CrossCut.eq_of_corner J.gram_inverse J.e_idem
    ((ObjNatural.leftUnitor_inv D.S).comp ((ObjNatural.whiskerRight D.S hR).comp X.natural_W))
    ((ObjNatural.rightUnitor_inv D.S).comp (ObjNatural.whiskerLeft D.S hR)) ?_
  have hn := lact_natural J.e ((λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj))
  rw [reassoc_of% hn, X.lact_C J hX, J.cross_unitP]

include hX in
/-- **The unit of `P` flips through `C^*`** (Lemma 15.16). -/
theorem unitL' :
    (D.Q.obj ◁ D.P.unit) ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C =
      ((ρ_ D.Q.obj).hom ≫ (λ_ D.Q.obj).inv) ≫ (D.P.unit ▷ D.Q.obj) := by
  calc (D.Q.obj ◁ D.P.unit) ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C
      = (ρ_ D.Q.obj).hom ≫ ((ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit)) ≫
          (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (ρ_ D.Q.obj).hom ≫ ((λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) ≫ X.C) ≫
          (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint X.C := by
        rw [X.unitP_flip J hX]
    _ = ((ρ_ D.Q.obj).hom ≫ (λ_ D.Q.obj).inv) ≫ (D.P.unit ▷ D.Q.obj) := by
        simp only [Category.assoc, X.unitary_left, Category.comp_id]

include hX in
/-- **The joint crossing passes the products and the units of the probes** (Lemma 15.16): the passage
laws of the twisted product of the probes, from those of the crossing `τ` of the corners. -/
theorem twistPassage (hτ : Fine.TwistPassage J.B J.A J.τ) : Fine.TwistPassage D.Q D.P X.C where
  unitary := X.unitary_right
  unitary' := X.unitary_left
  natR := X.natR J hX hτ
  natL' := X.natL' J hX hτ
  unitR := X.unitR J hX
  unitL' := X.unitL' J hX

end JointCrossing

/-- **The twist passage of the joint crossing of a joint corner** (Lemma 15.16). -/
theorem ChainData.JointCorner.jointCrossing_twistPassage
    {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)
    (hτ : Fine.TwistPassage J.B J.A J.τ) : Fine.TwistPassage D.Q D.P J.jointCrossing.C :=
  J.jointCrossing.twistPassage J J.crossing_corner hτ

end Words

end SymPlGH.Evaluation.Odd.Chains
