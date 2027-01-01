module

public import SymPlGH.Evaluation.Odd.Chains.TensorActCable
public import SymPlGH.Evaluation.Odd.Chains.HostActionSplit
public import SymPlGH.Evaluation.Odd.Fine.CutCornerBraided

/-!
# The native twist exchanges the nested turned actions of two strands (Section 15 and Lemma 15.17)

Section 15 (each block passes the letter by its half-passage, then acts on the right by its
`C`-action), Section 15 (the twisted host of the two vacua; its passage is the cable of the strands),
Lemma 15.16 (the braid identity of the strands), Lemma 15.17.

For two strands `A_t`, `A_f` passing a letter `L` and acting on it from the right, with a twist `κ : A_f A_t → A_t A_f`:

* `act_pair_of_cap'`: two right actions through the cap after any map `σ` into `A_f ⊗ A_t` are one action of the
  product of the charts after `σ`;
* `capAct_exchange`: **the twist exchanges two right actions through the cap** when it exchanges the products of the
  charts: `(c_f ⊗ c_t) m = κ (c_t ⊗ c_f) m`;
* `StrandPassages.nativeTwist_cable`: the native twist carries the cable of the strands in one order to the cable in
  the other order (`StrandPassages.nativeTwist_flips`, written out);
* `tensorAct_twist_of_cable`: **the twist exchanges the nested turned actions** (`BlockActCommute`), from the
  successive passages, the half squares of the passages at the actions, the exchange of the cables by `κ`, the
  passage of `A_t` through `A_f` as a right inverse of `κ`, and the exchange of the right actions by `κ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Cap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Two right actions through the cap after a map `σ` are one action of the product of the charts after `σ`**:
`act_pair_of_cap` for a map `σ` from any object. -/
theorem act_pair_of_cap' {W Wv Af At Z : C} (σ : Z ⟶ Af ⊗ At) (cf : Af ⟶ W ⊗ Wv) (ct : At ⟶ W ⊗ Wv)
    (ev : Wv ⊗ W ⟶ 𝟙_ C) :
    ((Wv ⊗ 𝟙_ C) ◁ σ) ≫ (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫
        ((((ρ_ Wv).hom ▷ Af) ≫ ((Wv ◁ cf) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv) ▷ At) ≫
        (((ρ_ Wv).hom ▷ At) ≫ ((Wv ◁ ct) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv) =
      ((ρ_ Wv).hom ▷ Z) ≫
        (Wv ◁ (σ ≫ (cf ⊗ₘ ct) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫
          (W ◁ (λ_ Wv).hom)))) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ (ρ_ Wv).inv := by
  have hm := rightActEv_mul ev
  set f : Wv ⊗ (W ⊗ Wv) ⟶ Wv := (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom with hf
  set m : (W ⊗ Wv) ⊗ (W ⊗ Wv) ⟶ W ⊗ Wv :=
    (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) with hmdef
  have hx : (Wv ◁ ((W ⊗ Wv) ◁ ct)) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫ (f ▷ (W ⊗ Wv)) =
      (α_ Wv (W ⊗ Wv) At).inv ≫ (f ▷ At) ≫ (Wv ◁ ct) := by
    rw [associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange]
  calc _ = ((Wv ⊗ 𝟙_ C) ◁ σ) ≫ (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫ ((((ρ_ Wv).hom ▷ Af) ≫ (Wv ◁ cf) ≫ f) ▷ At) ≫
          (Wv ◁ ct) ≫ f ≫ (ρ_ Wv).inv := by
        simp only [hf]
        monoidal
    _ = ((ρ_ Wv).hom ▷ Z) ≫ (Wv ◁ σ) ≫ (Wv ◁ (cf ▷ At)) ≫
          ((Wv ◁ ((W ⊗ Wv) ◁ ct)) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫ (f ▷ (W ⊗ Wv))) ≫ f ≫ (ρ_ Wv).inv := by
        rw [hx]
        monoidal
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← reassoc_of% hm]

/-- **The twist exchanges two right actions through the cap** (Lemma 15.17): when the twist `κ` exchanges the products
of the charts, `(c_f ⊗ c_t) m = κ (c_t ⊗ c_f) m`, acting by `c_f` and then by `c_t` is acting through `κ` by `c_t` and
then by `c_f`. -/
theorem capAct_exchange {W Wv Af At : C} (κ : Af ⊗ At ⟶ At ⊗ Af) (cf : Af ⟶ W ⊗ Wv) (ct : At ⟶ W ⊗ Wv)
    (ev : Wv ⊗ W ⟶ 𝟙_ C) (actF : (Wv ⊗ 𝟙_ C) ⊗ Af ⟶ Wv ⊗ 𝟙_ C) (actT : (Wv ⊗ 𝟙_ C) ⊗ At ⟶ Wv ⊗ 𝟙_ C)
    (hF : actF = ((ρ_ Wv).hom ▷ Af) ≫ ((Wv ◁ cf) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv)
    (hT : actT = ((ρ_ Wv).hom ▷ At) ≫ ((Wv ◁ ct) ≫ ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom)) ≫ (ρ_ Wv).inv)
    (hc : (cf ⊗ₘ ct) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom)) =
      κ ≫ (ct ⊗ₘ cf) ≫ ((α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫ (W ◁ (ev ▷ Wv)) ≫
        (W ◁ (λ_ Wv).hom))) :
    (α_ (Wv ⊗ 𝟙_ C) Af At).inv ≫ (actF ▷ At) ≫ actT =
      ((Wv ⊗ 𝟙_ C) ◁ κ) ≫ (α_ (Wv ⊗ 𝟙_ C) At Af).inv ≫ (actT ▷ Af) ≫ actF := by
  subst hF hT
  have h1 := act_pair_of_cap' (𝟙 (Af ⊗ At)) cf ct ev
  have h2 := act_pair_of_cap' κ ct cf ev
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at h1
  rw [h1, h2, hc]

end Cap

section Twist

open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The native twist carries the cable of the strands in one order to the cable in the other order**
(`StrandPassages.nativeTwist_flips`, written out). -/
theorem StrandPassages.nativeTwist_cable {d : MonoidalDagger C} {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)
    (braid : ∀ p p' (T : C), (S.X p).Natural (S.pass p' T)) (T : C) :
    (S.nativeTwist ▷ T) ≫ ((α_ (A true).obj (A false).obj T).hom ≫ ((A true).obj ◁ S.pass false T) ≫
      (α_ (A true).obj T (A false).obj).inv ≫ (S.pass true T ▷ (A false).obj) ≫
      (α_ T (A true).obj (A false).obj).hom) =
    ((α_ (A false).obj (A true).obj T).hom ≫ ((A false).obj ◁ S.pass true T) ≫
      (α_ (A false).obj T (A true).obj).inv ≫ (S.pass false T ▷ (A true).obj) ≫
      (α_ T (A false).obj (A true).obj).hom) ≫ (T ◁ S.nativeTwist) :=
  S.nativeTwist_flips braid T

/-- **The twist exchanges the nested turned actions of two strands** (Section 15 and Lemma 15.17): with the
successive passages of `A_t` through `L ⊗ A_f` and of `A_f` through `L ⊗ A_t` (the latter through `κ`), the half
squares of the passages at the right actions, the exchange of the cables of the strands through `L` by `κ`, the
passage of `A_t` through `A_f` a right inverse of `κ`, and the exchange of the right actions by `κ`. -/
theorem tensorAct_twist_of_cable {At Af L : C} (PtL : At ⊗ L ⟶ L ⊗ At) (PfL : Af ⊗ L ⟶ L ⊗ Af)
    (PtLf : At ⊗ (L ⊗ Af) ⟶ (L ⊗ Af) ⊗ At) (PfLt : Af ⊗ (L ⊗ At) ⟶ (L ⊗ At) ⊗ Af)
    (Ptf : At ⊗ Af ⟶ Af ⊗ At) (κ : Af ⊗ At ⟶ At ⊗ Af) (actT : L ⊗ At ⟶ L) (actF : L ⊗ Af ⟶ L)
    (htenT : PtLf = (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom ≫ (L ◁ Ptf) ≫ (α_ L Af At).inv)
    (hsqT : (At ◁ actF) ≫ PtL = PtLf ≫ (actF ▷ At))
    (htenF : PfLt = (α_ Af L At).inv ≫ (PfL ▷ At) ≫ (α_ L Af At).hom ≫ (L ◁ κ) ≫ (α_ L At Af).inv)
    (hsqF : (Af ◁ actT) ≫ PfL = PfLt ≫ (actT ▷ Af))
    (hflip : (κ ▷ L) ≫ ((α_ At Af L).hom ≫ (At ◁ PfL) ≫ (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom) =
      ((α_ Af At L).hom ≫ (Af ◁ PtL) ≫ (α_ Af L At).inv ≫ (PfL ▷ At) ≫ (α_ L Af At).hom) ≫ (L ◁ κ))
    (hκ : κ ≫ Ptf = 𝟙 _)
    (hact : (α_ L Af At).inv ≫ (actF ▷ At) ≫ actT = (L ◁ κ) ≫ (α_ L At Af).inv ≫ (actT ▷ Af) ≫ actF) :
    BlockActCommute κ (PtL ≫ actT) (PfL ≫ actF) := by
  have eT := tensorAct_eq_cable_pass PtL PtLf Ptf PfL actT actF htenT hsqT
  have eF := tensorAct_eq_cable_pass PfL PfLt κ PtL actF actT htenF hsqF
  have hR : (α_ Af At L).hom ≫ (Af ◁ (PtL ≫ actT)) ≫ (PfL ≫ actF) = tensorAct (PfL ≫ actF) (PtL ≫ actT) := rfl
  have hL : blockPairAct (PtL ≫ actT) (PfL ≫ actF) = tensorAct (PtL ≫ actT) (PfL ≫ actF) := rfl
  unfold BlockActCommute
  rw [hL, hR, eT, eF]
  calc (κ ▷ L) ≫ ((α_ At Af L).hom ≫ (At ◁ PfL) ≫ (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom) ≫
        ((L ◁ Ptf) ≫ (α_ L Af At).inv ≫ (actF ▷ At) ≫ actT)
      = ((κ ▷ L) ≫ ((α_ At Af L).hom ≫ (At ◁ PfL) ≫ (α_ At L Af).inv ≫ (PtL ▷ Af) ≫ (α_ L At Af).hom)) ≫
        ((L ◁ Ptf) ≫ (α_ L Af At).inv ≫ (actF ▷ At) ≫ actT) := (Category.assoc _ _ _).symm
    _ = ((α_ Af At L).hom ≫ (Af ◁ PtL) ≫ (α_ Af L At).inv ≫ (PfL ▷ At) ≫ (α_ L Af At).hom) ≫
        ((L ◁ κ) ≫ (L ◁ Ptf) ≫ (α_ L Af At).inv ≫ (actF ▷ At) ≫ actT) := by
        rw [hflip, Category.assoc]
    _ = ((α_ Af At L).hom ≫ (Af ◁ PtL) ≫ (α_ Af L At).inv ≫ (PfL ▷ At) ≫ (α_ L Af At).hom) ≫
        ((α_ L Af At).inv ≫ (actF ▷ At) ≫ actT) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hκ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = _ := by rw [hact]

end Twist

end SymPlGH.Evaluation.Odd.Chains
