module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireWords
public import SymPlGH.Evaluation.Odd.Record.LineStates
public import SymPlGH.Decision.Spaces.Pair.NativeTuples

@[expose] public section

attribute [local simp] Function.swap

/-!
# The table on the twisted lines over the words of the wires (Section 44)

Section 43 (the expressions on the lines: leaves, joins and bends), Section 44 (C is the
category whose objects are the products of W and W^v, K included, and the orthogonal ranges of projections on finite
sums of them).

The twisted lines of a chain datum read on the words of the wires (`TwistLines.toWireWords`) carry the same table as
the twisted lines of the chain datum, through the readings `wireRead` of the words:

* `appendInv_wireRead`: the comparisons of the words of the wires read as the comparisons of the chain datum;
* `joinWord_wireRead`, `bendWord_wireRead`: **the joins and the bends over the words of the wires are the joins and
  the bends of the chain datum**, read through `wireRead`;
* `wireLeaves`: the leaves of the chain datum as leaves over the words of the wires;
* `exists_base_expr`: **every expression over the words of the wires is an expression of the chain datum**, read
  through `wireRead`;
* `wireLines_amb`: **the products of two expressions over the words of the wires are realized maps of the scalar
  closure of the actual maps of the words** when the products over the chain datum vanish or are realized actual maps
  up to scale (`TwistLines.RealMixed`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk)

/-- **The comparisons of the words of the wires read as the comparisons of the chain datum.** -/
theorem appendInv_wireRead : ∀ a b : List Bool,
    ((wireWordsChainData X kP kQ).appendInv a b).hom ≫ wireRead X kP kQ (a ++ b) =
      (wireRead X kP kQ a ⊗ₘ wireRead X kP kQ b) ≫ D.appendInv a b
  | [], b => by
    change (λ_ _).hom ≫ wireRead X kP kQ b = (𝟙 _ ⊗ₘ wireRead X kP kQ b) ≫ (λ_ _).hom
    rw [MonoidalCategory.id_tensorHom]
    exact (MonoidalCategory.leftUnitor_naturality _).symm
  | false :: a, b => by
    have ih := appendInv_wireRead a b
    calc ((wireWordsChainData X kP kQ).appendInv (false :: a) b).hom ≫ wireRead X kP kQ (false :: a ++ b)
        = ((α_ (D.letter false) _ _).hom ≫ D.letter false ◁ ((wireWordsChainData X kP kQ).appendInv a b).hom) ≫
            D.letter false ◁ wireRead X kP kQ (a ++ b) := rfl
      _ = (α_ (D.letter false) _ _).hom ≫ D.letter false ◁ (((wireWordsChainData X kP kQ).appendInv a b).hom ≫
            wireRead X kP kQ (a ++ b)) := by
          rw [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (α_ (D.letter false) _ _).hom ≫ D.letter false ◁
            ((wireRead X kP kQ a ⊗ₘ wireRead X kP kQ b) ≫ D.appendInv a b) := by erw [ih]
      _ = ((D.letter false ◁ wireRead X kP kQ a) ⊗ₘ wireRead X kP kQ b) ≫ (α_ _ _ _).hom ≫
            D.letter false ◁ D.appendInv a b := by
          rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc]
          congr 1
          rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
            MonoidalCategory.associator_naturality]
  | true :: a, b => by
    have ih := appendInv_wireRead a b
    calc ((wireWordsChainData X kP kQ).appendInv (true :: a) b).hom ≫ wireRead X kP kQ (true :: a ++ b)
        = ((α_ (D.letter true) _ _).hom ≫ D.letter true ◁ ((wireWordsChainData X kP kQ).appendInv a b).hom) ≫
            D.letter true ◁ wireRead X kP kQ (a ++ b) := rfl
      _ = (α_ (D.letter true) _ _).hom ≫ D.letter true ◁ (((wireWordsChainData X kP kQ).appendInv a b).hom ≫
            wireRead X kP kQ (a ++ b)) := by
          rw [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (α_ (D.letter true) _ _).hom ≫ D.letter true ◁
            ((wireRead X kP kQ a ⊗ₘ wireRead X kP kQ b) ≫ D.appendInv a b) := by erw [ih]
      _ = ((D.letter true ◁ wireRead X kP kQ a) ⊗ₘ wireRead X kP kQ b) ≫ (α_ _ _ _).hom ≫
            D.letter true ◁ D.appendInv a b := by
          rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc]
          congr 1
          rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
            MonoidalCategory.associator_naturality]

variable {G : BimFunctor d F} (Tl : TwistLines D G)

/-- **The joins over the words of the wires are the joins of the chain datum**, read through `wireRead`. -/
theorem joinWord_wireRead {g g' : Tl.Gl} {a b : List Bool}
    (u : lineObj F (Tl.aut g) ⟶ (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj a))
    (u' : lineObj F (Tl.aut g') ⟶ (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj b)) :
    (Tl.toWireWords X kP kQ).joinWord u u' ≫ G.map (wireRead X kP kQ (a ++ b)) =
      Tl.joinWord (u ≫ G.map (wireRead X kP kQ a)) (u' ≫ G.map (wireRead X kP kQ b)) := by
  change (eqToHom (congrArg (lineObj F) (Tl.aut_mul g g')) ≫ lineJoin u u' ≫
      (G.μ _ _).hom ≫ G.map ((wireWordsChainData X kP kQ).appendInv a b).hom) ≫
        G.map (wireRead X kP kQ (a ++ b)) =
    eqToHom (congrArg (lineObj F) (Tl.aut_mul g g')) ≫ lineJoin (u ≫ G.map (wireRead X kP kQ a))
      (u' ≫ G.map (wireRead X kP kQ b)) ≫ (G.μ _ _).hom ≫ G.map (D.appendInv a b)
  simp only [Category.assoc]
  rw [← G.map_comp]
  erw [appendInv_wireRead]
  rw [G.map_comp, ← lineJoin_comp_tensorHom, G.map_tensor]
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  rfl

/-- A bend of a map from a line followed by a map of the middle leg is the bend of the composite. -/
theorem lineBend_comp' {a : K ≃⋆ₐ[ℂ] K} {M M' P Q : BimCat F} (c : 𝟙_ (BimCat F) ⟶ P ⊗ Q)
    (σ : Passage BimCat.bimMonoidalDagger (lineObj F a) P) (u : lineObj F a ⟶ M) (f : M ⟶ M') :
    lineBend c σ (u ≫ f) = lineBend c σ u ≫ (P ◁ (f ▷ Q)) := by
  simp only [lineBend, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The tensorator followed by a realized left whiskering is the whiskered realization followed by the tensorator. -/
private theorem μ_hom_map_whiskerLeft (A : C) {B B' : C} (f : B ⟶ B') :
    (G.μ A B).hom ≫ G.map (A ◁ f) = (G.obj A ◁ G.map f) ≫ (G.μ A B').hom := by
  rw [G.map_whiskerLeft', Iso.hom_inv_id_assoc]

/-- **The bends over the words of the wires are the bends of the chain datum**, read through `wireRead`. -/
theorem bendWord_wireRead (y : Bool) {g : Tl.Gl} {a : List Bool}
    (u : lineObj F (Tl.aut g) ⟶ (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj a)) :
    (Tl.toWireWords X kP kQ).bendWord y u ≫ G.map (wireRead X kP kQ (y :: (a ++ [!y]))) =
      Tl.bendWord y (u ≫ G.map (wireRead X kP kQ a)) := by
  cases y
  · have hL : (Tl.toWireWords X kP kQ).bendWord false u =
        lineBend (TwistLines.realCup D G false) (linePass (Tl.twist g false)) u ≫
          (G.obj (D.letter false) ◁
            ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!false))).hom ≫
            G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!false))).inv) ≫
              ((wireWordsChainData X kP kQ).appendInv a [!false]).hom))) ≫
          (G.μ (D.letter false) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj (a ++ [!false])))).hom := rfl
    have hR : Tl.bendWord false (u ≫ G.map (wireRead X kP kQ a)) =
        lineBend (TwistLines.realCup D G false) (linePass (Tl.twist g false)) (u ≫ G.map (wireRead X kP kQ a)) ≫
          (G.obj (D.letter false) ◁ ((G.μ (D.wordObj a) (D.letter (!false))).hom ≫
            G.map ((D.wordObj a ◁ (ρ_ (D.letter (!false))).inv) ≫ D.appendInv a [!false]))) ≫
          (G.μ (D.letter false) (D.wordObj (a ++ [!false]))).hom := rfl
    have e1 : (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!false))).inv) ≫
        ((wireWordsChainData X kP kQ).appendInv a [!false]).hom ≫ wireRead X kP kQ (a ++ [!false]) =
        wireRead X kP kQ a ▷ D.letter (!false) ≫ (D.wordObj a ◁ (ρ_ (D.letter (!false))).inv) ≫
          D.appendInv a [!false] := by
      erw [appendInv_wireRead]
      change _ ◁ (ρ_ (D.letter (!false))).inv ≫ (wireRead X kP kQ a ⊗ₘ (D.letter (!false) ◁ 𝟙 _)) ≫
        D.appendInv a [!false] = _
      rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc]
    have inner : ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!false))).hom ≫
        G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!false))).inv) ≫
          ((wireWordsChainData X kP kQ).appendInv a [!false]).hom)) ≫ G.map (wireRead X kP kQ (a ++ [!false])) =
        (G.map (wireRead X kP kQ a) ▷ G.obj (D.letter (!false))) ≫ (G.μ (D.wordObj a) (D.letter (!false))).hom ≫
          G.map ((D.wordObj a ◁ (ρ_ (D.letter (!false))).inv) ≫ D.appendInv a [!false]) := by
      rw [Category.assoc, ← G.map_comp, Category.assoc, e1, G.map_comp (wireRead X kP kQ a ▷ D.letter (!false)),
        G.map_whiskerRight']
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have tail : (G.obj (D.letter false) ◁
        ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!false))).hom ≫
          G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!false))).inv) ≫
            ((wireWordsChainData X kP kQ).appendInv a [!false]).hom))) ≫
        (G.μ (D.letter false) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj (a ++ [!false])))).hom ≫
          G.map (D.letter false ◁ wireRead X kP kQ (a ++ [!false])) =
        (G.obj (D.letter false) ◁ (G.map (wireRead X kP kQ a) ▷ G.obj (D.letter (!false)))) ≫
          (G.obj (D.letter false) ◁ ((G.μ (D.wordObj a) (D.letter (!false))).hom ≫
            G.map ((D.wordObj a ◁ (ρ_ (D.letter (!false))).inv) ≫ D.appendInv a [!false]))) ≫
          (G.μ (D.letter false) (D.wordObj (a ++ [!false]))).hom := by
      rw [μ_hom_map_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, inner]
    rw [hL, hR, lineBend_comp']
    exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans tail)).trans
      (Category.assoc _ _ _).symm)
  · have hL : (Tl.toWireWords X kP kQ).bendWord true u =
        lineBend (TwistLines.realCup D G true) (linePass (Tl.twist g true)) u ≫
          (G.obj (D.letter true) ◁
            ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!true))).hom ≫
            G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!true))).inv) ≫
              ((wireWordsChainData X kP kQ).appendInv a [!true]).hom))) ≫
          (G.μ (D.letter true) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj (a ++ [!true])))).hom := rfl
    have hR : Tl.bendWord true (u ≫ G.map (wireRead X kP kQ a)) =
        lineBend (TwistLines.realCup D G true) (linePass (Tl.twist g true)) (u ≫ G.map (wireRead X kP kQ a)) ≫
          (G.obj (D.letter true) ◁ ((G.μ (D.wordObj a) (D.letter (!true))).hom ≫
            G.map ((D.wordObj a ◁ (ρ_ (D.letter (!true))).inv) ≫ D.appendInv a [!true]))) ≫
          (G.μ (D.letter true) (D.wordObj (a ++ [!true]))).hom := rfl
    have e1 : (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!true))).inv) ≫
        ((wireWordsChainData X kP kQ).appendInv a [!true]).hom ≫ wireRead X kP kQ (a ++ [!true]) =
        wireRead X kP kQ a ▷ D.letter (!true) ≫ (D.wordObj a ◁ (ρ_ (D.letter (!true))).inv) ≫
          D.appendInv a [!true] := by
      erw [appendInv_wireRead]
      change _ ◁ (ρ_ (D.letter (!true))).inv ≫ (wireRead X kP kQ a ⊗ₘ (D.letter (!true) ◁ 𝟙 _)) ≫
        D.appendInv a [!true] = _
      rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc]
    have inner : ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!true))).hom ≫
        G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!true))).inv) ≫
          ((wireWordsChainData X kP kQ).appendInv a [!true]).hom)) ≫ G.map (wireRead X kP kQ (a ++ [!true])) =
        (G.map (wireRead X kP kQ a) ▷ G.obj (D.letter (!true))) ≫ (G.μ (D.wordObj a) (D.letter (!true))).hom ≫
          G.map ((D.wordObj a ◁ (ρ_ (D.letter (!true))).inv) ≫ D.appendInv a [!true]) := by
      rw [Category.assoc, ← G.map_comp, Category.assoc, e1, G.map_comp (wireRead X kP kQ a ▷ D.letter (!true)),
        G.map_whiskerRight']
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have tail : (G.obj (D.letter true) ◁
        ((G.μ (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a)) (D.letter (!true))).hom ≫
          G.map ((aread (lobj X) ((wireWordsChainData X kP kQ).wordObj a) ◁ (ρ_ (D.letter (!true))).inv) ≫
            ((wireWordsChainData X kP kQ).appendInv a [!true]).hom))) ≫
        (G.μ (D.letter true) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj (a ++ [!true])))).hom ≫
          G.map (D.letter true ◁ wireRead X kP kQ (a ++ [!true])) =
        (G.obj (D.letter true) ◁ (G.map (wireRead X kP kQ a) ▷ G.obj (D.letter (!true)))) ≫
          (G.obj (D.letter true) ◁ ((G.μ (D.wordObj a) (D.letter (!true))).hom ≫
            G.map ((D.wordObj a ◁ (ρ_ (D.letter (!true))).inv) ≫ D.appendInv a [!true]))) ≫
          (G.μ (D.letter true) (D.wordObj (a ++ [!true]))).hom := by
      rw [μ_hom_map_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, inner]
    rw [hL, hR, lineBend_comp']
    exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans tail)).trans
      (Category.assoc _ _ _).symm)

/-- The join word commutes with transports along equalities of the endpoints. -/
theorem joinWord_eqToHom {g g' : Tl.Gl} {a₀ a b₀ b : List Bool} (h₁ : a₀ = a) (h₂ : b₀ = b)
    (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a₀)) (u' : lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj b₀)) :
    Tl.joinWord (u ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) h₁))
        (u' ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) h₂)) =
      Tl.joinWord u u' ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) (by rw [h₁, h₂])) := by
  subst h₁ h₂
  simp

/-- The bend word commutes with a transport along an equality of the endpoint. -/
theorem bendWord_eqToHom (y : Bool) {g : Tl.Gl} {a₀ a : List Bool} (h : a₀ = a)
    (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a₀)) :
    Tl.bendWord y (u ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) h)) =
      Tl.bendWord y u ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) (by rw [h])) := by
  subst h
  simp

/-- **The leaves of the chain datum as leaves over the words of the wires**, through the adjoint of `wireRead`. -/
def wireLeaves {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))) (i : Fin m) :
    lineObj F ((Tl.toWireWords X kP kQ).aut (ll i)) ⟶
      (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (lw i)) :=
  lst i ≫ G.map (d.adjoint (wireRead X kP kQ (lw i)))

/-- **Every expression over the words of the wires is an expression of the chain datum**, read through `wireRead`:
by induction over the leaves (`wireLeaves`), the joins (`joinWord_wireRead`) and the bends (`bendWord_wireRead`). -/
theorem exists_base_expr {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))) : ∀ {g : Tl.Gl}
    (e' : LineExpr ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)) g),
    ∃ (e : LineExpr (Tl.lineData m ll lw lst) g) (h : e.wd = e'.wd),
      e'.ev ≫ G.map (wireRead X kP kQ e'.wd) =
        e.ev ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) h)
  | _, .leaf i => by
    refine ⟨LineExpr.leaf (T := Tl.lineData m ll lw lst) i, rfl, ?_⟩
    change (lst i ≫ G.map (d.adjoint (wireRead X kP kQ (lw i)))) ≫ G.map (wireRead X kP kQ (lw i)) =
      lst i ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id, Category.assoc, ← G.map_comp, wireRead_adjoint_comp, G.map_id,
      Category.comp_id]
  | _, .join a b => by
    obtain ⟨e₁, h₁, he₁⟩ := exists_base_expr lst a
    obtain ⟨e₂, h₂, he₂⟩ := exists_base_expr lst b
    refine ⟨LineExpr.join (T := Tl.lineData m ll lw lst) e₁ e₂, show e₁.wd ++ e₂.wd = a.wd ++ b.wd by rw [h₁, h₂], ?_⟩
    change (Tl.toWireWords X kP kQ).joinWord a.ev b.ev ≫ G.map (wireRead X kP kQ (a.wd ++ b.wd)) =
      Tl.joinWord e₁.ev e₂.ev ≫ _
    rw [joinWord_wireRead, he₁, he₂, joinWord_eqToHom Tl h₁ h₂]
    rfl
  | _, .bend y a => by
    obtain ⟨e₁, h₁, he₁⟩ := exists_base_expr lst a
    refine ⟨LineExpr.bend (T := Tl.lineData m ll lw lst) y e₁,
      show y :: (e₁.wd ++ [!y]) = y :: (a.wd ++ [!y]) by rw [h₁], ?_⟩
    change (Tl.toWireWords X kP kQ).bendWord y a.ev ≫ G.map (wireRead X kP kQ (y :: (a.wd ++ [!y]))) =
      Tl.bendWord y e₁.ev ≫ _
    rw [bendWord_wireRead, he₁, bendWord_eqToHom Tl y h₁]
    rfl

/-- The product of two maps into the words of the wires read through `wireRead` from two maps into the words of
the chain datum vanishes or is a realized map of the scalar closure of the actual maps of the words, when the product
of the two maps of the chain datum vanishes or is a realized actual map up to scale. -/
theorem amb_of_base {L : BimCat F} {w₁ w₁' w w' : List Bool} (h : w₁ = w) (h' : w₁' = w')
    (u : L ⟶ G.obj (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj w)))
    (u' : L ⟶ G.obj (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj w')))
    (v : L ⟶ G.obj (D.wordObj w₁)) (v' : L ⟶ G.obj (D.wordObj w₁'))
    (hu : u ≫ G.map (wireRead X kP kQ w) = v ≫ eqToHom (congrArg (fun a => G.obj (D.wordObj a)) h))
    (hu' : u' ≫ G.map (wireRead X kP kQ w') = v' ≫ eqToHom (congrArg (fun a => G.obj (D.wordObj a)) h'))
    (hv : adj v' ≫ v = 0 ∨ ∃ (A : D.wordObj w₁' ⟶ D.wordObj w₁) (c : ℂ), A ∈ act.actual ∧
      adj v' ≫ v = c • G.map A) :
    ∃ A : (wireWordsChainData X kP kQ).wordObj w' ⟶ (wireWordsChainData X kP kQ).wordObj w,
      A ∈ (aWordsAct act (lobj X)).scaleClosure.actual ∧ adj u' ≫ u = (aWordsRealization G (lobj X)).map A := by
  subst w w'
  rw [eqToHom_refl, Category.comp_id] at hu hu'
  have eu : u = v ≫ G.map (d.adjoint (wireRead X kP kQ w₁)) := by
    rw [← hu, Category.assoc, ← G.map_comp, wireRead_iso, G.map_id, Category.comp_id]
  have eu' : u' = v' ≫ G.map (d.adjoint (wireRead X kP kQ w₁')) := by
    rw [← hu', Category.assoc, ← G.map_comp, wireRead_iso, G.map_id, Category.comp_id]
  have key : adj u' ≫ u = G.map (wireRead X kP kQ w₁') ≫ (adj v' ≫ v) ≫
      G.map (d.adjoint (wireRead X kP kQ w₁)) := by
    rw [eu, eu', adj_comp_bim', ← G.map_adjoint, d.adjoint_adjoint]
    simp only [Category.assoc]
  rcases hv with h0 | ⟨A, c, hA, hAe⟩
  · refine ⟨0, ActualClass.zero_mem_scaleClosure, ?_⟩
    rw [key, h0, Limits.zero_comp, Limits.comp_zero, map_zero]
    rfl
  · refine ⟨c • InducedCategory.homMk (wireRead X kP kQ w₁' ≫ A ≫ d.adjoint (wireRead X kP kQ w₁)),
      ActualClass.smul_mem_scaleClosure c (act.comp_mem (wireRead_actual X kP kQ w₁')
        (act.comp_mem hA (act.adjoint_mem (wireRead_actual X kP kQ w₁)))), ?_⟩
    rw [key, hAe, map_smul]
    change _ = c • G.map (wireRead X kP kQ w₁' ≫ A ≫ d.adjoint (wireRead X kP kQ w₁))
    rw [Linear.smul_comp, Linear.comp_smul, G.map_comp, G.map_comp]

/-- **The products of two expressions over the words of the wires are realized maps of the scalar closure of the
actual maps of the words** when the products over the chain datum vanish or are realized actual maps up to scale. -/
theorem wireLines_amb {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}
    (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst)) (g : Tl.Gl)
    (e e' : LineExpr ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)) g) :
    ∃ A : (wireWordsChainData X kP kQ).wordObj e'.wd ⟶ (wireWordsChainData X kP kQ).wordObj e.wd,
      A ∈ (aWordsAct act (lobj X)).scaleClosure.actual ∧ adj e'.ev ≫ e.ev = (aWordsRealization G (lobj X)).map A := by
  obtain ⟨e₁, h₁, he₁⟩ := exists_base_expr X kP kQ Tl lst e
  obtain ⟨e₁', h₁', he₁'⟩ := exists_base_expr X kP kQ Tl lst e'
  exact amb_of_base X kP kQ h₁ h₁' e.ev e'.ev e₁.ev e₁'.ev he₁ he₁' (hmix g e₁ e₁')

/-- The tuple of a map through a passage conjugated by a unitary of the passed objects and a map of the words is the
conjugated tuple of the composite. -/
theorem passTuple_conj {A₁ A₂ M M' L : BimCat F} (p₁ : Passage bimMonoidalDagger A₁ M)
    (p₂ : Passage bimMonoidalDagger A₂ M') (κ : A₂ ≅ A₁) (U : M' ⟶ M)
    (hp : p₂.map = (κ.hom ▷ M') ≫ (A₁ ◁ U) ≫ p₁.map ≫ (adj U ▷ A₁) ≫ (M' ◁ κ.inv)) (u : L ⟶ M') :
    passTuple bimMonoidalDagger p₂ u = (κ.hom ▷ L) ≫ passTuple bimMonoidalDagger p₁ (u ≫ U) ≫ (L ◁ κ.inv) := by
  simp only [passTuple, hp, bimMonoidalDagger_adjoint, adj_comp_bim', MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange]

variable {Tl} in
/-- The Gram, the projections fixing it and the tuples of a map into a word of the wires read through `wireRead` as a
map into a word of the chain datum. -/
theorem tuple_of_base {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))} {Γ : Type}
    (Xs₁ : Γ → WordPassages bimMonoidalDagger (Tl.lineData m ll lw lst))
    (Xs₂ : Γ → WordPassages bimMonoidalDagger
      ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)))
    (κ : ∀ y, (Xs₂ y).obj ≅ (Xs₁ y).obj)
    (hpass : ∀ y T, ((Xs₂ y).pass T).map = ((κ y).hom ▷ _) ≫ ((Xs₁ y).obj ◁ G.map (wireRead X kP kQ T)) ≫
      ((Xs₁ y).pass T).map ≫ (adj (G.map (wireRead X kP kQ T)) ▷ (Xs₁ y).obj) ≫ (_ ◁ (κ y).inv))
    {L : BimCat F} {w₁ w : List Bool} (h : w₁ = w)
    (u : L ⟶ G.obj (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj w)))
    (v : L ⟶ G.obj (D.wordObj w₁))
    (hu : u ≫ G.map (wireRead X kP kQ w) = v ≫ eqToHom (congrArg (fun a => G.obj (D.wordObj a)) h)) :
    v ≫ adj v = u ≫ adj u ∧ (∀ k : L ⟶ L, k ≫ u = u → k ≫ v = v) ∧
      ∀ y, (Xs₂ y).lineTuple (w := w) u = ((κ y).hom ▷ L) ≫ (Xs₁ y).lineTuple (w := w₁) v ≫ (L ◁ (κ y).inv) := by
  subst w
  rw [eqToHom_refl, Category.comp_id] at hu
  subst v
  have hU : G.map (wireRead X kP kQ w₁) ≫ adj (G.map (wireRead X kP kQ w₁)) = 𝟙 _ := by
    rw [← G.map_adjoint, ← G.map_comp, wireRead_iso, G.map_id]
  refine ⟨?_, fun k hk => by rw [← Category.assoc, hk], fun y => ?_⟩
  · rw [adj_comp_bim', Category.assoc, ← Category.assoc (G.map _), hU, Category.id_comp]
  · exact passTuple_conj _ _ (κ y) _ (hpass y w₁) u

/-- **The tuple bound transports to the words of the wires** (Theorem 44.4): when the passages through the words
of the wires are the passages through the words of the chain datum conjugated by unitaries of the passed objects and
by `wireRead`, the tuples of the nonzero expressions over the words of the wires lie in the conjugates of the list of
the tuples over the chain datum, of the same length. -/
theorem wireLines_tuples {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))} {Γ : Type}
    (Xs₁ : Γ → WordPassages bimMonoidalDagger (Tl.lineData m ll lw lst))
    (Xs₂ : Γ → WordPassages bimMonoidalDagger
      ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)))
    (κ : ∀ y, (Xs₂ y).obj ≅ (Xs₁ y).obj)
    (hpass : ∀ y T, ((Xs₂ y).pass T).map = ((κ y).hom ▷ _) ≫ ((Xs₁ y).obj ◁ G.map (wireRead X kP kQ T)) ≫
      ((Xs₁ y).pass T).map ≫ (adj (G.map (wireRead X kP kQ T)) ▷ (Xs₁ y).obj) ≫ (_ ◁ (κ y).inv))
    {n : ℕ} (htup : WordPassages.LineTuples Xs₁ n) : WordPassages.LineTuples Xs₂ n := by
  obtain ⟨l, hl, hmem⟩ := htup
  let Φ : (Σ g' : Tl.Gl, (lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g')) ×
      ∀ y, (Xs₁ y).obj ⊗ lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g') ⊗ (Xs₁ y).obj) →
      (Σ g' : Tl.Gl, (lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g')) ×
      ∀ y, (Xs₂ y).obj ⊗ lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g') ⊗ (Xs₂ y).obj) :=
    fun k => ⟨k.1, k.2.1, fun y => ((κ y).hom ▷ _) ≫ k.2.2 y ≫ (_ ◁ (κ y).inv)⟩
  refine ⟨l.map Φ, by rw [List.length_map]; exact hl, ?_⟩
  intro g e c h hG hfix hsa hc
  obtain ⟨e₁, h₁, he₁⟩ := exists_base_expr X kP kQ Tl lst e
  obtain ⟨hG₁, hfix₁, ht₁⟩ := tuple_of_base X kP kQ Xs₁ Xs₂ κ hpass h₁ e.ev e₁.ev he₁
  have hmem₁ := hmem g e₁ c h (hG₁.trans hG) (hfix₁ h hfix) hsa hc
  have hkey : Φ (WordPassages.lineKey Xs₁ e₁.ev c h) = WordPassages.lineKey Xs₂ e.ev c h := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun y => ?_)))
    change ((κ y).hom ▷ _) ≫ (c⁻¹ • (Xs₁ y).lineTuple e₁.ev) ≫ (_ ◁ (κ y).inv) = c⁻¹ • (Xs₂ y).lineTuple e.ev
    rw [ht₁ y, Linear.smul_comp, Linear.comp_smul]
  rw [← hkey]
  exact List.mem_map_of_mem hmem₁

end SymPlGH.Evaluation.Odd.Detectors.Alpha
