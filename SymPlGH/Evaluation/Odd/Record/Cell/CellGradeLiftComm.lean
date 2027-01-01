module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CompressSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the grade code through its own word (Lemma 15.17)

Lemma 15.17 (the bundle of a lifted maximal code is braided commutative: the product after the
crossing is the product, checked on the whole lift), Lemma 15.17 (the grade code `G = G_R × G_L`; the
structural maps lift to the total-zero lifts, naturally for the passages through `W` and `Wᵛ`).

* `cutCab_tensor`: the tensor step of a cable of passages cut by a section `ι` with retraction `r`: if the cables of
  `W` through `T₁` and `T₂`, cut by `r ι` on the source, are the conjugated cables of `U`, so is the cable through
  `T₁ ⊗ T₂`;
* `cutCross_mul`: a crossing `c` of `W` through itself, cut by `r ι`, conjugated from a crossing `p_W` of `U` through
  `W` natural along `ι`, fixes the conjugated product `a (r ⊗ r) μ ι` on the range of `r e ι` when the restricted
  crossing `p_U` of `U` through itself fixes `μ` on the range of `e`;

At the cell of a support pair, for the word `w` of the total-zero lifts of the two probes:

* `codeLiftE`, `codeLiftMul`, `CodeSelfAbsorb`: the code projection and the product of the code of each probe carried
  to its total-zero lift, and the absorption of the self-crossing of the lift by the product on the range;
* `gradeLiftAnchor`: the inclusion `ι_w = j ι` of the lift word into the word of the realization list of the grade
  code, an isometry; `gradeLiftTreeCab`: the cable of the passages of the lift word through a tree of letters;
* `gradeSortPass_liftCut`, `gradeCab_liftCut`: **the passage of the grade code through a letter, and its cable through
  every tree of letters, cut by `ι_wᴴ ι_w` on the source, is the passage of the lift word carried along `ι_w`**;
* `gradeLiftSelf`, `gradeLiftMul`: the crossing of the lift word through itself compressed from the realization word,
  and the product of the grade code carried to the lift word;
* `gradeSortCode_selfPassMul_of`: **the passage of the grade code through its own word fixes its product on the
  range**, when the range projection of `ι_w` passes the cable of the lift word through the realization word and the
  crossing of the lift word through itself fixes the carried product on the range of `e_w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

section CutCables

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {U W : 𝒞} {ι : U ⟶ W} {r : W ⟶ U}

/-- **The tensor step of a cut cable**: for a section `ι` with retraction `r`, if the cables of `W` through `T₁` and
`T₂`, cut by `r ι` on the source, are the conjugated cables of `U`, so is the cable through `T₁ ⊗ T₂`. -/
theorem cutCab_tensor (hι : ι ≫ r = 𝟙 U) {T₁ T₂ : 𝒞} {c₁ : W ⊗ T₁ ⟶ T₁ ⊗ W} {c₂ : W ⊗ T₂ ⟶ T₂ ⊗ W}
    {l₁ : U ⊗ T₁ ⟶ T₁ ⊗ U} {l₂ : U ⊗ T₂ ⟶ T₂ ⊗ U}
    (h₁ : ((r ≫ ι) ▷ T₁) ≫ c₁ = (r ▷ T₁) ≫ l₁ ≫ (T₁ ◁ ι))
    (h₂ : ((r ≫ ι) ▷ T₂) ≫ c₂ = (r ▷ T₂) ≫ l₂ ≫ (T₂ ◁ ι)) :
    ((r ≫ ι) ▷ (T₁ ⊗ T₂)) ≫ ((α_ W T₁ T₂).inv ≫ (c₁ ▷ T₂) ≫ (α_ T₁ W T₂).hom ≫ (T₁ ◁ c₂) ≫ (α_ T₁ T₂ W).inv) =
      (r ▷ (T₁ ⊗ T₂)) ≫ ((α_ U T₁ T₂).inv ≫ (l₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ l₂) ≫ (α_ T₁ T₂ U).inv) ≫
        ((T₁ ⊗ T₂) ◁ ι) := by
  have e₂ : (ι ▷ T₂) ≫ c₂ = l₂ ≫ (T₂ ◁ ι) := by
    have e : ι ▷ T₂ = (ι ▷ T₂) ≫ ((r ≫ ι) ▷ T₂) := by
      rw [← comp_whiskerRight, ← Category.assoc, hι, Category.id_comp]
    rw [e, Category.assoc, h₂, ← Category.assoc, ← comp_whiskerRight, hι, id_whiskerRight, Category.id_comp]
  calc _ = (α_ W T₁ T₂).inv ≫ ((((r ≫ ι) ▷ T₁) ≫ c₁) ▷ T₂) ≫ (α_ T₁ W T₂).hom ≫ (T₁ ◁ c₂) ≫
          (α_ T₁ T₂ W).inv := by monoidal
    _ = (α_ W T₁ T₂).inv ≫ (((r ▷ T₁) ≫ l₁) ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ ((ι ▷ T₂) ≫ c₂)) ≫
          (α_ T₁ T₂ W).inv := by rw [h₁]; monoidal
    _ = _ := by rw [e₂]; monoidal

end CutCables

section CutCross

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

/-- **A cut self-crossing conjugated from a natural crossing fixes a conjugated product on the range**: for a section
`ι : U ⟶ W` with retraction `r`, a crossing `p_W` of `U` through `W` natural along `ι` for a crossing `p_U` of `U`
through itself, and a crossing `c` of `W` through itself that cut by `r ι` is `p_W` conjugated by `ι`, if `p_U` fixes a
product `μ` on the range of `e`, then `c` fixes `a (r ⊗ r) μ ι` on the range of `r e ι`. -/
theorem cutCross_mul {U W : C} {ι : U ⟶ W} {r : W ⟶ U} (hι : ι ≫ r = 𝟙 U) {pW : U ⊗ W ⟶ W ⊗ U}
    {pU : U ⊗ U ⟶ U ⊗ U} (hn : (U ◁ ι) ≫ pW = pU ≫ (ι ▷ U)) {c : W ⊗ W ⟶ W ⊗ W}
    (hc : ((r ≫ ι) ▷ W) ≫ c = (r ▷ W) ≫ pW ≫ (W ◁ ι)) {e : U ⟶ U} {μ : U ⊗ U ⟶ U}
    (hμ : (e ⊗ₘ e) ≫ pU ≫ μ = (e ⊗ₘ e) ≫ μ) (a : ℂ) :
    ((r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι)) ≫ c ≫ (a • ((r ⊗ₘ r) ≫ μ ≫ ι)) =
      ((r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι)) ≫ (a • ((r ⊗ₘ r) ≫ μ ≫ ι)) := by
  have hK : (ι ⊗ₘ ι) ≫ c = pU ≫ (ι ⊗ₘ ι) := by
    have h1 : (ι ▷ W) ≫ c = pW ≫ (W ◁ ι) := by
      have e1 : ι ▷ W = (ι ▷ W) ≫ ((r ≫ ι) ▷ W) := by
        rw [← comp_whiskerRight, ← Category.assoc, hι, Category.id_comp]
      rw [e1, Category.assoc, hc, ← Category.assoc, ← comp_whiskerRight, hι, id_whiskerRight, Category.id_comp]
    rw [MonoidalCategory.tensorHom_def', Category.assoc, h1, reassoc_of% hn, MonoidalCategory.whisker_exchange]
  have hιι : (ι ⊗ₘ ι) ≫ (r ⊗ₘ r) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hι, id_tensorHom_id]
  have hs : (r ≫ e ≫ ι) ⊗ₘ (r ≫ e ≫ ι) = (r ⊗ₘ r) ≫ (e ⊗ₘ e) ≫ (ι ⊗ₘ ι) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [hs]
  simp only [Category.assoc, Linear.comp_smul]
  rw [reassoc_of% hK, reassoc_of% hιι, reassoc_of% hμ]

end CutCross

section DaggerCuts

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- A composite of isometries is an isometry. -/
theorem comp_iso_of {X Y Z : 𝒞} {j : X ⟶ Y} {s : Y ⟶ Z} (hj : j ≫ dg.adjoint j = 𝟙 X)
    (hs : s ≫ dg.adjoint s = 𝟙 Y) : (j ≫ s) ≫ dg.adjoint (j ≫ s) = 𝟙 X := by
  rw [dg.adjoint_comp, Category.assoc, reassoc_of% hs, hj]

/-- **A passage conjugated by an isometry `s`, cut by the range of `j s`, is a passage intertwined with it by `j`,
carried along `j s`.** -/
theorem letter_liftCut {X Y Z W : 𝒞} {j : X ⟶ Y} {s : Y ⟶ Z} (hs : s ≫ dg.adjoint s = 𝟙 Y)
    {G : Y ⊗ W ⟶ W ⊗ Y} {L : X ⊗ W ⟶ W ⊗ X} (hn : (j ▷ W) ≫ G = L ≫ (W ◁ j)) {π : Z ⊗ W ⟶ W ⊗ Z}
    (hπ : π = (dg.adjoint s ▷ W) ≫ G ≫ (W ◁ s)) :
    ((dg.adjoint (j ≫ s) ≫ (j ≫ s)) ▷ W) ≫ π = (dg.adjoint (j ≫ s) ▷ W) ≫ L ≫ (W ◁ (j ≫ s)) := by
  have e : (s ▷ W) ≫ (dg.adjoint s ▷ W) = 𝟙 _ := by rw [← comp_whiskerRight, hs, id_whiskerRight]
  rw [hπ, dg.adjoint_comp]
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% e, reassoc_of% hn]

/-- The projection `sᴴ E s` of a range under `jᴴ j` is the projection `j E jᴴ` carried along `j s`. -/
theorem proj_lift {X Y Z : 𝒞} {j : X ⟶ Y} {s : Y ⟶ Z} {E : Y ⟶ Y} (h1 : E ≫ dg.adjoint j ≫ j = E)
    (h2 : dg.adjoint j ≫ j ≫ E = E) :
    dg.adjoint s ≫ E ≫ s = dg.adjoint (j ≫ s) ≫ (j ≫ E ≫ dg.adjoint j) ≫ (j ≫ s) := by
  rw [dg.adjoint_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h1]

/-- A product cut by a range under `jᴴ j`, conjugated by `s`, is the product carried to `j` conjugated by `j s`. -/
theorem mul_lift {X Y Z : 𝒞} {j : X ⟶ Y} {s : Y ⟶ Z} {E : Y ⟶ Y} (h1 : E ≫ dg.adjoint j ≫ j = E)
    (h2 : dg.adjoint j ≫ j ≫ E = E) {μ : Y ⊗ Y ⟶ Y} (hμ1 : (E ⊗ₘ E) ≫ μ = μ) (hμ2 : μ ≫ E = μ) (a : ℂ) :
    a • ((dg.adjoint s ⊗ₘ dg.adjoint s) ≫ μ ≫ s) =
      a • ((dg.adjoint (j ≫ s) ⊗ₘ dg.adjoint (j ≫ s)) ≫ ((j ⊗ₘ j) ≫ μ ≫ dg.adjoint j) ≫ (j ≫ s)) := by
  have k1 : ((dg.adjoint j ≫ j) ⊗ₘ (dg.adjoint j ≫ j)) ≫ μ = μ := by
    conv_lhs => rw [← hμ1]
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [h2, hμ1]
  have k2 : μ ≫ dg.adjoint j ≫ j = μ := by
    conv_lhs => rw [← hμ2]
    rw [Category.assoc, h1, hμ2]
  have e : (dg.adjoint (j ≫ s) ⊗ₘ dg.adjoint (j ≫ s)) ≫ ((j ⊗ₘ j) ≫ μ ≫ dg.adjoint j) ≫ (j ≫ s) =
      (dg.adjoint s ⊗ₘ dg.adjoint s) ≫ (((dg.adjoint j ≫ j) ⊗ₘ (dg.adjoint j ≫ j)) ≫ μ) ≫ dg.adjoint j ≫ j ≫ s := by
    rw [dg.adjoint_comp]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  rw [e, k1, reassoc_of% k2]

/-- **The range projection of a section passing a crossing makes the crossing natural along the section** for its
compression. -/
theorem natural_of_rule {U W : 𝒞} {ι : U ⟶ W} {r : W ⟶ U} (hι : ι ≫ r = 𝟙 U) {pW : U ⊗ W ⟶ W ⊗ U}
    (hrule : (U ◁ (r ≫ ι)) ≫ pW = pW ≫ ((r ≫ ι) ▷ U)) :
    (U ◁ ι) ≫ pW = ((U ◁ ι) ≫ pW ≫ (r ▷ U)) ≫ (ι ▷ U) := by
  have e : U ◁ ι = (U ◁ ι) ≫ (U ◁ (r ≫ ι)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hι, Category.id_comp]
  simp only [Category.assoc, ← comp_whiskerRight]
  conv_lhs => rw [e]
  rw [Category.assoc, hrule]

/-- `cutCross_mul` for a projection `Π = r e ι` and a product `M = a (r ⊗ r) μ ι` given by equations. -/
theorem cutCross_mul_of {U W : 𝒞} {ι : U ⟶ W} {r : W ⟶ U} (hι : ι ≫ r = 𝟙 U) {pW : U ⊗ W ⟶ W ⊗ U}
    {pU : U ⊗ U ⟶ U ⊗ U} (hn : (U ◁ ι) ≫ pW = pU ≫ (ι ▷ U)) {c : W ⊗ W ⟶ W ⊗ W}
    (hc : ((r ≫ ι) ▷ W) ≫ c = (r ▷ W) ≫ pW ≫ (W ◁ ι)) {e : U ⟶ U} {μ : U ⊗ U ⟶ U}
    (hμ : (e ⊗ₘ e) ≫ pU ≫ μ = (e ⊗ₘ e) ≫ μ) (a : ℂ) {Pj : W ⟶ W} {M : W ⊗ W ⟶ W} (hPj : Pj = r ≫ e ≫ ι)
    (hM : M = a • ((r ⊗ₘ r) ≫ μ ≫ ι)) : (Pj ⊗ₘ Pj) ≫ c ≫ M = (Pj ⊗ₘ Pj) ≫ M := by
  subst hPj hM
  exact cutCross_mul hι hn hc hμ a

end DaggerCuts

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.GMulY Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.RFY Notation.CrossY_2

/-! ### The code of each probe on its total-zero lift -/

/-- **The code projection of a probe carried to its total-zero lift**, `u e uᴴ`. -/
def codeLiftE (k : Bool) : (Y.codeLifts (.inr k)).range ⟶ (Y.codeLifts (.inr k)).range :=
  Y.codeLiftIncl k ≫ (GEY) k ≫ (EDagY).adjoint (Y.codeLiftIncl k)

/-- **The cut product of the code of a probe carried to its total-zero lift**, `(u ⊗ u) m uᴴ`. -/
def codeLiftMul (k : Bool) :
    (Y.codeLifts (.inr k)).range ⊗ (Y.codeLifts (.inr k)).range ⟶ (Y.codeLifts (.inr k)).range :=
  (Y.codeLiftIncl k ⊗ₘ Y.codeLiftIncl k) ≫ (GMulY) k ≫ (EDagY).adjoint (Y.codeLiftIncl k)

/-- **The self-crossing of the total-zero lift of a probe is absorbed by the product of its code on the range**
(Lemma 15.17): `(e ⊗ e) c_(X,X) m = (e ⊗ e) m` for the code projection `e` and product `m` carried to the lift `X`. -/
def CodeSelfAbsorb (k : Bool) : Prop :=
  (Y.codeLiftE k ⊗ₘ Y.codeLiftE k) ≫ (CrossY) (.inr k) (.inr k) ≫ Y.codeLiftMul k =
    (Y.codeLiftE k ⊗ₘ Y.codeLiftE k) ≫ Y.codeLiftMul k

/-! ### The lift word in the word of the realization list -/

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

/-- **The inclusion of the lift word into the word of the realization list of the grade code**, `ι_w = j ι`. -/
abbrev gradeLiftAnchor := Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom

/-- The inclusion of the lift word into the word of the realization list is an isometry. -/
theorem gradeLiftAnchor_iso : Y.gradeLiftAnchor Hd ≫ (EDagY).adjoint (Y.gradeLiftAnchor Hd) = 𝟙 _ :=
  comp_iso_of Y.gradeLiftIncl_iso (Y.sortIota_iso _)

/-- The word of a tree of letters at the cell, in the ambient. -/
abbrev selfTreeObj (x : WireTree) := Detectors.Alpha.aread (LObjY) ((RY).evalTree x).obj

/-- **The passage of the word of the two total-zero lifts through a tree of letters**, cabled from the letters. -/
def gradeLiftTreeCab (x : WireTree) :
    ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗ Y.selfTreeObj x ⟶
      Y.selfTreeObj x ⊗ ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) :=
  WireTree.rec (motive := fun x => ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
      Y.selfTreeObj x ⟶ Y.selfTreeObj x ⊗ ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range))
    ((ρ_ _).hom ≫ (λ_ _).inv) (fun b => (Y.gradeLiftPass b).map)
    (fun x y cx cy => (α_ _ _ _).inv ≫ (cx ▷ Y.selfTreeObj y) ≫ (α_ _ _ _).hom ≫ (Y.selfTreeObj x ◁ cy) ≫
      (α_ _ _ _).inv) x

/-- **The passage of the grade code through a letter, cut by `ι_wᴴ ι_w`, is the passage of the lift word carried along
`ι_w`.** -/
theorem gradeSortPass_liftCut (b : Bool) :
    (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd) ▷ (ExtCY).letter b) ≫
        (Y.sortPass (Y.gradeSortCode Hd) b).hom.hom =
      ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ▷ (ExtCY).letter b) ≫ (Y.gradeLiftPass b).map ≫
        ((ExtCY).letter b ◁ Y.gradeLiftAnchor Hd) := by
  have hn : (Y.gradeLiftInclW Hd ▷ (ExtCY).letter b) ≫ ((Y.gradeSortCode Hd).Pw.pass b).map =
      (Y.gradeLiftPass b).map ≫ ((ExtCY).letter b ◁ Y.gradeLiftInclW Hd) := Y.gradeLift_objNatural b
  exact letter_liftCut (Y.sortIota_iso _) hn (Y.sortPass_hom_hom _ b)

/-- **The cable of the grade code through a tree of letters, cut by `ι_wᴴ ι_w`, is the cable of the lift word carried
along `ι_w`.** -/
theorem gradeCab_liftCut (x : WireTree) :
    (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd) ▷ Y.selfTreeObj x) ≫
        ((RY).cab (Y.sortPass (Y.gradeSortCode Hd)) x).hom.hom =
      ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ▷ Y.selfTreeObj x) ≫ Y.gradeLiftTreeCab x ≫
        (Y.selfTreeObj x ◁ Y.gradeLiftAnchor Hd) := by
  induction x with
  | unit => exact conjCab_nil
  | letter b => exact Y.gradeSortPass_liftCut Hd b
  | tensor x y ihx ihy => exact cutCab_tensor (Y.gradeLiftAnchor_iso Hd) ihx ihy

/-- **The crossing of the lift word through itself**, compressed from its passage through the realization word of the
grade code. -/
def gradeLiftSelf :
    ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⟶
      ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) :=
  (_ ◁ Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) ≫
    ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ▷ _)

/-- **The unscaled product of the grade code carried to the lift word**, `(j ⊗ j) μ₀ jᴴ`. -/
def gradeLiftMul :
    ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⟶
      (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range :=
  (Y.gradeLiftInclW Hd ⊗ₘ Y.gradeLiftInclW Hd) ≫ Y.gradeMul₀.hom ≫ (EDagY).adjoint (Y.gradeLiftInclW Hd)

/-- The unscaled product of the grade code is cut by its projection on the inputs. -/
theorem gradeMul₀_tensorE : (Y.gradeE ⊗ₘ Y.gradeE) ≫ Y.gradeMul₀.hom = Y.gradeMul₀.hom :=
  congrArg InducedCategory.Hom.hom (CellWordCode.tensor_mul Y.gradeWordCode)

/-- The unscaled product of the grade code lands in the range of its projection. -/
theorem gradeMul₀_E : Y.gradeMul₀.hom ≫ Y.gradeE = Y.gradeMul₀.hom :=
  congrArg InducedCategory.Hom.hom (CellWordCode.mul_proj Y.gradeWordCode)

/-- The projection of the grade code on the word of its realization list is `ι_wᴴ e_w ι_w`. -/
theorem gradeSortProj_lift :
    (Y.sortProj (Y.gradeSortCode Hd)).hom.hom =
      (EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftProj ≫ Y.gradeLiftAnchor Hd :=
  (Y.sortProj_hom_hom _).trans (proj_lift (E := Y.gradeE) Y.gradeE_pdd Y.pdd_gradeE)

/-- The scaled product of a code on the word of its realization list, `a (ιᴴ ⊗ ιᴴ) μ ι`. -/
theorem sortMul_hom_hom (c : Y.CellSortCode) :
    (Y.sortMul c).hom.hom = c.K.a • (((EDagY).adjoint (Y.sortIota c).hom ⊗ₘ (EDagY).adjoint (Y.sortIota c).hom) ≫
      c.mu.hom ≫ (Y.sortIota c).hom) :=
  rfl

/-- The scaled product of the grade code on the word of its realization list is `a ι_wᴴ ⊗ ι_wᴴ μ' ι_w`. -/
theorem gradeSortMul_lift :
    (Y.sortMul (Y.gradeSortCode Hd)).hom.hom =
      (Y.gradeSortCode Hd).K.a • (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ⊗ₘ
        (EDagY).adjoint (Y.gradeLiftAnchor Hd)) ≫ Y.gradeLiftMul Hd ≫ Y.gradeLiftAnchor Hd) :=
  (Y.sortMul_hom_hom _).trans (mul_lift (E := Y.gradeE) Y.gradeE_pdd Y.pdd_gradeE Y.gradeMul₀_tensorE Y.gradeMul₀_E _)

/-- **The passage of the grade code through its own word fixes its product on the range** (for Lemma 15.17):
cut by `ι_wᴴ ι_w`, the cable of the passages of the grade code through the letters of its realization list is the cable
of the lift word carried along `ι_w`; when the range projection of `ι_w` passes that cable, it is natural along `ι_w`
for the crossing of the lift word through itself, and when this crossing fixes the carried product on the range of
`e_w`, the passage of the code fixes its product on the range. -/
theorem gradeSortCode_selfPassMul_of
    (hrule : (_ ◁ ((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd)) ≫
        Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) =
      Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))) ≫
        (((EDagY).adjoint (Y.gradeLiftAnchor Hd) ≫ Y.gradeLiftAnchor Hd) ▷ _))
    (hcomm : (Y.gradeLiftProj ⊗ₘ Y.gradeLiftProj) ≫ Y.gradeLiftSelf Hd ≫ Y.gradeLiftMul Hd =
      (Y.gradeLiftProj ⊗ₘ Y.gradeLiftProj) ≫ Y.gradeLiftMul Hd) :
    (Y.gradeSortCode Hd).SelfPassMul := by
  unfold CellSortCode.SelfPassMul
  apply ObjectProperty.hom_ext
  apply InducedCategory.hom_ext
  change ((Y.sortProj (Y.gradeSortCode Hd)).hom.hom ⊗ₘ (Y.sortProj (Y.gradeSortCode Hd)).hom.hom) ≫
      ((RY).cab (Y.sortPass (Y.gradeSortCode Hd)) (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd)))).hom.hom ≫
        (Y.sortMul (Y.gradeSortCode Hd)).hom.hom =
    ((Y.sortProj (Y.gradeSortCode Hd)).hom.hom ⊗ₘ (Y.sortProj (Y.gradeSortCode Hd)).hom.hom) ≫
      (Y.sortMul (Y.gradeSortCode Hd)).hom.hom
  exact cutCross_mul_of (Y.gradeLiftAnchor_iso Hd) (natural_of_rule (Y.gradeLiftAnchor_iso Hd) hrule)
    (Y.gradeCab_liftCut Hd _) hcomm _ (Y.gradeSortProj_lift Hd) (Y.gradeSortMul_lift Hd)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
