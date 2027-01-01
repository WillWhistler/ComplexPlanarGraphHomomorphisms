module

public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentTwo
public import SymPlGH.Evaluation.Odd.Chains.MateCable
public import SymPlGH.Evaluation.Odd.Chains.DescentPadding
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation

/-!
# The padding change of two letters (Lemma 15.16)

See Lemma 15.16 (`χ^*` applied to the adjacent `M P`, and the mate of `χ`
through `Mᵛ` applied to the adjacent `P Mᵛ`, for a word in `P`), with the two-letter descent of
`ProbeDescentTwo`.

* `padLeftMap₂ χ W H : (M ((X X) W)) H → D (D ((M W) H))`: the left padding change of two letters through
  a passage `χ : D M → M X`, on the first letter, then on the second, in any monoidal dagger category;
  `padRightMap₂ χ' M W : (M (W (X X))) H → (((M W) H) D) D`: the right padding change through a passage
  `χ' : H D → X H`, on the second letter, then on the first (`padRightMap₂_eq`: through the inverse of the
  cable `mateCable χ' χ'`), and `padRightMap₂_probe`;
* at a descended probe: `padLeftMap₂_eq` writes the left change through `χ = chiL` by `split₂`, and
  `padLeftMap₂_descend₂` shows that it carries `1_M (descend₂ (g ⊗ 1_M) ⊗ 1_W) 1_H` to `g ⊗ 1` for a map
  `g` of the two letters commuting with the cabled host passage; `passCable_descend₂`,
  `mateCable_descend₂`: the cables of `χ` and of its mate intertwine `g` with the descent, and
  `padRightMap₂_descend₂`: the right change carries `1_M (1_W ⊗ descend₂ (g ⊗ 1_M)) 1_H` to `1 ⊗ g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section PadMaps₂

variable (d) {D M X : C}

/-- **The left padding change of two letters** `(M ⊗ ((X ⊗ X) ⊗ W)) ⊗ H → D ⊗ (D ⊗ ((M ⊗ W) ⊗ H))`
through a passage `χ : D ⊗ M → M ⊗ X`: the change of the first letter, then of the second. -/
def padLeftMap₂ (χ : D ⊗ M ⟶ M ⊗ X) (W H : C) :
    (M ⊗ ((X ⊗ X) ⊗ W)) ⊗ H ⟶ D ⊗ (D ⊗ ((M ⊗ W) ⊗ H)) :=
  ((M ◁ (α_ X X W).hom) ▷ H) ≫ padLeftMap d χ (X ⊗ W) H ≫ (D ◁ padLeftMap d χ W H)

variable {H : C}

/-- **The right padding change of two letters** `(M ⊗ (W ⊗ (X ⊗ X))) ⊗ H → (((M ⊗ W) ⊗ H) ⊗ D) ⊗ D`
through a passage `χ' : H ⊗ D → X ⊗ H`: the change of the second letter, then of the first. -/
def padRightMap₂ (χ' : H ⊗ D ⟶ X ⊗ H) (M W : C) :
    (M ⊗ (W ⊗ (X ⊗ X))) ⊗ H ⟶ (((M ⊗ W) ⊗ H) ⊗ D) ⊗ D :=
  ((M ◁ (α_ W X X).inv) ▷ H) ≫ padRightMap d χ' M (W ⊗ X) ≫ (padRightMap d χ' M W ▷ D)

/-- The two-letter right padding change is the inverse of the cable of the passage between coherence
isomorphisms. -/
theorem padRightMap₂_eq (χ' : H ⊗ D ⟶ X ⊗ H) (M W : C) :
    padRightMap₂ d χ' M W = (α_ M (W ⊗ (X ⊗ X)) H).hom ≫ (M ◁ (α_ W (X ⊗ X) H).hom) ≫
      (α_ M W ((X ⊗ X) ⊗ H)).inv ≫ ((M ⊗ W) ◁ d.adjoint (mateCable χ' χ')) ≫
      (α_ (M ⊗ W) H (D ⊗ D)).inv ≫ (α_ ((M ⊗ W) ⊗ H) D D).inv := by
  rw [adjoint_mateCable]
  simp only [padRightMap₂, padRightMap]
  monoidal

/-- **The two-letter right padding change carries a map of the probe letters to a map of the cut letters**
when the inverse cable of the passage intertwines them. -/
theorem padRightMap₂_probe (χ' : H ⊗ D ⟶ X ⊗ H) {g : D ⊗ D ⟶ D ⊗ D} {φ : X ⊗ X ⟶ X ⊗ X}
    (hc : (φ ▷ H) ≫ d.adjoint (mateCable χ' χ') = d.adjoint (mateCable χ' χ') ≫ (H ◁ g)) (M W : C) :
    ((M ◁ (W ◁ φ)) ▷ H) ≫ padRightMap₂ d χ' M W =
      padRightMap₂ d χ' M W ≫ (α_ ((M ⊗ W) ⊗ H) D D).hom ≫ (((M ⊗ W) ⊗ H) ◁ g) ≫
        (α_ ((M ⊗ W) ⊗ H) D D).inv := by
  have e : ((M ◁ (W ◁ φ)) ▷ H) ≫ (α_ M (W ⊗ (X ⊗ X)) H).hom ≫ (M ◁ (α_ W (X ⊗ X) H).hom) ≫
      (α_ M W ((X ⊗ X) ⊗ H)).inv ≫ ((M ⊗ W) ◁ d.adjoint (mateCable χ' χ')) =
      (α_ M (W ⊗ (X ⊗ X)) H).hom ≫ (M ◁ (α_ W (X ⊗ X) H).hom) ≫ (α_ M W ((X ⊗ X) ⊗ H)).inv ≫
        ((M ⊗ W) ◁ ((φ ▷ H) ≫ d.adjoint (mateCable χ' χ'))) := by monoidal
  rw [padRightMap₂_eq, reassoc_of% e, hc]
  monoidal

end PadMaps₂

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The two-letter padding change is the two-letter Morita factor between coherence isomorphisms. -/
theorem padLeftMap₂_eq (W H : C) :
    padLeftMap₂ d X.chiL W H = ((α_ A.M (X.P ⊗ X.P) W).inv ▷ H) ≫ ((X.split₂ ▷ W) ▷ H) ≫
      ((α_ X.DF.obj (X.DF.obj ⊗ A.M) W).hom ▷ H) ≫ ((X.DF.obj ◁ (α_ X.DF.obj A.M W).hom) ▷ H) ≫
      (α_ X.DF.obj (X.DF.obj ⊗ (A.M ⊗ W)) H).hom ≫ (X.DF.obj ◁ (α_ X.DF.obj (A.M ⊗ W) H).hom) := by
  simp only [padLeftMap₂, padLeftMap, split₂]
  monoidal

/-- **The two-letter padding change carries the descent to the map of the two letters.** -/
theorem padLeftMap₂_descend₂ (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) (W H : C) :
    ((A.M ◁ (X.descend₂ (X.letters₂ g) ▷ W)) ▷ H) ≫ padLeftMap₂ d X.chiL W H =
      padLeftMap₂ d X.chiL W H ≫ (α_ X.DF.obj X.DF.obj ((A.M ⊗ W) ⊗ H)).inv ≫ (g ▷ ((A.M ⊗ W) ⊗ H)) ≫
        (α_ X.DF.obj X.DF.obj ((A.M ⊗ W) ⊗ H)).hom := by
  have hG : X.ActComm₂ (X.letters₂ g) := X.actComm₂_of_hostComm₂ hg
  have wd := X.whiskerLeft_descend₂ he hG
  have key : (A.M ◁ X.descend₂ (X.letters₂ g)) ≫ X.split₂ = X.split₂ ≫ X.letters₂ g := by
    rw [wd]; simp only [Category.assoc]
    rw [X.split₂_unitary.2, Category.comp_id]
  rw [padLeftMap₂_eq]
  have e1 : ((A.M ◁ (X.descend₂ (X.letters₂ g) ▷ W)) ▷ H) ≫ ((α_ A.M (X.P ⊗ X.P) W).inv ▷ H) =
      ((α_ A.M (X.P ⊗ X.P) W).inv ▷ H) ≫ (((A.M ◁ X.descend₂ (X.letters₂ g)) ▷ W) ▷ H) := by
    rw [← comp_whiskerRight, associator_inv_naturality_middle, comp_whiskerRight]
  have e2 : (((A.M ◁ X.descend₂ (X.letters₂ g)) ▷ W) ▷ H) ≫ ((X.split₂ ▷ W) ▷ H) =
      ((X.split₂ ▷ W) ▷ H) ≫ ((X.letters₂ g ▷ W) ▷ H) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, key, comp_whiskerRight, comp_whiskerRight]
  rw [reassoc_of% e1, reassoc_of% e2]
  unfold letters₂
  monoidal

/-- The cable of `χ` through the two letters is the inverse of the two-letter Morita factor. -/
theorem passCable_chi : passCable X.chiL X.chiL = (α_ X.DF.obj X.DF.obj A.M).hom ≫ d.adjoint X.split₂ := by
  simp only [passCable, split₂, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    d.adjoint_associator, adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]

/-- **The cable of `χ` intertwines a map of the two letters with its descent.** -/
theorem passCable_descend₂ (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) :
    (g ▷ A.M) ≫ passCable X.chiL X.chiL = passCable X.chiL X.chiL ≫ (A.M ◁ X.descend₂ (X.letters₂ g)) := by
  have hG : X.ActComm₂ (X.letters₂ g) := X.actComm₂_of_hostComm₂ hg
  rw [passCable_chi, X.whiskerLeft_descend₂ he hG]
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint X.split₂) X.split₂, X.split₂_unitary.2, Category.id_comp]
  unfold letters₂
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **The cable of the mate of `χ` intertwines a map of the two letters with its descent.** -/
theorem mateCable_descend₂ (he : A.EvNorm) (hsd : A.SnakeDual)
    {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    (A.Md ◁ g) ≫ mateCable (evMate X.chiL) (evMate X.chiL) =
      mateCable (evMate X.chiL) (evMate X.chiL) ≫ (X.descend₂ (X.letters₂ g) ▷ A.Md) := by
  rw [← EndAlgebra.evMate_passCable hs hsd, ← evMate_comp_left, X.passCable_descend₂ he hg,
    evMate_comp_right]

/-- **The inverse cable of the mate of `χ` intertwines the descent with the map of the two letters.** -/
theorem mateCableAdj_descend₂ (he : A.EvNorm) (hsd : A.SnakeDual)
    {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    (X.descend₂ (X.letters₂ g) ▷ A.Md) ≫ d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) =
      d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) ≫ (A.Md ◁ g) := by
  have c := X.mateCable_descend₂ he hsd hg
  have u := mateCable_unitary (evMate_chi_unitary X hsd he) (evMate_chi_unitary X hsd he)
  calc (X.descend₂ (X.letters₂ g) ▷ A.Md) ≫ d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL))
      = (d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) ≫ mateCable (evMate X.chiL) (evMate X.chiL)) ≫
          (X.descend₂ (X.letters₂ g) ▷ A.Md) ≫ d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) := by
        rw [u.2, Category.id_comp]
    _ = d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) ≫
          ((A.Md ◁ g) ≫ mateCable (evMate X.chiL) (evMate X.chiL)) ≫
          d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) := by
        rw [c]; simp only [Category.assoc]
    _ = d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) ≫ (A.Md ◁ g) := by
        rw [Category.assoc, u.1, Category.comp_id]

/-- **The two-letter right padding change carries the descent to the map of the two letters.** -/
theorem padRightMap₂_descend₂ (he : A.EvNorm) (hsd : A.SnakeDual)
    {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) (W : C) :
    ((A.M ◁ (W ◁ X.descend₂ (X.letters₂ g))) ▷ A.Md) ≫ padRightMap₂ d (evMate X.chiL) A.M W =
      padRightMap₂ d (evMate X.chiL) A.M W ≫ (α_ ((A.M ⊗ W) ⊗ A.Md) X.DF.obj X.DF.obj).hom ≫
        (((A.M ⊗ W) ⊗ A.Md) ◁ g) ≫ (α_ ((A.M ⊗ W) ⊗ A.Md) X.DF.obj X.DF.obj).inv :=
  padRightMap₂_probe d (evMate X.chiL) (X.mateCableAdj_descend₂ he hsd hg) A.M W

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
