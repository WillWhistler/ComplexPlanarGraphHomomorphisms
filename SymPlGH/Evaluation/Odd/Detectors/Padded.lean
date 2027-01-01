module

public import SymPlGH.Evaluation.Odd.Detectors.Faithful

/-!
# The projection and anchor rules through the padded ordinary passages (Lemma 15.16)

The proof of Lemma 15.16 for (a)–(b): Density neutrality for `X` and `t_f`, unbent by the genuine mate,
gives the density law `r^+_(T')(1 ⊗ f^+) = (f^+ ⊗ U_f) r^+_T` on the ordinary spaces of the padded
passage. For a projection J,
J^+ (x) U_J = J^+ (x) U_J^2 by composing
with itself, so U_J = 1. For an anchor, `h^+ ⊗ U_f = h^+ ⊗ I` after cancellation, so `U_f` is
the identity on the supported position; with `U_f = 1` on that range, the density law is a
relative identity, and cancelling the common passages through `M` on the input and through `H` on the
output leaves the required identity tensored by `1_M` and `1_H`, which cancel (Lemma 15.16).

* `natural_of_projection_relation`, `natural_of_anchor_relation`: the two cancellations for single
  passages in any ℂ-linear monoidal dagger category, with the faithfulness of the tensor factor as
  hypothesis.
* `PaddedReading`: a family of carriers `obj i` of the opened category with passages `r i` of `X`,
  their padded ordinary spaces `Z i` in `Coord` with the ordinary passages `ro i` of the padded
  object `Xo`, the padding `f ↦ f⁺` (multiplicative, nonzero on nonzero maps: the faithful pads of
  Lemma 15.17) and an injective reading of the squares `X ⊗ obj i → obj j ⊗ X` by the padded squares
  (Lemma 15.16, the cancellation of `1_M` and `1_H`).
* `PaddedReading.projectionRule`, `PaddedReading.anchorRule`: Lemma 15.16 in the opened category
  from the density law on the padded ordinary passages. The faithfulness of the tensor factor is used
  only in `Coord` (`coord_tensorFaithful`), where it holds for every nonzero map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
  LiftDagger

universe u v

section Single

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {X : C}

/-- **The projection cancellation** (Lemma 15.16): from `r(1 ⊗ J) = (J ⊗ U) r` with `J` idempotent,
`U^* U = 1` and `J ⊗ (·)` faithful on `X`, `r(1 ⊗ J) = (J ⊗ 1) r`. -/
theorem natural_of_projection_relation {T : C} (r : Passage d X T) {J : T ⟶ T} (idem : J ≫ J = J)
    {U : X ⟶ X} (hUU : d.adjoint U ≫ U = 𝟙 X)
    (e : (X ◁ J) ≫ r.map = r.map ≫ (J ▷ X) ≫ (T ◁ U)) (faithful : TensorFaithful J X) :
    (X ◁ J) ≫ r.map = r.map ≫ (J ▷ X) := by
  have sq : r.map ≫ (J ▷ X) ≫ (T ◁ U) = r.map ≫ (J ▷ X) ≫ (T ◁ (U ≫ U)) := by
    calc r.map ≫ (J ▷ X) ≫ (T ◁ U) = (X ◁ J) ≫ r.map := e.symm
      _ = (X ◁ J) ≫ (X ◁ J) ≫ r.map := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, idem]
      _ = r.map ≫ (J ▷ X) ≫ ((T ◁ U) ≫ (J ▷ X)) ≫ (T ◁ U) := by
          rw [e, ← Category.assoc, e]; simp only [Category.assoc]
      _ = r.map ≫ (J ▷ X) ≫ (T ◁ (U ≫ U)) := by
          simp only [Category.assoc]
          rw [reassoc_of% (whisker_exchange J U), ← comp_whiskerRight_assoc, idem,
            MonoidalCategory.whiskerLeft_comp]
  have sq' : (J ▷ X) ≫ (T ◁ U) = (J ▷ X) ≫ (T ◁ (U ≫ U)) := by
    have := congrArg (fun k => d.adjoint r.map ≫ k) sq
    simpa only [← Category.assoc, r.unitary_right, Category.id_comp] using this
  have UU : U = U ≫ U := faithful.cancel sq'
  have U1 : U = 𝟙 X := by
    calc U = (d.adjoint U ≫ U) ≫ U := by rw [hUU, Category.id_comp]
      _ = d.adjoint U ≫ U := by rw [Category.assoc, ← UU]
      _ = 𝟙 X := hUU
  rw [e, U1, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **The anchor cancellation** (Lemma 15.16): from `r'(1 ⊗ f) = (f ⊗ U) r` and an anchor `g f = h`
with `g`, `h` intertwined, and `h ⊗ (·)` faithful on `X`, `r'(1 ⊗ f) = (f ⊗ 1) r`. -/
theorem natural_of_anchor_relation {Z T T' : C} (r₀ : Passage d X Z) (r : Passage d X T)
    (r' : Passage d X T') {f : T ⟶ T'} {g : Z ⟶ T} {h : Z ⟶ T'} (anchor : g ≫ f = h)
    (hg : (X ◁ g) ≫ r.map = r₀.map ≫ (g ▷ X)) (hh : (X ◁ h) ≫ r'.map = r₀.map ≫ (h ▷ X))
    {U : X ⟶ X} (e : (X ◁ f) ≫ r'.map = r.map ≫ (f ▷ X) ≫ (T' ◁ U))
    (faithful : TensorFaithful h X) : (X ◁ f) ≫ r'.map = r.map ≫ (f ▷ X) := by
  have key : r₀.map ≫ (h ▷ X) ≫ (T' ◁ U) = r₀.map ≫ (h ▷ X) := by
    calc r₀.map ≫ (h ▷ X) ≫ (T' ◁ U)
        = r₀.map ≫ (g ▷ X) ≫ (f ▷ X) ≫ (T' ◁ U) := by
          rw [← anchor, comp_whiskerRight, Category.assoc]
      _ = (X ◁ g) ≫ (X ◁ f) ≫ r'.map := by
          rw [e]; simp only [← Category.assoc]; rw [← hg]
      _ = r₀.map ≫ (h ▷ X) := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, anchor]; exact hh
  have key' : (h ▷ X) ≫ (T' ◁ U) = h ▷ X := by
    have := congrArg (fun k => d.adjoint r₀.map ≫ k) key
    simpa only [← Category.assoc, r₀.unitary_right, Category.id_comp] using this
  have U1 := eq_one_of_tensor faithful key'
  rw [e, U1, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end Single

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **The padded ordinary passages** of a family of carriers (the padding in the proof of Lemma 15.16,
passage). -/
structure PaddedReading {ι : Type} (X : C) (obj : ι → C) (r : ∀ i, Passage d X (obj i)) where
  /-- The padded ordinary spaces of `X` and of the carriers. -/
  Xo : Coord
  Z : ι → Coord
  /-- The ordinary passages. -/
  ro : ∀ i, Passage Coord.dagger Xo (Z i)
  /-- The padding `f ↦ f⁺ = 1_M f 1_H`. -/
  pad : ∀ {i j}, (obj i ⟶ obj j) → (Z i ⟶ Z j)
  pad_comp : ∀ {i j k} (f : obj i ⟶ obj j) (g : obj j ⟶ obj k), pad (f ≫ g) = pad f ≫ pad g
  /-- The pads are faithful (Lemma 15.17). -/
  pad_ne : ∀ {i j} (f : obj i ⟶ obj j), f ≠ 0 → pad f ≠ 0
  /-- The reading of squares by padded squares, injective (Lemma 15.16). -/
  readSq : ∀ {i j}, (X ⊗ obj i ⟶ obj j ⊗ X) → (Xo ⊗ Z i ⟶ Z j ⊗ Xo)
  readSq_injective : ∀ {i j}, Function.Injective (readSq (i := i) (j := j))
  read_left : ∀ {i j} (f : obj i ⟶ obj j),
    readSq ((X ◁ f) ≫ (r j).map) = (Xo ◁ pad f) ≫ (ro j).map
  read_right : ∀ {i j} (f : obj i ⟶ obj j),
    readSq ((r i).map ≫ (f ▷ X)) = (ro i).map ≫ (pad f ▷ Xo)

namespace PaddedReading

variable {ι : Type} {X : C} {obj : ι → C} {r : ∀ i, Passage d X (obj i)}
  (Pd : PaddedReading X obj r)

/-- The density law of the proof of Lemma 15.16 for one map on the padded ordinary passages. -/
def Relation {i j : ι} (f : obj i ⟶ obj j) : Prop :=
  ∃ U : Pd.Xo ⟶ Pd.Xo, Coord.dagger.adjoint U ≫ U = 𝟙 Pd.Xo ∧
    (Pd.Xo ◁ Pd.pad f) ≫ (Pd.ro j).map = (Pd.ro i).map ≫ (Pd.pad f ▷ Pd.Xo) ≫ (Pd.Z j ◁ U)

/-- Naturality in the opened category from naturality of the padded passages. -/
theorem natural_of_padded {i j : ι} (f : obj i ⟶ obj j)
    (h : (Pd.Xo ◁ Pd.pad f) ≫ (Pd.ro j).map = (Pd.ro i).map ≫ (Pd.pad f ▷ Pd.Xo)) :
    (X ◁ f) ≫ (r j).map = (r i).map ≫ (f ▷ X) :=
  Pd.readSq_injective (by rw [Pd.read_left, Pd.read_right, h])

/-- **(Lemma 15.16) by the padded route.** -/
theorem projectionRule {i : ι} {J : obj i ⟶ obj i} (idem : J ≫ J = J) (hJ : J ≠ 0)
    (rel : Pd.Relation J) : (X ◁ J) ≫ (r i).map = (r i).map ≫ (J ▷ X) := by
  obtain ⟨U, hUU, e⟩ := rel
  apply Pd.natural_of_padded
  exact natural_of_projection_relation (Pd.ro i) (by rw [← Pd.pad_comp, idem]) hUU e
    (coord_tensorFaithful (Pd.pad_ne J hJ) Pd.Xo)

/-- **(Lemma 15.16) by the padded route.** -/
theorem anchorRule {k i j : ι} {f : obj i ⟶ obj j} {g : obj k ⟶ obj i} {h : obj k ⟶ obj j}
    (anchor : g ≫ f = h) (hh0 : h ≠ 0)
    (hg : (X ◁ g) ≫ (r i).map = (r k).map ≫ (g ▷ X))
    (hh : (X ◁ h) ≫ (r j).map = (r k).map ≫ (h ▷ X)) (rel : Pd.Relation f) :
    (X ◁ f) ≫ (r j).map = (r i).map ≫ (f ▷ X) := by
  obtain ⟨U, -, e⟩ := rel
  have hg' : (Pd.Xo ◁ Pd.pad g) ≫ (Pd.ro i).map = (Pd.ro k).map ≫ (Pd.pad g ▷ Pd.Xo) := by
    rw [← Pd.read_left, ← Pd.read_right, hg]
  have hh' : (Pd.Xo ◁ Pd.pad h) ≫ (Pd.ro j).map = (Pd.ro k).map ≫ (Pd.pad h ▷ Pd.Xo) := by
    rw [← Pd.read_left, ← Pd.read_right, hh]
  apply Pd.natural_of_padded
  exact natural_of_anchor_relation (Pd.ro k) (Pd.ro i) (Pd.ro j)
    (by rw [← Pd.pad_comp, anchor]) hg' hh' e (coord_tensorFaithful (Pd.pad_ne h hh0) Pd.Xo)

end PaddedReading

end SymPlGH.Evaluation.Odd.Detectors
