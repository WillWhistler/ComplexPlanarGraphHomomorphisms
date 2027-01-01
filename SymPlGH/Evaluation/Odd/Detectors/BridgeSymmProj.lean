module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Bridges of cut crossings through realized ranges (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for the lifts), Lemma 15.17 (the
crossings of the codes on their ranges are the crossings of the lifts, between independent slot pairs).

Here the range of a projection `E` on `W` is realized inside another object `M` by maps `r : W ⟶ M`, `ι : M ⟶ W` with
`r ≫ ι = E`, `E ≫ r = r`, `ι ≫ E = ι`; then `P := ι ≫ r` is an idempotent on `M`, with `r ≫ P = r` and `P ≫ ι = ι`.

* `cutBridge_mixed`: a crossing `c` of `W` through `W'` cut by `E` at its input and bridged to a family of crossings
  `l_T` of `M` through `T` is, cut by `E` and by a second such projection `E'` on `W'`, the bridged crossing
  `(r ⊗ r') ≫ l_(M') ≫ (ι' ⊗ ι)`, as soon as `l_(W')` is natural for `E'` and for `ι'`.
* `cut_symm_of_projBridge`: cut crossings bridged to crossings `l`, `l'` of the realizations that are mutually inverse
  on the idempotents `P`, `P'` are mutually inverse on the ranges.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The bridge of a cut crossing cut on both sides by realized ranges** (Lemma 15.17). -/
theorem cutBridge_mixed {W W' M M' : C} {E : W ⟶ W} {E' : W' ⟶ W'} {r : W ⟶ M} {ι : M ⟶ W} {r' : W' ⟶ M'}
    {ι' : M' ⟶ W'} (hrE : E ≫ r = r) (hιE : ι ≫ E = ι) (hE' : r' ≫ ι' = E')
    (hιE' : ι' ≫ E' = ι') {c : W ⊗ W' ⟶ W' ⊗ W} {l : M ⊗ W' ⟶ W' ⊗ M} {m : M ⊗ M' ⟶ M' ⊗ M}
    (hc : (E ▷ W') ≫ c = (E ▷ W') ≫ (r ▷ W') ≫ l ≫ (W' ◁ ι) ≫ (W' ◁ E))
    (hlE : (M ◁ E') ≫ l = l ≫ (E' ▷ M)) (hlι : (M ◁ ι') ≫ l = m ≫ (ι' ▷ M)) :
    (E ⊗ₘ E') ≫ c ≫ (E' ⊗ₘ E) = (r ⊗ₘ r') ≫ m ≫ (ι' ⊗ₘ ι) := by
  have hEE' : E' ≫ E' = E' := by
    calc E' ≫ E' = (r' ≫ ι') ≫ E' := by rw [hE']
      _ = E' := by rw [Category.assoc, hιE', hE']
  have hrr : E ≫ r = r := hrE
  have s1 : (W ◁ E') ≫ (E ▷ W') ≫ (r ▷ W') = (r ▷ W') ≫ (M ◁ E') := by
    rw [← comp_whiskerRight, hrr, whisker_exchange]
  have s2 : (E' ▷ M) ≫ (W' ◁ ι) ≫ (W' ◁ E) ≫ (E' ⊗ₘ E) = (E' ▷ M) ≫ (W' ◁ ι) := by
    calc (E' ▷ M) ≫ (W' ◁ ι) ≫ (W' ◁ E) ≫ (E' ⊗ₘ E)
        = (E' ▷ M) ≫ (W' ◁ (ι ≫ E)) ≫ (E' ▷ W) ≫ (W' ◁ E) := by
          rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
      _ = (E' ▷ M) ≫ ((W' ◁ ι) ≫ (E' ▷ W)) ≫ (W' ◁ E) := by rw [hιE]; simp only [Category.assoc]
      _ = ((E' ≫ E') ▷ M) ≫ (W' ◁ (ι ≫ E)) := by
          rw [whisker_exchange, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
      _ = (E' ▷ M) ≫ (W' ◁ ι) := by rw [hEE', hιE]
  have s3 : l ≫ (E' ▷ M) = (M ◁ r') ≫ m ≫ (ι' ▷ M) := by
    rw [← hlE, ← hE', MonoidalCategory.whiskerLeft_comp, Category.assoc, hlι]
  calc (E ⊗ₘ E') ≫ c ≫ (E' ⊗ₘ E)
      = (W ◁ E') ≫ ((E ▷ W') ≫ c) ≫ (E' ⊗ₘ E) := by rw [tensorHom_def']; simp only [Category.assoc]
    _ = ((W ◁ E') ≫ (E ▷ W') ≫ (r ▷ W')) ≫ l ≫ ((W' ◁ ι) ≫ (W' ◁ E) ≫ (E' ⊗ₘ E)) := by
        rw [hc]; simp only [Category.assoc]
    _ = (r ▷ W') ≫ ((M ◁ E') ≫ l) ≫ (W' ◁ ι) ≫ (W' ◁ E) ≫ (E' ⊗ₘ E) := by
        rw [s1]; simp only [Category.assoc]
    _ = (r ▷ W') ≫ l ≫ ((E' ▷ M) ≫ (W' ◁ ι) ≫ (W' ◁ E) ≫ (E' ⊗ₘ E)) := by
        rw [hlE]; simp only [Category.assoc]
    _ = (r ▷ W') ≫ (l ≫ (E' ▷ M)) ≫ (W' ◁ ι) := by rw [s2]; simp only [Category.assoc]
    _ = (r ⊗ₘ r') ≫ m ≫ (ι' ⊗ₘ ι) := by
        rw [s3, tensorHom_def, tensorHom_def]; simp only [Category.assoc]

/-- **Cut crossings bridged to crossings of the realizations that are mutually inverse on the idempotents are mutually
inverse on the ranges** (Section 15). -/
theorem cut_symm_of_projBridge {W W' M M' : C} {E : W ⟶ W} {E' : W' ⟶ W'} {r : W ⟶ M} {ι : M ⟶ W}
    {r' : W' ⟶ M'} {ι' : M' ⟶ W'} (hE : r ≫ ι = E) (hrE : E ≫ r = r) (hιE : ι ≫ E = ι) (hE' : r' ≫ ι' = E')
    (hrE' : E' ≫ r' = r') (hιE' : ι' ≫ E' = ι') {c : W ⊗ W' ⟶ W' ⊗ W} {c' : W' ⊗ W ⟶ W ⊗ W'}
    {l : M ⊗ M' ⟶ M' ⊗ M} {l' : M' ⊗ M ⟶ M ⊗ M'}
    (hc : (E ⊗ₘ E') ≫ c ≫ (E' ⊗ₘ E) = (r ⊗ₘ r') ≫ l ≫ (ι' ⊗ₘ ι))
    (hc' : (E' ⊗ₘ E) ≫ c' ≫ (E ⊗ₘ E') = (r' ⊗ₘ r) ≫ l' ≫ (ι ⊗ₘ ι'))
    (hl : ((ι' ≫ r') ⊗ₘ (ι ≫ r)) ≫ l' ≫ ((ι ≫ r) ⊗ₘ (ι' ≫ r')) ≫ l ≫ ((ι' ≫ r') ⊗ₘ (ι ≫ r)) =
      (ι' ≫ r') ⊗ₘ (ι ≫ r)) :
    ((E' ⊗ₘ E) ≫ c' ≫ (E ⊗ₘ E')) ≫ ((E ⊗ₘ E') ≫ c ≫ (E' ⊗ₘ E)) = E' ⊗ₘ E := by
  have rP : r ≫ ι ≫ r = r := by rw [← Category.assoc, hE, hrE]
  have rP' : r' ≫ ι' ≫ r' = r' := by rw [← Category.assoc, hE', hrE']
  have Pι : (ι ≫ r) ≫ ι = ι := by rw [Category.assoc, hE, hιE]
  have Pι' : (ι' ≫ r') ≫ ι' = ι' := by rw [Category.assoc, hE', hιE']
  rw [hc, hc']
  calc ((r' ⊗ₘ r) ≫ l' ≫ (ι ⊗ₘ ι')) ≫ ((r ⊗ₘ r') ≫ l ≫ (ι' ⊗ₘ ι))
      = (r' ⊗ₘ r) ≫ (((ι' ≫ r') ⊗ₘ (ι ≫ r)) ≫ l' ≫ ((ι ≫ r) ⊗ₘ (ι' ≫ r')) ≫ l ≫ ((ι' ≫ r') ⊗ₘ (ι ≫ r))) ≫
          (ι' ⊗ₘ ι) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, rP, rP', Pι, Pι']
    _ = E' ⊗ₘ E := by
        rw [hl, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, rP, rP', hE, hE']
end SymPlGH.Evaluation.Odd.Detectors
