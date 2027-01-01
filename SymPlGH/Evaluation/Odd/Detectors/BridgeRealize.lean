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
# A bridge through an anchored range, read through the realization of the lifted word (Lemma 15.17)

Lemma 15.17 (the passages of the codes through the letters are those of the lifts, carried
along the anchored range), Lemma 15.16 (the anchored realizations).

A projection `E` on `U` is the anchored range `ι = k ≫ K` of a range `k` (with `k ≫ kh = 𝟙`, `kh ≫ k = e`) of an
object `L` realized in `U` by an isometry `K` (`K ≫ Kh = 𝟙`), so `E = r ≫ ι` with `r = Kh ≫ kh`. A crossing `c` of
`U` through `T` cut by `E` and bridged to the compression `(k ▷ T) ≫ P ≫ (T ◁ kh)` of passages `P` of `L` is
bridged, with `U` as its own realization (`r = ι = E`), to the passages of `L` read in `U`,
`(Kh ▷ T) ≫ P ≫ (T ◁ K)` (`cutBridge_realize`). With `U` as the realization of both ranges, the double crossing of the
compressions in `twoPair_of_bridges` reduces to the double crossing `(Q ⊗ Q') l (Q' ⊗ Q) l' (Q ⊗ Q') = Q ⊗ Q'` on
projections `Q ≥ E`, `Q' ≥ E'`, the ranges of the lifted words (`projDouble_of_core`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A bridge through an anchored range is a bridge through the realization of the lifted word**
(Lemma 15.17). -/
theorem cutBridge_realize {U T L R : C} {E : U ⟶ U} {K : L ⟶ U} {Kh : U ⟶ L} {k : R ⟶ L} {kh : L ⟶ R}
    {e : L ⟶ L} (hK : K ≫ Kh = 𝟙 L) (hk : k ≫ kh = 𝟙 R) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E)
    {c : U ⊗ T ⟶ T ⊗ U} {P : L ⊗ T ⟶ T ⊗ L}
    (hc : (E ▷ T) ≫ c = (E ▷ T) ≫ ((Kh ≫ kh) ▷ T) ≫ ((k ▷ T) ≫ P ≫ (T ◁ kh)) ≫ (T ◁ (k ≫ K)) ≫ (T ◁ E)) :
    (E ▷ T) ≫ c = (E ▷ T) ≫ (E ▷ T) ≫ ((Kh ▷ T) ≫ P ≫ (T ◁ K)) ≫ (T ◁ E) ≫ (T ◁ E) := by
  have hee : e ≫ e = e := by rw [← hke, Category.assoc, ← Category.assoc k, hk, Category.id_comp]
  have hE' : Kh ≫ e ≫ K = E := by rw [← hE, ← hke]; simp only [Category.assoc]
  -- `E ≫ Kh = Kh ≫ e` and `K ≫ E = e ≫ K`
  have h1 : E ≫ Kh = Kh ≫ e := by rw [← hE', Category.assoc, Category.assoc, hK, Category.comp_id]
  have h2 : K ≫ E = e ≫ K := by rw [← hE', ← Category.assoc, hK, Category.id_comp]
  have hEE : E ≫ E = E := by
    calc E ≫ E = (Kh ≫ e ≫ K) ≫ E := by rw [hE']
      _ = E := by rw [Category.assoc, Category.assoc, h2, ← Category.assoc e, hee, hE']
  have a1 : E ≫ Kh ≫ kh ≫ k = Kh ≫ e := by rw [hke, reassoc_of% h1, hee]
  have a2 : E ≫ E ≫ Kh = Kh ≫ e := by rw [reassoc_of% hEE, h1]
  have b1 : kh ≫ k ≫ K ≫ E = e ≫ K := by rw [reassoc_of% hke, h2, reassoc_of% hee]
  have b2 : K ≫ E ≫ E = e ≫ K := by rw [hEE, h2]
  have L : (E ▷ T) ≫ ((Kh ≫ kh) ▷ T) ≫ ((k ▷ T) ≫ P ≫ (T ◁ kh)) ≫ (T ◁ (k ≫ K)) ≫ (T ◁ E) =
      ((E ≫ Kh ≫ kh ≫ k) ▷ T) ≫ P ≫ (T ◁ (kh ≫ k ≫ K ≫ E)) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have R' : (E ▷ T) ≫ (E ▷ T) ≫ ((Kh ▷ T) ≫ P ≫ (T ◁ K)) ≫ (T ◁ E) ≫ (T ◁ E) =
      ((E ≫ E ≫ Kh) ▷ T) ≫ P ≫ (T ◁ (K ≫ E ≫ E)) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hc, L, R', a1, a2, b1, b2]

end SymPlGH.Evaluation.Odd.Detectors
