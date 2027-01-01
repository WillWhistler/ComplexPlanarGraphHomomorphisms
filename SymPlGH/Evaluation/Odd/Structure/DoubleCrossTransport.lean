module

public import Mathlib.CategoryTheory.Monoidal.Category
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
# The double crossing of two lift words carried along a partial isometry of one word (Section 15)

See Section 15.

In a monoidal category, let a range `Q` on `G`, passages `U` of the first word through a second word `T` with range
`Q_T`, and a reverse passage `l`, satisfy the double-crossing identity `(Q ⊗ Q_T) U (Q_T ⊗ Q) l (Q ⊗ Q_T) = Q ⊗ Q_T`.

* `doubleCross_transport_left`: the identity holds for the range `wᴴ Q w` and the passages `(wᴴ ▷ T) U (T ◁ w)` carried
  along `w : G → G'` with `Q w wᴴ = Q = w wᴴ Q`, when the reverse passage through `G'` and the one through `G` are
  related by `(T ◁ w) l' = l (w ▷ T)`;
* `doubleCross_transport_right`: it holds for the range `w'ᴴ Q_T w'` of the second word carried along `w' : T → T'`,
  with the passages through `T'` related to those through `T` by `(G ◁ w') U' = U (w' ▷ G)` and the reverse passage
  `(w'ᴴ ▷ G) l (G ◁ w')`;
* `compressed_passage_natural`: passages compressed by an isometry are natural for a map of the passed objects.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The double crossing carried along a partial isometry of the first word.** -/
theorem doubleCross_transport_left {G G' T : C} (w : G ⟶ G') (wa : G' ⟶ G) (Q : G ⟶ G) (QT : T ⟶ T)
    (U : G ⊗ T ⟶ T ⊗ G) (l : T ⊗ G ⟶ G ⊗ T) (l' : T ⊗ G' ⟶ G' ⊗ T)
    (h1 : Q ≫ w ≫ wa = Q) (h2 : w ≫ wa ≫ Q = Q) (R : (T ◁ w) ≫ l' = l ≫ (w ▷ T))
    (core : (Q ⊗ₘ QT) ≫ U ≫ (QT ⊗ₘ Q) ≫ l ≫ (Q ⊗ₘ QT) = Q ⊗ₘ QT) :
    ((wa ≫ Q ≫ w) ⊗ₘ QT) ≫ ((wa ▷ T) ≫ U ≫ (T ◁ w)) ≫ (QT ⊗ₘ (wa ≫ Q ≫ w)) ≫ l' ≫
        ((wa ≫ Q ≫ w) ⊗ₘ QT) = (wa ≫ Q ≫ w) ⊗ₘ QT := by
  have e1 : ((wa ≫ Q ≫ w) ⊗ₘ QT) ≫ (wa ▷ T) = (wa ▷ T) ≫ (Q ⊗ₘ QT) := by
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight]
    have e : (wa ≫ Q ≫ w) ≫ wa = wa ≫ Q := by simp only [Category.assoc, h1]
    rw [e, comp_whiskerRight, ← Category.assoc, whisker_exchange, Category.assoc, tensorHom_def']
  have e2 : (T ◁ w) ≫ (QT ⊗ₘ (wa ≫ Q ≫ w)) ≫ l' = (QT ⊗ₘ Q) ≫ l ≫ (w ▷ T) := by
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2,
      MonoidalCategory.whiskerLeft_comp_assoc, R, tensorHom_def]
    simp only [Category.assoc]
  have e3 : (w ▷ T) ≫ ((wa ≫ Q ≫ w) ⊗ₘ QT) = (Q ⊗ₘ QT) ≫ (w ▷ T) := by
    rw [tensorHom_def, ← Category.assoc, ← comp_whiskerRight, reassoc_of% h2, comp_whiskerRight, Category.assoc,
      ← whisker_exchange, tensorHom_def]
    simp only [Category.assoc]
  have fin : (wa ▷ T) ≫ (Q ⊗ₘ QT) ≫ (w ▷ T) = (wa ≫ Q ≫ w) ⊗ₘ QT := by
    rw [tensorHom_def, tensorHom_def, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, e3, reassoc_of% core, fin]

/-- **The double crossing carried along a partial isometry of the second word.** -/
theorem doubleCross_transport_right {G T T' : C} (w : T ⟶ T') (wa : T' ⟶ T) (Q : G ⟶ G) (QT : T ⟶ T)
    (U : G ⊗ T ⟶ T ⊗ G) (U' : G ⊗ T' ⟶ T' ⊗ G) (l : T ⊗ G ⟶ G ⊗ T)
    (h1 : QT ≫ w ≫ wa = QT) (h2 : w ≫ wa ≫ QT = QT) (N : (G ◁ w) ≫ U' = U ≫ (w ▷ G))
    (core : (Q ⊗ₘ QT) ≫ U ≫ (QT ⊗ₘ Q) ≫ l ≫ (Q ⊗ₘ QT) = Q ⊗ₘ QT) :
    (Q ⊗ₘ (wa ≫ QT ≫ w)) ≫ U' ≫ ((wa ≫ QT ≫ w) ⊗ₘ Q) ≫ ((wa ▷ G) ≫ l ≫ (G ◁ w)) ≫
        (Q ⊗ₘ (wa ≫ QT ≫ w)) = Q ⊗ₘ (wa ≫ QT ≫ w) := by
  have e1 : (Q ⊗ₘ (wa ≫ QT ≫ w)) ≫ U' = (G ◁ wa) ≫ (Q ⊗ₘ QT) ≫ U ≫ (w ▷ G) := by
    rw [tensorHom_def, tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [N, ← whisker_exchange_assoc]
  have e2 : (w ▷ G) ≫ ((wa ≫ QT ≫ w) ⊗ₘ Q) ≫ (wa ▷ G) = (QT ⊗ₘ Q) := by
    rw [tensorHom_def', tensorHom_def']
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
    have e : w ≫ (wa ≫ QT ≫ w) ≫ wa = QT := by
      simp only [Category.assoc]
      rw [reassoc_of% h2, h1]
    rw [e]
  have e3 : (G ◁ w) ≫ (Q ⊗ₘ (wa ≫ QT ≫ w)) = (Q ⊗ₘ QT) ≫ (G ◁ w) := by
    rw [tensorHom_def', tensorHom_def', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% h2,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange]
    simp only [Category.assoc]
  have fin : (G ◁ wa) ≫ (Q ⊗ₘ QT) ≫ (G ◁ w) = Q ⊗ₘ (wa ≫ QT ≫ w) := by
    rw [tensorHom_def', tensorHom_def', MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, e3, reassoc_of% core, fin]

/-- **Passages compressed by an isometry are natural for a map of the passed objects** when the uncompressed passages
are: `(L ◁ ψ) P' = P (ψ ▷ L)` gives the square for `(Kh ▷ T) P (T ◁ K)`. -/
theorem compressed_passage_natural {U L T T' : C} {K : L ⟶ U} {Kh : U ⟶ L} {P : L ⊗ T ⟶ T ⊗ L}
    {P' : L ⊗ T' ⟶ T' ⊗ L} {ψ : T ⟶ T'} (hP : (L ◁ ψ) ≫ P' = P ≫ (ψ ▷ L)) :
    (U ◁ ψ) ≫ ((Kh ▷ T') ≫ P' ≫ (T' ◁ K)) = ((Kh ▷ T) ≫ P ≫ (T ◁ K)) ≫ (ψ ▷ U) := by
  rw [whisker_exchange_assoc, reassoc_of% hP]
  simp only [Category.assoc]
  rw [whisker_exchange]

end SymPlGH.Evaluation.Odd.Structure
