module

public import Mathlib.CategoryTheory.Monoidal.Category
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
# The algebra of the product chart of two exterior actions

Lemma 15.17 (the operator algebra of a piece: the neutral left action of `T_i` and the
neutral right action of `T_j` turned to the left by the passage, the two actions satisfying the middle crossing
relation; the product chart is multiplicative and both units map to the supported unit).

In a monoidal category, let a host `H` with block cuts `Q_i`, `Q_j` act on an object `Y` on the left by `L` and on
the right by `R`, with a passage `P` of `H` through `Y` and a self-crossing `S` of `H`. The right action turned to the
left by the passage of the block `j` is `T = (Q_j ▷ Y) P R`.

* `TwoActions.turned_mul`: `T` is a module for the product `m Q_j` of the block, from the module law of `R` for the
  braided-opposite product, its passage square, the involutive self-crossing and the product square of the passage;
* `TwoActions.turned_interchange`: the middle crossing relation `(1 ⊗ L) T = (B ⊗ 1)(1 ⊗ T) L` with `B` the crossing of
  the two blocks, from the passage square of `L` and the commutation of the two actions;
* `TwoActions.whole_mul`: then `(1 ⊗ T) L` is a module for the twisted product of the two blocks
  (`TwoActions.twist`), and `TwoActions.whole_unit` its unit acts as the reader;
* `TwoActions.twist_cuts`: the twist of the record cut by the blocks is the twist of the cut crossing.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.TwoActions

open CategoryTheory MonoidalCategory

universe u w

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] {H Y : C}

/-- **The turned right action is a module for the product of the block** (Lemma 15.17: the right action of `T_j`
turned to the left by the passage). With `T = Q r̄` the cut passage followed by the right action, the passage square of
the right action for the vacuum itself, the module law of the right action for the braided-opposite product
`S (Q ⊗ Q) m Q`, the involutive self-crossing, the product square of the passage and the block cut commuting with the
product, `T` is a left module for `m Q`. -/
theorem turned_mul {Q : H ⟶ H} {M : H ⊗ H ⟶ H} {S : H ⊗ H ⟶ H ⊗ H} {P : H ⊗ Y ⟶ Y ⊗ H} {Rr : Y ⊗ H ⟶ Y}
    (hQQ : Q ≫ Q = Q) (h_rq : (Y ◁ Q) ≫ Rr = Rr) (hPQ : (Q ▷ Y) ≫ P = P ≫ (Y ◁ Q))
    (hpass : (H ◁ Rr) ≫ P =
      (α_ H Y H).inv ≫ (P ▷ H) ≫ (α_ Y H H).hom ≫ (Y ◁ S) ≫ (α_ Y H H).inv ≫ (Rr ▷ H))
    (hmul : (Y ◁ (S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q)) ≫ Rr = (α_ Y H H).inv ≫ (Rr ▷ H) ≫ Rr)
    (hSS : S ≫ S ≫ (Q ⊗ₘ Q) = Q ⊗ₘ Q)
    (hPmul : (M ▷ Y) ≫ P =
      (α_ H H Y).hom ≫ (H ◁ P) ≫ (α_ H Y H).inv ≫ (P ▷ H) ≫ (α_ Y H H).hom ≫ (Y ◁ M))
    (hQM : (Q ⊗ₘ Q) ≫ M = M ≫ Q) :
    ((M ≫ Q) ▷ Y) ≫ ((Q ▷ Y) ≫ P ≫ Rr) =
      (α_ H H Y).hom ≫ (H ◁ ((Q ▷ Y) ≫ P ≫ Rr)) ≫ ((Q ▷ Y) ≫ P ≫ Rr) := by
  have hQY : (Q ▷ Y) ≫ (Q ▷ Y) = Q ▷ Y := by rw [← comp_whiskerRight, hQQ]
  have hRr : (Rr ▷ H) ≫ Rr = (α_ Y H H).hom ≫ (Y ◁ (S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q)) ≫ Rr := by
    rw [hmul, Iso.hom_inv_id_assoc]
  have hSM : S ≫ S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q = M ≫ Q := by
    calc S ≫ S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q = (S ≫ S ≫ (Q ⊗ₘ Q)) ≫ M ≫ Q := by simp only [Category.assoc]
      _ = M ≫ Q := by rw [hSS, ← Category.assoc, hQM, Category.assoc, hQQ]
  have key : ((M ≫ Q) ▷ Y) ≫ P ≫ Rr = (M ▷ Y) ≫ P ≫ Rr := by
    rw [comp_whiskerRight, Category.assoc, reassoc_of% hPQ, h_rq]
  have hL : ((M ≫ Q) ▷ Y) ≫ ((Q ▷ Y) ≫ P ≫ Rr) = (M ▷ Y) ≫ P ≫ Rr := by
    rw [comp_whiskerRight, Category.assoc, reassoc_of% hQY, reassoc_of% hPQ, h_rq]
  rw [hL]
  symm
  calc (α_ H H Y).hom ≫ (H ◁ ((Q ▷ Y) ≫ P ≫ Rr)) ≫ ((Q ▷ Y) ≫ P ≫ Rr)
      = 𝟙 _ ⊗≫ (H ◁ (Q ▷ Y)) ⊗≫ (H ◁ P) ⊗≫ ((H ◁ Rr) ≫ (Q ▷ Y)) ⊗≫ P ⊗≫ Rr := by
        monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ (Q ▷ Y)) ⊗≫ ((H ◁ P) ≫ (Q ▷ (Y ⊗ H))) ⊗≫ ((H ◁ Rr) ≫ P) ⊗≫ Rr := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ (Q ▷ Y)) ≫ (Q ▷ (H ⊗ Y))) ⊗≫ (H ◁ P) ⊗≫ (P ▷ H) ⊗≫ (Y ◁ S) ⊗≫
          ((Rr ▷ H) ≫ Rr) := by
        rw [whisker_exchange Q P, hpass]
        monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ (Q ▷ Y)) ≫ (Q ▷ (H ⊗ Y))) ⊗≫ (H ◁ P) ⊗≫ (P ▷ H) ⊗≫
          (Y ◁ (S ≫ S ≫ (Q ⊗ₘ Q) ≫ M ≫ Q)) ⊗≫ Rr := by
        rw [hRr]
        monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ (Q ▷ Y)) ≫ (Q ▷ (H ⊗ Y))) ⊗≫ ((H ◁ P) ⊗≫ (P ▷ H) ⊗≫ (Y ◁ M)) ⊗≫
          ((Y ◁ Q) ≫ Rr) := by
        rw [hSM]
        monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ (Q ▷ Y)) ≫ (Q ▷ (H ⊗ Y))) ⊗≫ ((M ▷ Y) ≫ P) ⊗≫ Rr := by
        rw [h_rq, hPmul]
        monoidal
    _ = (((H ◁ Q) ≫ (Q ▷ H)) ▷ Y) ≫ (M ▷ Y) ≫ P ≫ Rr := by
        monoidal
    _ = ((M ≫ Q) ▷ Y) ≫ P ≫ Rr := by
        rw [← tensorHom_def', ← comp_whiskerRight_assoc, hQM]
    _ = (M ▷ Y) ≫ P ≫ Rr := key

/-- **The turned right action and the left action satisfy the middle crossing relation** (Lemma 15.17: by
naturality at the original left action): passing the block
of the turned action through the reader after the left action is the crossing of the two blocks followed by the two
actions in the other order. -/
theorem turned_interchange {Qi Qj : H ⟶ H} {S : H ⊗ H ⟶ H ⊗ H} {P : H ⊗ Y ⟶ Y ⊗ H} {L : H ⊗ Y ⟶ Y}
    {Rr : Y ⊗ H ⟶ Y} (h_lq : (Qi ▷ Y) ≫ L = L) (hQQ : Qj ≫ Qj = Qj)
    (hpassL : (H ◁ L) ≫ P =
      (α_ H H Y).inv ≫ (S ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ P) ≫ (α_ H Y H).inv ≫ (L ▷ H))
    (hcomm : (L ▷ H) ≫ Rr = (α_ H Y H).hom ≫ (H ◁ Rr) ≫ L)
    (hSQj : (Qj ▷ H) ≫ S = S ≫ (H ◁ Qj)) (hSQi : (H ◁ Qi) ≫ S = S ≫ (Qi ▷ H)) :
    (H ◁ L) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) =
      (α_ H H Y).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ≫ L := by
  have hQY : (Qj ▷ Y) ≫ (Qj ▷ Y) = Qj ▷ Y := by rw [← comp_whiskerRight, hQQ]
  have hX : (Qj ⊗ₘ Qi) ≫ S = S ≫ (H ◁ Qj) ≫ (Qi ▷ H) := by
    rw [tensorHom_def, Category.assoc, hSQi, ← Category.assoc, hSQj, Category.assoc]
  have eL : (H ◁ L) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) =
      𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ⊗≫ L := by
    calc (H ◁ L) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) = (Qj ▷ (H ⊗ Y)) ≫ ((H ◁ L) ≫ P) ≫ Rr := by
          rw [whisker_exchange_assoc, Category.assoc]
      _ = 𝟙 _ ⊗≫ (((Qj ▷ H) ≫ S) ▷ Y) ⊗≫ (H ◁ P) ⊗≫ ((L ▷ H) ≫ Rr) := by
          rw [hpassL]
          monoidal
      _ = 𝟙 _ ⊗≫ ((S ≫ (H ◁ Qj)) ▷ Y) ⊗≫ (H ◁ P) ⊗≫ (H ◁ Rr) ⊗≫ L := by
          rw [hcomm, hSQj]
          monoidal
      _ = 𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ⊗≫ L := by
          monoidal
  have eR : (α_ H H Y).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ≫ L =
      𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ⊗≫ L := by
    calc (α_ H H Y).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ≫ L
        = 𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ (Qj ▷ Y)) ⊗≫ ((Qi ▷ (H ⊗ Y)) ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr))) ⊗≫ L := by
          rw [hX]
          monoidal
      _ = 𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ ((Qj ▷ Y) ≫ (Qj ▷ Y) ≫ P ≫ Rr)) ⊗≫ ((Qi ▷ Y) ≫ L) := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (S ▷ Y) ⊗≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ⊗≫ L := by
          rw [reassoc_of% hQY, h_lq]
  rw [eL, eR]

/-- **The action of the twisted product of two blocks** (Lemma 15.17: moving the image of the second action
through the image of the first in a product is the middle crossing in the product of their domain): when `L` is a
module for `M_i`, `T` a module for `M_j` and they satisfy the middle crossing relation for `B`, the composite
`(1 ⊗ T) L` is a module for the twisted product `twist B (M_i ⊗ M_j)`. -/
theorem whole_mul {Mi Mj : H ⊗ H ⟶ H} {BX : H ⊗ H ⟶ H ⊗ H} {L T : H ⊗ Y ⟶ Y}
    (hL : (Mi ▷ Y) ≫ L = (α_ H H Y).hom ≫ (H ◁ L) ≫ L)
    (hT : (Mj ▷ Y) ≫ T = (α_ H H Y).hom ≫ (H ◁ T) ≫ T)
    (hLT : (H ◁ L) ≫ T = (α_ H H Y).inv ≫ (BX ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ T) ≫ L) :
    ((((α_ H H (H ⊗ H)).hom ≫ (H ◁ ((α_ H H H).inv ≫ (BX ▷ H) ≫ (α_ H H H).hom)) ≫
        (α_ H H (H ⊗ H)).inv) ≫ (Mi ⊗ₘ Mj)) ▷ Y) ≫ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) =
      (α_ (H ⊗ H) (H ⊗ H) Y).hom ≫ ((H ⊗ H) ◁ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L)) ≫
        ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) := by
  have eL : ((((α_ H H (H ⊗ H)).hom ≫ (H ◁ ((α_ H H H).inv ≫ (BX ▷ H) ≫ (α_ H H H).hom)) ≫
        (α_ H H (H ⊗ H)).inv) ≫ (Mi ⊗ₘ Mj)) ▷ Y) ≫ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) =
      𝟙 _ ⊗≫ (H ◁ ((BX ▷ (H ⊗ Y)) ≫ ((H ⊗ H) ◁ T))) ⊗≫ (H ◁ (H ◁ T)) ⊗≫ (H ◁ L) ⊗≫ L := by
    simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc Mi T, hL, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, hT]
    monoidal
  have eR : (α_ (H ⊗ H) (H ⊗ H) Y).hom ≫ ((H ⊗ H) ◁ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L)) ≫
        ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) =
      𝟙 _ ⊗≫ (H ◁ (((H ⊗ H) ◁ T) ≫ (BX ▷ Y))) ⊗≫ (H ◁ (H ◁ T)) ⊗≫ (H ◁ L) ⊗≫ L := by
    calc (α_ (H ⊗ H) (H ⊗ H) Y).hom ≫ ((H ⊗ H) ◁ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L)) ≫
          ((α_ H H Y).hom ≫ (H ◁ T) ≫ L)
        = 𝟙 _ ⊗≫ (H ◁ (H ◁ (H ◁ T))) ⊗≫ (H ◁ ((H ◁ L) ≫ T)) ⊗≫ L := by
          monoidal
      _ = _ := by
          rw [hLT]
          monoidal
  rw [eL, eR, whisker_exchange]

/-- **The twist of two copies of a pair of blocks**: the crossing `B` of the second block of the first copy with
the first block of the second copy. -/
def twist (BX : H ⊗ H ⟶ H ⊗ H) : (H ⊗ H) ⊗ (H ⊗ H) ⟶ (H ⊗ H) ⊗ (H ⊗ H) :=
  (α_ H H (H ⊗ H)).hom ≫ (H ◁ ((α_ H H H).inv ≫ (BX ▷ H) ≫ (α_ H H H).hom)) ≫ (α_ H H (H ⊗ H)).inv

/-- **The twist of the record cut by the blocks** is the twist of the cut crossing after the cuts of the inputs: the
block cuts after the crossing are absorbed by the crossing, those before it by the cuts of the inputs. -/
theorem twist_cuts {Qi Qj : H ⟶ H} {S : H ⊗ H ⟶ H ⊗ H} (hi : Qi ≫ Qi = Qi) (hj : Qj ≫ Qj = Qj)
    (hSo : S ≫ (Qi ⊗ₘ Qj) = (Qj ⊗ₘ Qi) ≫ S) :
    ((Qi ⊗ₘ Qj) ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (α_ H H (H ⊗ H)).hom ≫
      (Qi ⊗ₘ ((Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫
        ((Qi ⊗ₘ Qj) ⊗ₘ Qj) ≫ (α_ H H H).hom)) ≫
      (Qi ⊗ₘ (Qi ⊗ₘ (Qj ⊗ₘ Qj))) ≫ (α_ H H (H ⊗ H)).inv =
    ((Qi ⊗ₘ Qj) ⊗ₘ (Qi ⊗ₘ Qj)) ≫ twist ((Qj ⊗ₘ Qi) ≫ S) := by
  have hji : (Qj ⊗ₘ Qi) ≫ (Qj ⊗ₘ Qi) = Qj ⊗ₘ Qi := by rw [tensorHom_comp_tensorHom, hi, hj]
  have hBin : (Qj ⊗ₘ Qi) ≫ ((Qj ⊗ₘ Qi) ≫ S) = (Qj ⊗ₘ Qi) ≫ S := by rw [← Category.assoc, hji]
  have hBout : ((Qj ⊗ₘ Qi) ≫ S) ≫ (Qi ⊗ₘ Qj) = (Qj ⊗ₘ Qi) ≫ S := by
    rw [Category.assoc, hSo, ← Category.assoc, hji]
  have hA : (Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (Qj ⊗ₘ (Qi ⊗ₘ Qj)) = Qj ⊗ₘ (Qi ⊗ₘ Qj) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hi, hj]
  have hT3 : (Qi ⊗ₘ (Qj ⊗ₘ Qj)) ≫ (Qi ⊗ₘ (Qj ⊗ₘ Qj)) = Qi ⊗ₘ (Qj ⊗ₘ Qj) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hi, hj]
  have hinner : (Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ ((Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫
        ((Qi ⊗ₘ Qj) ⊗ₘ Qj) ≫ (α_ H H H).hom) ≫ (Qi ⊗ₘ (Qj ⊗ₘ Qj)) =
      (α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫ (α_ H H H).hom := by
    simp only [Category.assoc]
    rw [reassoc_of% hA, associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, hBin, hj,
      associator_naturality_assoc, hT3, ← associator_naturality, tensorHom_comp_tensorHom_assoc, hBout, hj]
  have houter : (Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ ((α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ▷ H) ≫ (α_ H H H).hom) =
      (α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫ (α_ H H H).hom := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hBin, Category.comp_id]
  have eL : ((Qi ⊗ₘ Qj) ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (α_ H H (H ⊗ H)).hom ≫
      (Qi ⊗ₘ ((Qj ⊗ₘ (Qi ⊗ₘ Qj)) ≫ (α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫
        ((Qi ⊗ₘ Qj) ⊗ₘ Qj) ≫ (α_ H H H).hom)) ≫
      (Qi ⊗ₘ (Qi ⊗ₘ (Qj ⊗ₘ Qj))) ≫ (α_ H H (H ⊗ H)).inv =
      (α_ H H (H ⊗ H)).hom ≫ (Qi ⊗ₘ ((α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫ (α_ H H H).hom)) ≫
        (α_ H H (H ⊗ H)).inv := by
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hi, hi,
      Category.assoc, hinner]
  have eR : ((Qi ⊗ₘ Qj) ⊗ₘ (Qi ⊗ₘ Qj)) ≫ twist ((Qj ⊗ₘ Qi) ≫ S) =
      (α_ H H (H ⊗ H)).hom ≫ (Qi ⊗ₘ ((α_ H H H).inv ≫ (((Qj ⊗ₘ Qi) ≫ S) ⊗ₘ Qj) ≫ (α_ H H H).hom)) ≫
        (α_ H H (H ⊗ H)).inv := by
    unfold twist
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, houter]
  rw [eL, eR]

/-- **The unit of the twisted product acts as the reader** (Lemma 15.17: both units map to the supported unit):
the units of the two blocks act as the reader through the two actions, the unit of the second block passing the
letter as the identity. -/
theorem whole_unit {Qi Qj : H ⟶ H} {Ui Uj : 𝟙_ C ⟶ H} {Θ : Y ⟶ Y} {P : H ⊗ Y ⟶ Y ⊗ H} {L : H ⊗ Y ⟶ Y}
    {Rr : Y ⊗ H ⟶ Y} (hUi : Ui ≫ Qi = Ui) (hUj : Uj ≫ Qj = Uj) (hLΘ : (Qi ⊗ₘ Θ) ≫ L = L)
    (hRΘ : (Θ ⊗ₘ Qj) ≫ Rr = Rr) (hLU : (λ_ Y).inv ≫ (Ui ▷ Y) ≫ L = Θ)
    (hRU : (ρ_ Y).inv ≫ (Y ◁ Uj) ≫ Rr = Θ)
    (hPU : (Uj ▷ Y) ≫ P = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ Uj)) :
    (((λ_ (𝟙_ C)).inv ≫ (Ui ⊗ₘ Uj)) ⊗ₘ Θ) ≫ ((α_ H H Y).hom ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ≫ L) =
      (λ_ Y).hom ≫ Θ := by
  have hT : (Uj ⊗ₘ Θ) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) = (λ_ Y).hom ≫ Θ := by
    calc (Uj ⊗ₘ Θ) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) = (𝟙_ C ◁ Θ) ≫ ((Uj ▷ Y) ≫ P) ≫ Rr := by
          rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, hUj, Category.assoc]
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Θ ▷ 𝟙_ C) ≫ (Y ◁ (Uj ≫ Qj)) ≫ Rr := by
          rw [hPU, hUj]
          monoidal
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ Uj) ≫ (Θ ⊗ₘ Qj) ≫ Rr := by
          rw [whiskerLeft_comp]
          simp only [Category.assoc]
          rw [← whisker_exchange_assoc, ← tensorHom_def_assoc]
      _ = (λ_ Y).hom ≫ Θ := by
          rw [hRΘ, hRU]
  have hL : (Ui ⊗ₘ ((λ_ Y).hom ≫ Θ)) ≫ L = (Ui ⊗ₘ (λ_ Y).hom) ≫ L := by
    rw [← hUi, ← Category.comp_id (λ_ Y).hom, ← tensorHom_comp_tensorHom, Category.assoc, Category.comp_id, hLΘ,
      hUi]
  calc (((λ_ (𝟙_ C)).inv ≫ (Ui ⊗ₘ Uj)) ⊗ₘ Θ) ≫ ((α_ H H Y).hom ≫ (H ◁ ((Qj ▷ Y) ≫ P ≫ Rr)) ≫ L)
      = ((λ_ (𝟙_ C)).inv ▷ Y) ≫ (α_ _ _ _).hom ≫ (Ui ⊗ₘ ((Uj ⊗ₘ Θ) ≫ ((Qj ▷ Y) ≫ P ≫ Rr))) ≫ L := by
        have e : (((λ_ (𝟙_ C)).inv ≫ (Ui ⊗ₘ Uj)) ⊗ₘ Θ) = ((λ_ (𝟙_ C)).inv ▷ Y) ≫ ((Ui ⊗ₘ Uj) ⊗ₘ Θ) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
        rw [e, Category.assoc, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
    _ = (λ_ Y).hom ≫ Θ := by
        rw [hT, hL, ← hLU]
        monoidal

/-- **The action absorbs the block cuts of its source**: the left action absorbs the cut of its block and the turned
action that of its own. -/
theorem act_cut {Qi Qj : H ⟶ H} {L T : H ⊗ Y ⟶ Y} (h_lq : (Qi ▷ Y) ≫ L = L) (hTQ : (Qj ▷ Y) ≫ T = T) :
    ((Qi ⊗ₘ Qj) ▷ Y) ≫ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) = (α_ H H Y).hom ≫ (H ◁ T) ≫ L := by
  calc ((Qi ⊗ₘ Qj) ▷ Y) ≫ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L)
      = 𝟙 _ ⊗≫ ((Qi ▷ (H ⊗ Y)) ≫ (H ◁ ((Qj ▷ Y) ≫ T))) ⊗≫ L := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ ((H ◁ T) ≫ (Qi ▷ Y)) ⊗≫ L := by
        rw [hTQ, ← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (H ◁ T) ⊗≫ ((Qi ▷ Y) ≫ L) := by
        monoidal
    _ = (α_ H H Y).hom ≫ (H ◁ T) ≫ L := by
        rw [h_lq]
        monoidal

/-- **The action absorbs a map of the passed object that the turned action absorbs.** -/
theorem act_whiskerLeft {Θ : Y ⟶ Y} {L T : H ⊗ Y ⟶ Y} (hTΘ : (H ◁ Θ) ≫ T = T) :
    ((H ⊗ H) ◁ Θ) ≫ ((α_ H H Y).hom ≫ (H ◁ T) ≫ L) = (α_ H H Y).hom ≫ (H ◁ T) ≫ L := by
  rw [← Category.assoc, associator_naturality_right, Category.assoc, ← whiskerLeft_comp_assoc, hTΘ]

/-- **The turned action absorbs the reader on the passed object** when the passage carries the reader and the
right action absorbs it with the block cut. -/
theorem turned_reader {Qj : H ⟶ H} {Θ : Y ⟶ Y} {P : H ⊗ Y ⟶ Y ⊗ H} {Rr : Y ⊗ H ⟶ Y} (hQQ : Qj ≫ Qj = Qj)
    (hPQ : (Qj ▷ Y) ≫ P = P ≫ (Y ◁ Qj)) (hPΘ : (H ◁ Θ) ≫ P = P ≫ (Θ ▷ H)) (hRΘ : (Θ ⊗ₘ Qj) ≫ Rr = Rr) :
    (H ◁ Θ) ≫ ((Qj ▷ Y) ≫ P ≫ Rr) = (Qj ▷ Y) ≫ P ≫ Rr := by
  have hQP : (Qj ▷ Y) ≫ P = (Qj ▷ Y) ≫ P ≫ (Y ◁ Qj) := by
    rw [← hPQ, ← comp_whiskerRight_assoc, hQQ]
  rw [whisker_exchange_assoc, reassoc_of% hPΘ, reassoc_of% hQP, ← tensorHom_def'_assoc, hRΘ]

end SymPlGH.Evaluation.Odd.Record.TwoActions
