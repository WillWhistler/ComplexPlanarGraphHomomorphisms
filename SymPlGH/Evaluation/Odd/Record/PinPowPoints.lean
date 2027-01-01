module

public import SymPlGH.Evaluation.Odd.Structure.OuterPinPower
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit

/-!
# The labels of the pins of `p` pairs are the points of the pairs, the first pair in front (Section 15)

Lemma 15.17 (`A` is an actual supported object in a word of `F_(K′)(V)` and its dual), Lemma 15.16.

* `pinPowPoints p`: the labels of the pins of `p` pairs (the `p`-th power of the points of a pair) as the points of
  the pairs, through the tuple on the sorts of the pairs (`pinPowEquiv`, `pairsTupEquiv`);
* `pinPowPoints_succ`: **the points of `p + 1` pairs are the points of the first pair in front of the points of the
  other `p` pairs**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd

variable (F : CodeFamily Bool)

/-- **The labels of the pins of `p` pairs as the points of the pairs.** -/
def pinPowPoints (p : ℕ) : powTy (F.X false × F.X true) p ≃ (Fin p → F.X false × F.X true) :=
  (pinPowEquiv F p).trans (pairsTupEquiv F p)

/-- **The points of `p + 1` pairs are the points of the first pair in front of the points of the other pairs.** -/
theorem pinPowPoints_succ (p : ℕ) (c : F.X false × F.X true) (r : powTy (F.X false × F.X true) p) :
    pinPowPoints F (p + 1) (c, r) = Fin.cons c (pinPowPoints F p r) := by
  set J := F.tupJoin (pairSorts p) (appendSort (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
    (F.tupJoinEquiv (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      ((Equiv.funUnique (Fin 1) (F.X false)).symm c.1, (Equiv.funUnique (Fin 1) (F.X true)).symm c.2))
    (pinPowEquiv F p r) with hJ
  have hR := fun (z : F.Tup (pairSorts (p + 1))) (i : Fin (2 * (p + 1))) =>
    tupRenumber_apply F rfl (fun i => (pairSlotSorts_eq_pairSorts (p + 1) i).symm) z i
  have hZ := fun (i : Fin (2 * p + (1 + 1))) =>
    tupRenumber_apply F (by ring : 2 * p + (1 + 1) = 2 * (p + 1)) (pinSorts_succ p) J i
  have hR' := fun (z : F.Tup (pairSorts p)) (i : Fin (2 * p)) =>
    tupRenumber_apply F rfl (fun i => (pairSlotSorts_eq_pairSorts p i).symm) z i
  change pairSlotTupEquiv F (p + 1) (F.tupRenumber rfl (fun i => (pairSlotSorts_eq_pairSorts (p + 1) i).symm)
    (F.tupRenumber (by ring) (pinSorts_succ p) J)) = Fin.cons c (pairSlotTupEquiv F p
      (F.tupRenumber rfl (fun i => (pairSlotSorts_eq_pairSorts p i).symm) (pinPowEquiv F p r)))
  set z := F.tupRenumber (by ring) (pinSorts_succ p) J
  set x := F.tupRenumber rfl (fun i => (pairSlotSorts_eq_pairSorts (p + 1) i).symm) z
  change Fin.cons (α := fun _ : Fin (p + 1) => F.X false × F.X true) (x 0, x 1)
    (pairSlotTupEquiv F p fun i => x i.succ.succ) = _
  refine congrArg₂ (fun a b => Fin.cons (α := fun _ : Fin (p + 1) => F.X false × F.X true) a b) ?_ ?_
  · refine Prod.ext ?_ ?_
    · have e1 := hR z 0
      have e2 := hZ 0
      refine eq_of_heq ((heq_of_eq e1).trans ((cast_heq _ _).trans ?_))
      refine (heq_of_eq e2).trans ((cast_heq _ _).trans ?_)
      rfl
    · have e1 := hR z 1
      have e2 := hZ 1
      refine eq_of_heq ((heq_of_eq e1).trans ((cast_heq _ _).trans ?_))
      refine (heq_of_eq e2).trans ((cast_heq _ _).trans ?_)
      rfl
  · congr 1
    funext i
    have e1 := hR z i.succ.succ
    have e2 := hZ ⟨i.val + 2, by omega⟩
    have e3 := hR' (pinPowEquiv F p r) i
    refine eq_of_heq ((heq_of_eq e1).trans ((cast_heq _ _).trans ?_))
    refine HEq.trans ?_ ((heq_of_eq e3).trans (cast_heq _ _)).symm
    have ei : (i.succ.succ : Fin (2 * (p + 1))) = Fin.cast (by ring) (⟨i.val + 2, by omega⟩ : Fin (2 * p + (1 + 1))) :=
      Fin.ext (by simp)
    rw [ei]
    refine (heq_of_eq e2).trans ((cast_heq _ _).trans ?_)
    rfl

end SymPlGH.Evaluation.Odd.Codes
