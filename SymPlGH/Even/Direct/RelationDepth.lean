module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The depth along a relation without cycles

See Section 9.

A relation without cycles through a finite list is well founded along its steps into the list
(`RelDepth.wellFounded_step`), so it has a depth (`RelDepth.depth`) going down along every step (`RelDepth.depth_lt`).
The rank (`RelDepth.rank`) counts the depth in units above the position in the list: it goes down along every step
(`RelDepth.rank_lt`), is positive (`RelDepth.rank_pos`) and separates the entries of the list (`RelDepth.rank_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.RelDepth

variable {α : Type} (S : List α) (D : α → α → Prop)

/-- A step of `D` into the list `S`. -/
def Step (x y : α) : Prop := y ∈ S ∧ D x y

/-- **A relation without cycles through a finite list is well founded** along its steps into the list. -/
theorem wellFounded_step (hac : ∀ x ∈ S, ¬ Relation.TransGen (Step S D) x x) :
    WellFounded (fun y x => Step S D x y) := by
  let β := {x // x ∈ S}
  have hfin : Finite β := List.finite_toSet S |>.to_subtype
  let r : β → β → Prop := fun b c => Relation.TransGen (Step S D) c.1 b.1
  have : IsTrans β r := ⟨fun a b c hab hbc => hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun a h => hac a.1 a.2 h⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have key : ∀ b : β, Acc (fun y x => Step S D x y) b.1 := by
    intro b
    induction b using hwf.induction with
    | _ b ih =>
      refine Acc.intro _ fun y hy => ?_
      exact ih ⟨y, hy.1⟩ (Relation.TransGen.single hy)
  exact ⟨fun x => Acc.intro _ fun y hy => key ⟨y, hy.1⟩⟩

/-- Every value of a list is at most the folded maximum. -/
theorem le_foldr {β : Type} (f : β → ℕ) : ∀ (l : List β) (z : β), z ∈ l → f z ≤ l.foldr (fun y m => max m (f y)) 0
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, z, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_right _ _
      · exact le_trans (le_foldr f l z h) (le_max_left _ _)

open Classical in
/-- **The depth along a relation without cycles**: one more than the greatest depth of a step. -/
def depth (hwf : WellFounded (fun y x => Step S D x y)) : α → ℕ :=
  hwf.fix fun x rec => S.attach.foldr (fun y m => max m (if h : D x y.1 then rec y.1 ⟨y.2, h⟩ + 1 else 0)) 0

/-- **Every step goes down in depth.** -/
theorem depth_lt (hwf : WellFounded (fun y x => Step S D x y)) {x y : α} (h : Step S D x y) :
    depth S D hwf y < depth S D hwf x := by
  classical
  have e := hwf.fix_eq (fun x rec => S.attach.foldr (fun y m => max m (if h : D x y.1 then rec y.1 ⟨y.2, h⟩ + 1
    else 0)) 0) x
  have hle := le_foldr (fun y : {z // z ∈ S} => if h : D x y.1 then depth S D hwf y.1 + 1 else 0) S.attach
    ⟨y, h.1⟩ (List.mem_attach _ _)
  simp only [h.2, ↓reduceDIte] at hle
  unfold depth
  rw [e]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- **The rank along a relation without cycles**: the position in the list, plus the depth and one in units of the
length of the list. -/
def rank [DecidableEq α] (hwf : WellFounded (fun y x => Step S D x y)) (x : α) : ℕ :=
  S.idxOf x + (depth S D hwf x + 1) * (S.length + 1)

/-- The rank decreases along a step. -/
theorem rank_lt [DecidableEq α] (hwf : WellFounded (fun y x => Step S D x y)) {x y : α} (h : Step S D x y) :
    rank S D hwf y < rank S D hwf x := by
  have hd := depth_lt S D hwf h
  have hy : S.idxOf y ≤ S.length := List.idxOf_le_length
  unfold rank
  have : (depth S D hwf y + 1) * (S.length + 1) + (S.length + 1) ≤ (depth S D hwf x + 1) * (S.length + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The rank is positive. -/
theorem rank_pos [DecidableEq α] (hwf : WellFounded (fun y x => Step S D x y)) (x : α) : 0 < rank S D hwf x := by
  unfold rank
  have : 0 < (depth S D hwf x + 1) * (S.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  omega

/-- **The rank separates the entries of the list.** -/
theorem rank_mod [DecidableEq α] (hwf : WellFounded (fun y x => Step S D x y)) {x : α} (hx : x ∈ S) :
    rank S D hwf x % (S.length + 1) = S.idxOf x := by
  unfold rank
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (List.idxOf_lt_length_of_mem hx))]

/-- The rank is injective on `S`. -/
theorem rank_inj [DecidableEq α] (hwf : WellFounded (fun y x => Step S D x y)) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (h : rank S D hwf x = rank S D hwf y) : x = y := by
  have h1 : S.idxOf x = S.idxOf y := by rw [← rank_mod S D hwf hx, ← rank_mod S D hwf hy, h]
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
  simp only [h1]

end SymPlGH.Record.Direct.RelDepth
