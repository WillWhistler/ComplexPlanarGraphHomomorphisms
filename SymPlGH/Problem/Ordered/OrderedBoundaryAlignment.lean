module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic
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
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Aligning the coordinates of an ordered boundary

After the first point is aligned by translation, each next point
is aligned by stretching to the right of the previously matched
point. This preserves all earlier aligned and the strict order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

private def stretchAfter (a scale : ℝ) : C(ℝ, ℝ) where
  toFun x := a + min (x-a) 0 + scale * max (x-a) 0
  continuous_toFun := by fun_prop

private theorem stretchAfter_left {a scale x : ℝ} (le : x ≤ a) :
    stretchAfter a scale x = x := by
  change a + min (x-a) 0 + scale * max (x-a) 0 = x
  rw [min_eq_left (sub_nonpos.mpr le),max_eq_right (sub_nonpos.mpr le),mul_zero,add_zero]
  ring

private theorem stretchAfter_right {a scale x : ℝ} (le : a ≤ x) :
    stretchAfter a scale x = a + scale * (x-a) := by
  change a + min (x-a) 0 + scale * max (x-a) 0 = _
  rw [min_eq_right (sub_nonneg.mpr le),max_eq_left (sub_nonneg.mpr le),add_zero]

private theorem stretchAfter_strictMono (a : ℝ) {scale : ℝ} (positive : 0 < scale) :
    StrictMono (stretchAfter a scale) := by
  intro x y lt
  rcases le_or_gt y a with hy | hy
  · rw [stretchAfter_left (lt.le.trans hy),stretchAfter_left hy]
    exact lt
  · rcases le_or_gt x a with hx | hx
    · rw [stretchAfter_left hx,stretchAfter_right hy.le]
      exact hx.trans_lt (lt_add_of_pos_right a (mul_pos positive (sub_pos.mpr hy)))
    · rw [stretchAfter_right hx.le,stretchAfter_right hy.le]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right lt a) positive) a

/-- Two equally long strictly ordered lists of real coordinates
can be matched by one continuous strictly increasing map. -/
theorem exists_orderedBoundaryAlignment {n : ℕ} (source target : Fin n → ℝ)
    (sOrder : StrictMono source) (tOrder : StrictMono target) :
    ∃ map : C(ℝ, ℝ), StrictMono map ∧ ∀ i, map (source i) = target i := by
  induction n with
  | zero =>
    exact ⟨ContinuousMap.id ℝ,strictMono_id,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      let shift : C(ℝ, ℝ) := ⟨fun x => x + (target 0-source 0),by fun_prop⟩
      refine ⟨shift,fun _ _ lt => add_lt_add_left lt _,fun i => ?_⟩
      have eq : i = 0 := Fin.ext (by have hi := i.isLt; omega)
      subst i
      change source 0 + (target 0-source 0) = target 0
      ring
    | succ n =>
      have inc : StrictMono (Fin.castSucc : Fin (n+1) → Fin (n+2)) :=
        fun _ _ lt => lt
      obtain ⟨f,strict,aligned⟩ := ih (source ∘ Fin.castSucc) (target ∘ Fin.castSucc)
        (sOrder.comp inc) (tOrder.comp inc)
      let prev := (Fin.last n).castSucc
      let last := Fin.last (n+1)
      let a := target prev
      let b := f (source last)
      let c := target last
      have previous : prev < last := by
        simp only [prev,last,Fin.lt_def,Fin.val_castSucc,Fin.val_last]
        omega
      have aEq : f (source prev) = a := aligned (Fin.last n)
      have ab : a < b := aEq ▸ strict (sOrder previous)
      have ac : a < c := tOrder previous
      let scale := (c-a)/(b-a)
      have positive : 0 < scale := div_pos (sub_pos.mpr ac) (sub_pos.mpr ab)
      let g := stretchAfter a scale
      refine ⟨g.comp f,(stretchAfter_strictMono a positive).comp strict,fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change g b = c
        rw [stretchAfter_right ab.le]
        dsimp only [scale]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ab.ne')]
        ring
      · change g (f (source j.castSucc)) = target j.castSucc
        have aligned_j : f (source j.castSucc) = target j.castSucc := aligned j
        rw [aligned_j]
        apply stretchAfter_left
        exact tOrder.monotone (show j.castSucc ≤ prev from Fin.le_last j)

end SymPlGH
