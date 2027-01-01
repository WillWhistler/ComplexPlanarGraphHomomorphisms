module

public import SymPlGH.Paper.Section15StepsBundlesBraidMoves
public import SymPlGH.Paper.Section15StepsWordChartBank

/-!
# Section 15.11, Lemma 15.59: the list wire of two blocks of lists

The list wire of the lists on the sorts `s` followed by `w` is the list wire of `s` beside that of `w`, read through
the joins of tuples (`listChart_appendSort`): the same wire read on the same boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Append

variable {α : Type} {n m : ℕ}

/-- The juxtaposition of two tuples, read at a position of the juxtaposition counted the other way. -/
theorem fin_append_cast (h : m + n = n + m) (a : Fin n → α) (b : Fin m → α) (i : Fin (m + n)) :
    Fin.append a b (Fin.cast h i) = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  by_cases hi : (i : ℕ) < n
  · rw [dif_pos hi]
    have e : Fin.cast h i = Fin.castAdd m ⟨i, hi⟩ := Fin.ext (by simp)
    rw [e, Fin.append_left]
  · rw [dif_neg hi]
    have e : Fin.cast h i = Fin.natAdd n ⟨i - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, Fin.append_right]

end Append

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q)

/-- The chart of the list wire of two blocks, in entries. -/
theorem listChart_appendSort_chart {m : ℕ} (w : Fin m → Bool) : ∀ {n : ℕ} (s : Fin n → Bool)
    (pins : Fin (m + n) → Fin l ⊕ Fin r) (Z : F.Tup (CodeFamily.appendSort w s)),
    (K.listChart s).chart (fun i => pins (Fin.cast (Nat.add_comm n m) (Fin.castAdd m i))) (F.tupSplit w s Z).1 *
      (K.listChart w).chart (fun j => pins (Fin.cast (Nat.add_comm n m) (Fin.natAdd n j))) (F.tupSplit w s Z).2 =
    (K.listChart (CodeFamily.appendSort w s)).chart pins Z
  | 0, s, pins, Z => by
    simp only [KindCharts.listChart, Matrix.of_apply, Fin.prod_univ_zero, one_mul]
    have e : ∀ x : Fin m, Fin.cast (Nat.add_comm 0 m) (Fin.natAdd 0 x) = x := fun x => Fin.ext (by simp)
    simp only [e]
    rfl
  | n + 1, s, pins, Z => by
    have ih : (K.listChart (Fin.tail s)).chart (fun i => pins (Fin.cast (Nat.add_comm n m) (Fin.castAdd m i)).succ)
          (F.tupSplit w (Fin.tail s) (Fin.tail Z)).1 *
        (K.listChart w).chart (fun j => pins (Fin.cast (Nat.add_comm n m) (Fin.natAdd n j)).succ)
          (F.tupSplit w (Fin.tail s) (Fin.tail Z)).2 =
        ∏ i : Fin (m + n), K.kindChart (CodeFamily.appendSort w (Fin.tail s) i) (fun _ => pins i.succ)
          (Fin.tail Z i) :=
      listChart_appendSort_chart w (Fin.tail s) (fun i => pins i.succ) (Fin.tail Z)
    have h0 : pins (Fin.cast (Nat.add_comm (n + 1) m) (Fin.castAdd m 0)) = pins 0 := congrArg pins (Fin.ext (by simp))
    have h1 : ∀ i : Fin n, pins (Fin.cast (Nat.add_comm (n + 1) m) (Fin.castAdd m i.succ)) =
        pins (Fin.cast (Nat.add_comm n m) (Fin.castAdd m i)).succ := fun i => congrArg pins (Fin.ext (by simp))
    have h2 : ∀ j : Fin m, pins (Fin.cast (Nat.add_comm (n + 1) m) (Fin.natAdd (n + 1) j)) =
        pins (Fin.cast (Nat.add_comm n m) (Fin.natAdd n j)).succ :=
      fun j => congrArg pins (Fin.ext (by simp; omega))
    change (∏ i : Fin (n + 1), K.kindChart (s i) (fun _ => pins (Fin.cast (Nat.add_comm (n + 1) m) (Fin.castAdd m i)))
        ((F.tupSplit w s Z).1 i)) *
      (∏ j : Fin m, K.kindChart (w j) (fun _ => pins (Fin.cast (Nat.add_comm (n + 1) m) (Fin.natAdd (n + 1) j)))
        ((F.tupSplit w s Z).2 j)) =
      ∏ i : Fin (m + n + 1), K.kindChart (CodeFamily.appendSort w s i) (fun _ => pins i) (Z i)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := m + n)]
    simp only [h0, h1, h2]
    rw [mul_assoc]
    congr 1

/-- **The list wire of two blocks of lists is the list wire of the first beside that of the second**, read through
the joins of tuples. -/
theorem listChart_appendSort {m n : ℕ} (w : Fin m → Bool) (s : Fin n → Bool) :
    ((K.listChart s).tensor (K.listChart w)).reindex (F.tupJoinEquiv w s).symm =
      K.listChart (CodeFamily.appendSort w s) := by
  apply WordChart.Recast.eq
  refine ⟨Nat.add_comm m n, ?_, ?_, ?_⟩
  · funext i
    show Fin.append (fun i => K.kindSide (s i)) (fun i => K.kindSide (w i)) (Fin.cast (Nat.add_comm m n) i) =
      K.kindSide (CodeFamily.appendSort w s i)
    refine (fin_append_cast (Nat.add_comm m n) _ _ i).trans ?_
    have e := CodeFamily.appendSort_apply (σ := Bool) w s i
    rw [e]
    split_ifs <;> rfl
  · funext i
    show Fin.append (fun i => K.kindCurrent (s i)) (fun i => K.kindCurrent (w i)) (Fin.cast (Nat.add_comm m n) i) =
      K.kindCurrent (CodeFamily.appendSort w s i)
    refine (fin_append_cast (Nat.add_comm m n) _ _ i).trans ?_
    have e := CodeFamily.appendSort_apply (σ := Bool) w s i
    rw [e]
    split_ifs <;> rfl
  · ext pins Z
    rw [← listChart_appendSort_chart K w s pins Z]
    rfl

end SymPlGH.Paper.Section15Steps
