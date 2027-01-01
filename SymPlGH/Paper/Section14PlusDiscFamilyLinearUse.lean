module

public import SymPlGH.Paper.Section14PlusDiscFamilyFold

/-! Charging marked references once in the table of symbolic discs (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

section LinearUse
variable {A B : Type}

private theorem read_snoc_other (acc : List B) (s d : B) (j : ℕ) (hj : j ≠ acc.length) :
    (acc ++ [s]).getD j d = acc.getD j d := by
  by_cases h : j < acc.length
  · exact List.getD_append _ _ _ _ h
  rw [List.getD_eq_default (acc ++ [s]) d (by simp; omega), List.getD_eq_default acc d (by omega)]

/-- A new entry can be charged at most once in all the remaining references. -/
private theorem read_snoc_cost (w : B → ℕ) (acc : List B) (s d : B) (js : List ℕ) (hd : js.Nodup) :
    (js.map fun j => w ((acc ++ [s]).getD j d)).sum ≤
      (js.map fun j => w (acc.getD j d)).sum + w s := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases h : j = acc.length
    · subst j
      have he : (js.map fun i => w ((acc ++ [s]).getD i d)) = (js.map fun i => w (acc.getD i d)) := by
        apply List.map_congr_left
        intro i hi
        rw [read_snoc_other acc s d i (by rintro rfl; exact hd.notMem hi)]
      rw [he, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      have hx : [s].getD 0 d = s := rfl
      rw [hx]
      omega
    · rw [read_snoc_other acc s d j h]
      have hi := ih (List.nodup_cons.mp hd).2
      omega

/-- Bound every row of a growing table. The weights may decrease with
the number of remaining steps. Only the concatenated reference lists
need to be duplicate-free. -/
theorem snocFold_linear_use (step : List B → A → B) (refs : A → List ℕ)
    (d : B) (w : ℕ → B → ℕ) (hmono : ∀ k s, w k s ≤ w (k + 1) s)
    (K : ℕ) (xs : List A) (hd : (xs.flatMap refs).Nodup)
    (hstep : ∀ x ∈ xs, ∀ (l : List B) (f : ℕ), f < xs.length →
      w f (step l x) ≤ K + ((refs x).map fun j => w (f + 1) (l.getD j d)).sum)
    (acc : List B) (M : ℕ) (hold : ∀ s ∈ acc, w 0 s ≤ M)
    (hres : ((xs.flatMap refs).map fun j => w xs.length (acc.getD j d)).sum ≤ M) :
    ∀ s ∈ snocFold step acc xs, w 0 s ≤ M + xs.length * K := by
  induction xs generalizing acc M with
  | nil => simpa [snocFold] using hold
  | cons x xs ih =>
    rw [List.flatMap_cons] at hd
    have htail := hd.of_append_right
    rw [List.length_cons, List.flatMap_cons, List.map_append, List.sum_append] at hres
    have hnew := hstep x List.mem_cons_self acc xs.length (by simp)
    have hcost := read_snoc_cost (w xs.length) acc (step acc x) d _ htail
    have hm : ((xs.flatMap refs).map fun j => w xs.length (acc.getD j d)).sum ≤
        ((xs.flatMap refs).map fun j => w (xs.length + 1) (acc.getD j d)).sum :=
      List.sum_le_sum (fun _ _ => hmono _ _)
    rw [snocFold_cons, List.length_cons, Nat.succ_mul, show M + (xs.length * K + K) = M + K + xs.length * K by omega]
    apply ih htail _ _ (M + K)
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact (hold _ hs).trans (Nat.le_add_right _ _)
      · obtain rfl := List.mem_singleton.mp hs
        have h₀ (k : ℕ) : w 0 (step acc x) ≤ w k (step acc x) := by
          induction k with
          | zero => exact le_rfl
          | succ k hi => exact hi.trans (hmono _ _)
        exact (h₀ xs.length).trans (by omega)
    · omega
    · exact fun y hy l f hf => hstep y (List.mem_cons_of_mem _ hy) l f (by simp; omega)

end LinearUse

end SymPlGH.Paper.Section14Record
