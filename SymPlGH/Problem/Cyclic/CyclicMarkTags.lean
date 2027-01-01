module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Nat.ModEq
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
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TermCongr
public import Mathlib.Tactic.TypeStar

/-!
# Lifting locally legal mark words to full-period tags

Tail marks use their least local residues. The first mark receives
the tag that balances the full degree. The unit supplies this first
mark when the original word is empty.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

private theorem sum_modEq_of_map {A : Type*} (a b : A → ℕ) {order : ℕ} (marks : List A)
    (same : ∀ mark ∈ marks, a mark ≡ b mark [MOD order]) :
    (marks.map a).sum ≡ (marks.map b).sum [MOD order] := by
  induction marks with
  | nil => rfl
  | cons mark rest ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (same mark (by simp)).add (ih (fun entry inside => same entry (by simp [inside])))

private theorem correctedTag_modEq {period : ℕ} (positive : 0 < period) (degree tail : ℕ) :
    (degree + period - tail % period) % period + tail ≡ degree [MOD period] := by
  let correction := degree + period - tail % period
  have tailBound : tail % period ≤ degree + period :=
    (Nat.mod_lt tail positive).le.trans (Nat.le_add_left _ _)
  have exactSum : correction + tail % period = degree + period :=
    Nat.sub_add_cancel tailBound
  calc
    _ ≡ correction + tail % period [MOD period] :=
      (Nat.mod_modEq correction period).add (Nat.mod_modEq tail period).symm
    _ = degree + period := exactSum
    _ ≡ degree [MOD period] := by simp [Nat.ModEq]

/-- Use a balancing tag at the first mark, preserving all other marks. -/
def cyclicTaggedWord {A : Type*} (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (degree : ℕ) (marks : List A) : List (A × Fin period) :=
  let tail := marks.tail.map fun mark => (mark,
    (⟨grade mark % order, (Nat.mod_lt _ localPositive).trans_le (Nat.le_of_dvd positive divides)⟩ : Fin period))
  let tailSum := (tail.map fun placement => placement.2.val).sum
  let front : Fin period := ⟨(degree + period - tailSum % period) % period, Nat.mod_lt _ positive⟩
  (marks.headD unit, front) :: tail

/-- Every tag projects to its local grade and their sum closes the
vertex at the full period, even when the original mark word is empty. -/
theorem cyclicTaggedWord_legal {A : Type*} (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (unitGrade : grade unit = 0) (degree : ℕ) (marks : List A)
    (legal : (marks.map grade).sum ≡ degree [MOD order]) :
    let row := cyclicTaggedWord grade unit positive localPositive divides degree marks
    (∀ entry ∈ row, entry.2.val ≡ grade entry.1 [MOD order]) ∧
      (row.map fun entry => entry.2.val).sum ≡ degree [MOD period] := by
  let tail := (marks.tail.map fun mark => grade mark % order).sum
  let head := marks.headD unit
  let tag := (degree + period - tail % period) % period
  have tagged : tag + tail ≡ degree [MOD period] := correctedTag_modEq positive degree tail
  have old : grade head + tail ≡ degree [MOD order] := by
    have trimmed : tail ≡ (marks.tail.map grade).sum [MOD order] :=
      sum_modEq_of_map (fun mark => grade mark % order) grade _ (fun mark _ => Nat.mod_modEq _ _)
    refine ((Nat.ModEq.refl _).add trimmed).trans ?_
    cases marks with
    | nil => simpa only [head, List.headD_nil, List.tail_nil, List.map_nil, List.sum_nil,
        Nat.add_zero, unitGrade] using legal
    | cons mark rest => exact legal
  have first : tag ≡ grade head [MOD order] :=
    Nat.ModEq.add_right_cancel' tail ((tagged.of_dvd divides).trans old.symm)
  change (∀ entry ∈ cyclicTaggedWord grade unit positive localPositive divides degree marks,
    entry.2.val ≡ grade entry.1 [MOD order]) ∧ _
  constructor
  · intro entry member
    unfold cyclicTaggedWord at member
    dsimp only at member
    rcases List.mem_cons.mp member with eq | rest
    · subst entry
      simpa only [tag,tail,head,List.map_map,Function.comp_def] using first
    · obtain ⟨mark,_,rfl⟩ := List.mem_map.mp rest
      exact Nat.mod_modEq _ _
  · simpa only [cyclicTaggedWord,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,tag,tail] using tagged

/-- Erasure leaves the original product at the vertex, since its
only possible new mark is the unit. -/
theorem cyclicTaggedWord_product {A K : Type*} [Monoid K]
    (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (degree : ℕ) (marks : List A) (value : A → K) (unitValue : value unit = 1) :
    ((cyclicTaggedWord grade unit positive localPositive divides degree marks).map
      (fun entry => value entry.1)).prod = (marks.map value).prod := by
  cases marks <;> simp [cyclicTaggedWord, List.map_map, Function.comp_def, unitValue]

/-- Erasing legal full-period tags satisfies the local grade. -/
theorem cyclicTaggedWord_erase_legal {A : Type*} (grade : A → ℕ) {order period degree : ℕ}
    (divides : order ∣ period) (row : List (A × Fin period))
    (grades : ∀ entry ∈ row, entry.2.val ≡ grade entry.1 [MOD order])
    (closed : (row.map fun entry => entry.2.val).sum ≡ degree [MOD period]) :
    (((row.map Prod.fst).map grade).sum) ≡ degree [MOD order] := by
  rw [List.map_map]
  exact (sum_modEq_of_map _ _ row grades).symm.trans (closed.of_dvd divides)

end SymPlGH.TwoSorted
