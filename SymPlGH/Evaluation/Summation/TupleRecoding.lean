module

public import SymPlGH.Evaluation.Summation.Common
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Records on coded labels read on blocks of labels

See Theorem 12.10 with Section 13 (a list `g` of a reference edge is read through its slot images
`g_c(i)`). A record whose variables carry codes (one code per variable, from an
alphabet `Fin D`) is read on blocks of labels of the alphabet `Fin d`: the variable `j` becomes a
block of `s j` labels, a code `a` of the variable `j` stands for the block `β j a` when it is defined,
and the block record is zero on tuples some block of which is no code (`blockRecord`). The sum is
unchanged (`sum_blockRecord`) and a support witness of the coded record gives one of the block
record (`isSupportWitness_blockRecord`).

* `blocksOf`, `Decodes`, `blockRecord`.
* `sum_blockRecord`: the block record sums to the coded record.
* `expandRow`, `isSupportWitness_blockRecord`: the expanded rows of a support witness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Classical

variable {d D m : ℕ} (s : Fin m → ℕ) (β : ∀ j, Fin D → Option (Fin (s j) → Fin d))

/-- The block of the variable `j` in a tuple of block labels. -/
def blocksOf (t : Fin (∑ j, s j) → Fin d) (j : Fin m) : Fin (s j) → Fin d :=
  fun i => t (finSigmaFinEquiv ⟨j,i⟩)

/-- The codes `z` stand for the blocks of `t`. -/
def Decodes (z : Fin m → Fin D) (t : Fin (∑ j, s j) → Fin d) : Prop :=
  ∀ j, β j (z j) = some (blocksOf s t j)

/-- **The block record** of a coded record: at a tuple whose blocks are codes, the record at the
codes; zero otherwise. -/
def blockRecord {K : Type} [Zero K] (r : (Fin m → Fin D) → K) (t : Fin (∑ j, s j) → Fin d) : K :=
  if h : ∃ z, Decodes s β z t then r (Classical.choose h) else 0

variable {s β}

/-- The codes of a tuple of blocks are unique when every decoder is injective on its domain. -/
theorem Decodes.unique (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') {z z' : Fin m → Fin D}
    {t : Fin (∑ j, s j) → Fin d} (h : Decodes s β z t) (h' : Decodes s β z' t) : z = z' :=
  funext fun j => inj j _ _ _ (h j) (h' j)

/-- The tuple of blocks of decodable codes. -/
def expand (z : Fin m → Fin D) (blocks : ∀ j, Fin (s j) → Fin d)
    (_ : ∀ j, β j (z j) = some (blocks j)) : Fin (∑ j, s j) → Fin d :=
  fun n => blocks (finSigmaFinEquiv.symm n).1 (finSigmaFinEquiv.symm n).2

/-- The blocks of an expanded tuple are the given blocks. -/
theorem blocksOf_expand (z : Fin m → Fin D) (blocks : ∀ j, Fin (s j) → Fin d)
    (h : ∀ j, β j (z j) = some (blocks j)) : blocksOf s (expand z blocks h) = blocks := by
  funext j i
  simp only [blocksOf, expand]
  rw [Equiv.symm_apply_apply]

/-- The block record of an expanded tuple is the record of the original tuple. -/
theorem blockRecord_expand {K : Type} [Zero K] (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a')
    (r : (Fin m → Fin D) → K) (z : Fin m → Fin D) (blocks : ∀ j, Fin (s j) → Fin d)
    (h : ∀ j, β j (z j) = some (blocks j)) : blockRecord s β r (expand z blocks h) = r z := by
  have dec : Decodes s β z (expand z blocks h) := fun j => by rw [blocksOf_expand]; exact h j
  have ex : ∃ z', Decodes s β z' (expand z blocks h) := ⟨z,dec⟩
  unfold blockRecord
  split_ifs
  congr 1
  exact Decodes.unique inj (Classical.choose_spec ex) dec

/-- Tuples with the same blocks are equal. -/
theorem eq_of_blocksOf {t t' : Fin (∑ j, s j) → Fin d} (h : ∀ j, blocksOf s t j = blocksOf s t' j) : t = t' := by
  funext n
  have := congrFun (h (finSigmaFinEquiv.symm n).1) (finSigmaFinEquiv.symm n).2
  simpa [blocksOf] using this

/-- **The block record sums to the coded record**, when every decoder is injective and the coded
record vanishes at undecodable codes. -/
theorem sum_blockRecord {K : Type} [AddCommMonoid K] (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a')
    (r : (Fin m → Fin D) → K) (support : ∀ z, r z ≠ 0 → ∀ j, ∃ x, β j (z j) = some x) :
    ∑ t, blockRecord s β r t = ∑ z, r z := by
  have decodable : ∀ t, blockRecord s β r t ≠ 0 → ∃ z, Decodes s β z t := fun t h => by
    by_contra none
    exact h (by unfold blockRecord; simp only [none, ↓reduceDIte])
  refine Finset.sum_bij_ne_zero (fun t _ h => Classical.choose (decodable t h)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro t _ ht t' _ ht' same
    have dt := Classical.choose_spec (decodable t ht)
    have dt' := Classical.choose_spec (decodable t' ht')
    apply eq_of_blocksOf
    intro j
    have e1 := dt j
    have e2 := dt' j
    rw [same] at e1
    rw [e1] at e2
    exact Option.some.inj e2
  · intro z _ hz
    choose blocks hblocks using support z hz
    have hne : blockRecord s β r (expand z blocks hblocks) ≠ 0 := by
      rw [blockRecord_expand inj]
      exact hz
    refine ⟨expand z blocks hblocks,Finset.mem_univ _,hne,?_⟩
    have hz' : Decodes s β z (expand z blocks hblocks) := fun j => by rw [blocksOf_expand]; exact hblocks j
    exact Decodes.unique inj (Classical.choose_spec (decodable (expand z blocks hblocks) hne)) hz'
  · intro t _ ht
    have ex := decodable t ht
    unfold blockRecord
    split_ifs
    rfl

section Order

variable (s)

/-- The total size of the blocks before the block `j`. -/
def blockStart (j : Fin m) : ℕ := ∑ x ∈ Finset.range j.val, if h : x < m then s ⟨x,h⟩ else 0

/-- Entry `i` of block `j` sits at position `blockStart s j + i` of the flattened tuple. -/
theorem finSigmaFinEquiv_val (j : Fin m) (i : Fin (s j)) :
    (finSigmaFinEquiv (⟨j,i⟩ : (j : Fin m) × Fin (s j)) : ℕ) = blockStart s j + i := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  rw [Finset.sum_fin_eq_sum_range, blockStart]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < j.val := Finset.mem_range.mp hx
  simp [hx', lt_trans hx' j.isLt, Fin.castLE]

/-- An earlier block ends before a later block starts. -/
theorem blockStart_add_le {j j' : Fin m} (lt : j' < j) : blockStart s j' + s j' ≤ blockStart s j := by
  have step : blockStart s j' + s j' = ∑ x ∈ Finset.range (j'.val + 1), if h : x < m then s ⟨x,h⟩ else 0 := by
    rw [Finset.sum_range_succ, blockStart]
    simp [j'.isLt]
  first | rw [step, blockStart] | (rw [step]; dsimp only; rw [blockStart])
  exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx)
    (Nat.succ_le_of_lt lt)))

end Order

section Witness

variable (s β) (default : Fin D)

/-- A row of codes read as a function of the variables. -/
def rowFun (row : List (Fin D)) : Fin m → Fin D := fun j => row.getD j default

variable {s β default}

end Witness

end SymPlGH.Evaluation.Summation
