module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalks

/-!
# The alternating cycles from partner tables

See Lemma 10.8.

The walks of the two matchings are computed from the two partner tables `pA`, `pB` of the
positions (`partnerTable`) by iterating `stepPos` (`p ↦ pB[pA[p]]`) and reading the period of the
start as the first return (`periodPos`). On pair covers these lists are the walks `Walk.walk` of the
partner permutations (`walkPos_eq`), and the walks from the least points of their cycles are the
cycle lists `pairCycles` (`cyclesPos_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Walk Equiv

/-- One step `p ↦ pB[pA[p]]` along the alternating cycles. -/
def stepPos (pA pB : List ℕ) (c : ℕ) : ℕ := pB[pA[c]?.getD 0]?.getD 0

/-- The `j`-th iterate of the step. -/
def iterPos (pA pB : List ℕ) (x j : ℕ) : ℕ := (stepPos pA pB)^[j] x

/-- The first return of the iterates of `x` among the first `N`, as a period. -/
def periodPos (pA pB : List ℕ) (N x : ℕ) : ℕ :=
  ((List.range N).map fun j => iterPos pA pB x (j + 1)).idxOf x + 1

/-- The walk from `x`: the iterates `y` before the first return, each followed by `pA[y]`. -/
def walkPos (pA pB : List ℕ) (N x : ℕ) : List ℕ :=
  (((List.range N).filter fun j => decide (j < periodPos pA pB N x)).map (iterPos pA pB x)).flatMap
    fun y => [y, pA[y]?.getD 0]

/-- `x` is the least point of its walk. -/
def isStartPos (pA pB : List ℕ) (N x : ℕ) : Bool := (walkPos pA pB N x).all fun y => decide (x ≤ y)

/-- The walks from the least points. -/
def cyclesPos (pA pB : List ℕ) (N : ℕ) : List (List ℕ) :=
  ((List.range N).filter (isStartPos pA pB N)).map (walkPos pA pB N)

/-- The partner table of a block list on the positions below `N`. -/
def partnerTable {m : ℕ} (bl : List (Block m)) (N : ℕ) : List ℕ := (List.range N).map (partner bl)

/-- The entries of `range N` below `p ≤ N` are `range p`. -/
theorem range_filter_lt {p N : ℕ} (h : p ≤ N) : (List.range N).filter (fun j => decide (j < p)) = List.range p := by
  induction N with
  | zero => have : p = 0 := by omega
            subst this; rfl
  | succ N ih =>
    rcases Nat.lt_or_ge N p with h' | h'
    · have hp : p = N + 1 := by omega
      subst hp
      rw [List.filter_eq_self.mpr (fun j hj => by simp at hj; simp; omega)]
    · rw [List.range_succ, List.filter_append, ih h']
      simp [show ¬ N < p by omega]

/-- Mapping over the `2p` positions `0, …, 2p - 1` is the concatenation over `j < p` of the pairs
    `[f (2j), f (2j + 1)]`. -/
theorem map_range_two_mul {β : Type} (f : ℕ → β) : ∀ p : ℕ,
    (List.range (2 * p)).map f = (List.range p).flatMap fun j => [f (2 * j), f (2 * j + 1)]
  | 0 => rfl
  | p + 1 => by
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ,
      List.map_append, List.map_append, map_range_two_mul f p, List.flatMap_append]
    simp

section Perm

variable {m N : ℕ} {A B : List (Block m)} (ndA : (positions A).Nodup) (twoA : ∀ β ∈ A, β.2.length = 2)
  (covA : ∀ p, p ∈ positions A ↔ p < N) (ndB : (positions B).Nodup)
  (twoB : ∀ β ∈ B, β.2.length = 2) (covB : ∀ p, p ∈ positions B ↔ p < N)

/-- The partner table reads the partner permutation. -/
theorem partnerTable_getD (bl : List (Block m)) (nd : (positions bl).Nodup)
    (two : ∀ β ∈ bl, β.2.length = 2) (cov : ∀ p, p ∈ positions bl ↔ p < N) (p : Fin N) :
    (partnerTable bl N)[p.val]?.getD 0 = (partnerPerm bl nd two cov p).val := by
  rw [partnerPerm_apply]
  simp [partnerTable, p.isLt]

include ndA twoA covA ndB twoB covB

/-- The table step is the product of the two partner permutations. -/
theorem stepPos_eq (p : Fin N) :
    stepPos (partnerTable A N) (partnerTable B N) p.val =
      ((pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB)) p).val := by
  unfold stepPos
  rw [partnerTable_getD A ndA twoA covA, partnerTable_getD B ndB twoB covB]
  rfl

/-- The table iteration is a power of the product of the partner permutations. -/
theorem iterPos_eq (x : Fin N) (j : ℕ) :
    iterPos (partnerTable A N) (partnerTable B N) x.val j =
      ((pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) ^ j) x).val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold iterPos at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply]
    exact stepPos_eq ndA twoA covA ndB twoB covB _

/-- The table period is the minimal period of the product. -/
theorem periodPos_eq (x : Fin N) :
    periodPos (partnerTable A N) (partnerTable B N) N x.val =
      Function.minimalPeriod (pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB)) x := by
  set π := pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB)
  have hpos : 0 < Function.minimalPeriod π x := minimalPeriod_pos x
  have hle : Function.minimalPeriod π x ≤ N := by
    have := Function.minimalPeriod_le_card (f := π) (x := x)
    simpa using this
  unfold periodPos
  set p := Function.minimalPeriod π x
  have hlen : p - 1 < ((List.range N).map fun j => iterPos (partnerTable A N) (partnerTable B N) x.val (j + 1)).length := by
    simp; omega
  suffices h : ((List.range N).map fun j =>
      iterPos (partnerTable A N) (partnerTable B N) x.val (j + 1)).idxOf x.val = p - 1 by omega
  unfold List.idxOf
  rw [List.findIdx_eq hlen]
  constructor
  · simp only [List.getElem_map, List.getElem_range, beq_iff_eq]
    rw [iterPos_eq ndA twoA covA ndB twoB covB, show p - 1 + 1 = p by omega]
    rw [show (π ^ p) x = x from pow_period x]
  · intro j hj
    simp only [List.getElem_map, List.getElem_range, beq_eq_false_iff_ne]
    rw [iterPos_eq ndA twoA covA ndB twoB covB]
    intro heq
    have hx : (π ^ (j + 1)) x = x := Fin.ext heq
    apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := π) (x := x) (n := j + 1)
      (by omega) (by omega)
    change π^[j + 1] x = x
    rw [← Perm.coe_pow]
    exact hx

/-- The table walk is the walk of the partner permutations. -/
theorem walkPos_eq (x : Fin N) :
    walkPos (partnerTable A N) (partnerTable B N) N x.val =
      (walk (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x).map Fin.val := by
  have hle : Function.minimalPeriod (pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB)) x ≤ N := by
    have := Function.minimalPeriod_le_card
      (f := pi (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB)) (x := x)
    simpa using this
  unfold walkPos walk
  rw [periodPos_eq ndA twoA covA ndB twoB covB, range_filter_lt hle, List.map_map,
    map_range_two_mul, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp only [Function.comp_apply, walkAt_even]
  rw [walkAt_odd, walkAt_even, iterPos_eq ndA twoA covA ndB twoB covB,
    partnerTable_getD A ndA twoA covA]

/-- The table start test decides the start of a cycle. -/
theorem isStartPos_eq (x : Fin N) :
    isStartPos (partnerTable A N) (partnerTable B N) N x.val =
      decide (IsStart (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x) := by
  unfold isStartPos IsStart
  rw [walkPos_eq ndA twoA covA ndB twoB covB, List.all_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [Function.comp_apply, decide_eq_true_eq]
  rfl

/-- **The walks from the least points are the cycle lists.** -/
theorem cyclesPos_eq :
    cyclesPos (partnerTable A N) (partnerTable B N) N = pairCycles ndA twoA covA ndB twoB covB := by
  unfold cyclesPos pairCycles
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  have hf : (isStartPos (partnerTable A N) (partnerTable B N) N ∘ Fin.val) =
      fun x => decide (IsStart (partnerPerm A ndA twoA covA) (partnerPerm B ndB twoB covB) x) := by
    funext x; exact isStartPos_eq ndA twoA covA ndB twoB covB x
  rw [hf]
  apply List.map_congr_left
  intro x _
  exact walkPos_eq ndA twoA covA ndB twoB covB x

end Perm

end SymPlGH.Evaluation.Odd.Overlap
