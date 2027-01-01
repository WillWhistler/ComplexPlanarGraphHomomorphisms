module

public import SymPlGH.Algorithm.Bands.Lines
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Sort
public import Batteries.Data.List.Pairwise
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten

/-!
# Band systems from intervals

See Lemma 14.34. A band system is given most directly by its bands with their source and image intervals:
source start, image start, length, sign and function code (`IBand`). When the source intervals are disjoint inside
`[0, M)`, the image intervals too, and the lengths add up to `M`, the system with both lines sorted by start
(`System.ofIntervals`) is well formed and has exactly these intervals (`ofIntervals_spec`): sorted disjoint intervals
covering `[0, M)` follow each other from `0` (`cover_of_disjoint`, `startOn_of_sorted`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A band given by its intervals**: source start, image start, length, sign and function code. -/
abbrev IBand (B : Type) := ℕ × ℕ × ℕ × Bool × B

/-- The source start of a band of a list (zero off the list). -/
def srcKey {B : Type} (L : List (IBand B)) (i : ℕ) : ℕ := (L[i]?.map fun b => b.1).getD 0

/-- The image start of a band of a list (zero off the list). -/
def imgKey {B : Type} (L : List (IBand B)) (i : ℕ) : ℕ := (L[i]?.map fun b => b.2.1).getD 0

/-- **A list sorted by a numerical key** (insertion, stable). -/
def sortKey {α : Type} (key : α → ℕ) (l : List α) : List α := l.insertionSort fun a b => key a ≤ key b

/-- Sorting by a key gives a permutation of the list. -/
theorem sortKey_perm {α : Type} (key : α → ℕ) (l : List α) : (sortKey key l).Perm l := List.perm_insertionSort _ _

/-- Sorting by a key gives a list in nondecreasing order of the key. -/
theorem sortKey_sorted {α : Type} (key : α → ℕ) (l : List α) : (sortKey key l).Pairwise fun a b => key a ≤ key b := by
  have : Std.Total (fun a b : α => key a ≤ key b) := ⟨fun a b => Nat.le_total _ _⟩
  have : IsTrans α (fun a b : α => key a ≤ key b) := ⟨fun _ _ _ h1 h2 => Nat.le_trans h1 h2⟩
  exact List.pairwise_insertionSort _ _

/-- The names of the bands of a list sorted by a key. -/
def sortedBy (n : ℕ) (key : ℕ → ℕ) : List ℕ := sortKey key (List.range n)

/-- **The band system of a list of interval bands**: both lines sorted by start. -/
def System.ofIntervals {B : Type} (L : List (IBand B)) : System B :=
  (L.map fun b => (b.2.2.1, b.2.2.2.1, b.2.2.2.2), sortedBy L.length (srcKey L), sortedBy L.length (imgKey L))

section Cover

/-- The list sum of `len` over `range n` is the finite sum of `len` over `range n`. -/
theorem sum_map_range (len : ℕ → ℕ) : ∀ n, ((List.range n).map len).sum = ∑ i ∈ Finset.range n, len i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range len n, Finset.sum_range_succ]; simp

/-- **Disjoint intervals inside `[0, M)` of total length `M` cover `[0, M)`.** -/
theorem cover_of_disjoint (n M : ℕ) (c len : ℕ → ℕ)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ y, ¬ (c i ≤ y ∧ y < c i + len i ∧ c j ≤ y ∧ y < c j + len j))
    (hin : ∀ i < n, c i + len i ≤ M) (hsum : ((List.range n).map len).sum = M) :
    ∀ y < M, ∃ i < n, c i ≤ y ∧ y < c i + len i := by
  classical
  set U := (Finset.range n).biUnion fun i => Finset.Ico (c i) (c i + len i) with hU
  have hsub : U ⊆ Finset.range M := by
    intro y hy
    simp only [hU, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hy
    obtain ⟨i, hi, h1, h2⟩ := hy
    have := hin i hi
    exact Finset.mem_range.mpr (by omega)
  have hcard : U.card = M := by
    rw [hU, Finset.card_biUnion]
    · simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
      rw [← hsum, sum_map_range]
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Ico] at hy1 hy2
      exact hdisj i (Finset.mem_coe.mp hi |> Finset.mem_range.mp) j (Finset.mem_coe.mp hj |> Finset.mem_range.mp)
        hij y ⟨hy1.1, hy1.2, hy2.1, hy2.2⟩
  have heq : U = Finset.range M := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  intro y hy
  have : y ∈ U := by rw [heq]; exact Finset.mem_range.mpr hy
  simp only [hU, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at this
  exact this

/-- **Sorted disjoint intervals covering `[S, S + Σ len)` follow each other from `S`.** -/
theorem startOn_of_sorted (c len : ℕ → ℕ) : ∀ (S : ℕ) (l : List ℕ), l.Nodup → l.Pairwise (fun i j => c i ≤ c j) →
    (∀ i ∈ l, 0 < len i) → (∀ i ∈ l, S ≤ c i) →
    (∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ y, ¬ (c i ≤ y ∧ y < c i + len i ∧ c j ≤ y ∧ y < c j + len j)) →
    (∀ y, S ≤ y → y < S + (l.map len).sum → ∃ i ∈ l, c i ≤ y ∧ y < c i + len i) →
    ∀ i ∈ l, S + startOn len l i = c i
  | _, [], _, _, _, _, _, _, i, hi => absurd hi List.not_mem_nil
  | S, j :: l, hnd, hsort, hpos, hge, hdisj, hcov, i, hi => by
      have hnd' := List.nodup_cons.mp hnd
      have hsort' := List.pairwise_cons.mp hsort
      -- the first interval starts at `S`
      have hcj : c j = S := by
        obtain ⟨k, hk, h1, h2⟩ := hcov S le_rfl (by
          simp only [List.map_cons, List.sum_cons]
          have := hpos j List.mem_cons_self
          omega)
        have hck : c k = S := le_antisymm h1 (hge k hk)
        by_cases hkj : k = j
        · rw [← hkj, hck]
        · have hjk : c j ≤ c k := by
            rcases List.mem_cons.mp hk with h | h
            · exact absurd h hkj
            · exact hsort'.1 k h
          have hjS : c j = S := le_antisymm (by omega) (hge j List.mem_cons_self)
          exfalso
          exact hdisj j List.mem_cons_self k hk (Ne.symm hkj) S
            ⟨by omega, by have := hpos j List.mem_cons_self; omega, by omega, by omega⟩
      by_cases hij : i = j
      · subst hij
        rw [startOn_cons_self, Nat.add_zero, hcj]
      · have hil : i ∈ l := List.mem_of_ne_of_mem hij hi
        rw [startOn_cons_of_ne len (Ne.symm hij), ← Nat.add_assoc]
        refine startOn_of_sorted c len (S + len j) l hnd'.2 hsort'.2 (fun k hk => hpos k (List.mem_cons_of_mem _ hk))
          (fun k hk => ?_) (fun k hk k' hk' hkk' => hdisj k (List.mem_cons_of_mem _ hk) k'
            (List.mem_cons_of_mem _ hk') hkk') (fun y hy1 hy2 => ?_) i hil
        · -- every later interval starts after the first
          have h1 := hsort'.1 k hk
          by_contra hlt
          have hkj : k ≠ j := fun e => hnd'.1 (e ▸ hk)
          exact hdisj j List.mem_cons_self k (List.mem_cons_of_mem _ hk) (Ne.symm hkj) (c k)
            ⟨h1, by omega, le_rfl, by have := hpos k (List.mem_cons_of_mem _ hk); omega⟩
        · -- the later intervals cover the rest
          obtain ⟨k, hk, h1, h2⟩ := hcov y (by omega) (by simp only [List.map_cons, List.sum_cons]; omega)
          rcases List.mem_cons.mp hk with e | hk'
          · subst e
            omega
          · exact ⟨k, hk', h1, h2⟩

end Cover

namespace System

variable {B : Type}

/-- The total length of the bands of a list. -/
def iTotal (L : List (IBand B)) : ℕ := (L.map fun b => b.2.2.1).sum

/-- The length of band `i` of the system built from intervals is the length of the `i`-th interval,
    or zero. -/
theorem lenOf_ofIntervals (L : List (IBand B)) (i : ℕ) :
    (ofIntervals L).lenOf i = (L[i]?.map fun b => b.2.2.1).getD 0 := by
  unfold lenOf ofIntervals
  show ((L.map fun b => (b.2.2.1, b.2.2.2.1, b.2.2.2.2))[i]?.map Prod.fst).getD 0 = _
  rw [List.getElem?_map]
  cases L[i]? <;> rfl

/-- The reversal flag of band `i` of the system built from intervals is that of the `i`-th
    interval, or `false`. -/
theorem revOf_ofIntervals (L : List (IBand B)) (i : ℕ) :
    (ofIntervals L).revOf i = (L[i]?.map fun b => b.2.2.2.1).getD false := by
  unfold revOf ofIntervals
  show ((L.map fun b => (b.2.2.1, b.2.2.2.1, b.2.2.2.2))[i]?.map fun b => b.2.1).getD false = _
  rw [List.getElem?_map]
  cases L[i]? <;> rfl

/-- The function label of band `i` of the system built from intervals is that of the `i`-th
    interval. -/
theorem fnOf_ofIntervals (L : List (IBand B)) (i : ℕ) :
    (ofIntervals L).fnOf i = L[i]?.map fun b => b.2.2.2.2 := by
  unfold fnOf ofIntervals
  show ((L.map fun b => (b.2.2.1, b.2.2.2.1, b.2.2.2.2))[i]?.map fun b => b.2.2) = _
  rw [List.getElem?_map]
  cases L[i]? <;> rfl

/-- Sorting `0, …, n - 1` by a key gives a permutation of the range. -/
theorem sortedBy_perm (n : ℕ) (key : ℕ → ℕ) : (sortedBy n key).Perm (List.range n) := sortKey_perm _ _

/-- **Sorted disjoint intervals of total length `M` inside `[0, M)` start at the sums of the lengths before them.** -/
theorem startOn_sortedBy (n M : ℕ) (key len : ℕ → ℕ) (hpos : ∀ i < n, 0 < len i)
    (hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ y, ¬ (key i ≤ y ∧ y < key i + len i ∧ key j ≤ y ∧ y < key j + len j))
    (hin : ∀ i < n, key i + len i ≤ M) (hsum : ((List.range n).map len).sum = M) {i : ℕ} (hi : i < n) :
    startOn len (sortedBy n key) i = key i := by
  have hp := sortedBy_perm n key
  have hcov := cover_of_disjoint n M key len hdisj hin hsum
  have key' := startOn_of_sorted key len 0 (sortedBy n key) (hp.nodup_iff.mpr List.nodup_range)
    (sortKey_sorted key (List.range n))
    (fun k hk => hpos k (List.mem_range.mp (hp.mem_iff.mp hk))) (fun k _ => Nat.zero_le _)
    (fun k hk k' hk' hkk' y => hdisj k (List.mem_range.mp (hp.mem_iff.mp hk)) k' (List.mem_range.mp (hp.mem_iff.mp hk'))
      hkk' y)
    (fun y _ hy => by
      rw [Nat.zero_add, (hp.map _).sum_eq, hsum] at hy
      obtain ⟨k, hk, h1, h2⟩ := hcov y hy
      exact ⟨k, hp.mem_iff.mpr (List.mem_range.mpr hk), h1, h2⟩)
    i (hp.mem_iff.mpr (List.mem_range.mpr hi))
  rwa [Nat.zero_add] at key'

/-- **The system of interval bands has the given intervals.** -/
theorem ofIntervals_spec {L : List (IBand B)} (hpos : ∀ b ∈ L, 0 < b.2.2.1)
    (hdisjS : ∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j → ∀ y,
      ¬ (L[i].1 ≤ y ∧ y < L[i].1 + L[i].2.2.1 ∧ L[j].1 ≤ y ∧ y < L[j].1 + L[j].2.2.1))
    (hinS : ∀ b ∈ L, b.1 + b.2.2.1 ≤ iTotal L)
    (hdisj : ∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j → ∀ y,
      ¬ (L[i].2.1 ≤ y ∧ y < L[i].2.1 + L[i].2.2.1 ∧ L[j].2.1 ≤ y ∧ y < L[j].2.1 + L[j].2.2.1))
    (hin : ∀ b ∈ L, b.2.1 + b.2.2.1 ≤ iTotal L) :
    (ofIntervals L).WF ∧ (ofIntervals L).size = iTotal L ∧
      ∀ i (hi : i < L.length), (ofIntervals L).srcStart i = L[i].1 ∧ (ofIntervals L).imgStart i = L[i].2.1 ∧
        (ofIntervals L).lenOf i = L[i].2.2.1 ∧ (ofIntervals L).revOf i = L[i].2.2.2.1 ∧
        (ofIntervals L).fnOf i = some L[i].2.2.2.2 := by
  have hlen : ∀ i (hi : i < L.length), (ofIntervals L).lenOf i = L[i].2.2.1 := by
    intro i hi
    rw [lenOf_ofIntervals, List.getElem?_eq_getElem hi]
    rfl
  have hskey : ∀ i (hi : i < L.length), srcKey L i = L[i].1 := by
    intro i hi
    rw [srcKey, List.getElem?_eq_getElem hi]
    rfl
  have hkey : ∀ i (hi : i < L.length), imgKey L i = L[i].2.1 := by
    intro i hi
    rw [imgKey, List.getElem?_eq_getElem hi]
    rfl
  have hsrc : (ofIntervals L).src = sortedBy L.length (srcKey L) := rfl
  have himg : (ofIntervals L).img = sortedBy L.length (imgKey L) := rfl
  have hperm : (ofIntervals L).img.Perm (ofIntervals L).src := by
    rw [himg, hsrc]
    exact (sortedBy_perm _ _).trans (sortedBy_perm _ _).symm
  have hposR : ∀ i < L.length, 0 < (ofIntervals L).lenOf i := by
    intro i hi
    rw [hlen i hi]
    exact hpos _ (List.getElem_mem hi)
  have hsum : ((List.range L.length).map (ofIntervals L).lenOf).sum = iTotal L := by
    unfold iTotal
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hlen k (by simpa using h1)
  have hsize : (ofIntervals L).size = iTotal L := by
    unfold size
    rw [hsrc, ((sortedBy_perm _ _).map _).sum_eq, hsum]
  refine ⟨⟨by rw [hsrc]; exact (sortedBy_perm _ _).nodup_iff.mpr List.nodup_range, hperm,
    fun i hi => hposR i (List.mem_range.mp ((sortedBy_perm _ _).mem_iff.mp (hsrc ▸ hi)))⟩, hsize,
    fun i hi => ⟨?_, ?_, hlen i hi, ?_, ?_⟩⟩
  · unfold srcStart
    rw [hsrc, startOn_sortedBy L.length (iTotal L) (srcKey L) (ofIntervals L).lenOf hposR
      (fun i hi j hj hij y => by rw [hskey i hi, hskey j hj, hlen i hi, hlen j hj]; exact hdisjS i hi j hj hij y)
      (fun i hi => by rw [hskey i hi, hlen i hi]; exact hinS _ (List.getElem_mem hi)) hsum hi, hskey i hi]
  · unfold imgStart
    rw [himg, startOn_sortedBy L.length (iTotal L) (imgKey L) (ofIntervals L).lenOf hposR
      (fun i hi j hj hij y => by rw [hkey i hi, hkey j hj, hlen i hi, hlen j hj]; exact hdisj i hi j hj hij y)
      (fun i hi => by rw [hkey i hi, hlen i hi]; exact hin _ (List.getElem_mem hi)) hsum hi, hkey i hi]
  · rw [revOf_ofIntervals, List.getElem?_eq_getElem hi]
    rfl
  · rw [fnOf_ofIntervals, List.getElem?_eq_getElem hi]
    rfl

/-- Two interval bands with disjoint source intervals. -/
def SrcDisj {B : Type} (b b' : IBand B) : Prop := ∀ y, ¬ (b.1 ≤ y ∧ y < b.1 + b.2.2.1 ∧ b'.1 ≤ y ∧ y < b'.1 + b'.2.2.1)

/-- Two interval bands with disjoint image intervals. -/
def ImgDisj {B : Type} (b b' : IBand B) : Prop :=
  ∀ y, ¬ (b.2.1 ≤ y ∧ y < b.2.1 + b.2.2.1 ∧ b'.2.1 ≤ y ∧ y < b'.2.1 + b'.2.2.1)

/-- A symmetric pairwise relation on a list of interval bands holds for every two distinct
    positions. -/
theorem disj_of_pairwise {B : Type} {D : IBand B → IBand B → Prop} (hsymm : ∀ b b', D b b' → D b' b)
    {L : List (IBand B)} (h : L.Pairwise D) : ∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j → D L[i] L[j] := by
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1
  · exact List.pairwise_iff_getElem.mp h i j hi hj h1
  · exact hsymm _ _ (List.pairwise_iff_getElem.mp h j i hj hi h1)

/-- **The system of interval bands has the given intervals** (disjointness as pairwise conditions). -/
theorem ofIntervals_spec' {L : List (IBand B)} (hpos : ∀ b ∈ L, 0 < b.2.2.1) (hdisjS : L.Pairwise SrcDisj)
    (hinS : ∀ b ∈ L, b.1 + b.2.2.1 ≤ iTotal L) (hdisj : L.Pairwise ImgDisj)
    (hin : ∀ b ∈ L, b.2.1 + b.2.2.1 ≤ iTotal L) :
    (ofIntervals L).WF ∧ (ofIntervals L).size = iTotal L ∧
      ∀ i (hi : i < L.length), (ofIntervals L).srcStart i = L[i].1 ∧ (ofIntervals L).imgStart i = L[i].2.1 ∧
        (ofIntervals L).lenOf i = L[i].2.2.1 ∧ (ofIntervals L).revOf i = L[i].2.2.2.1 ∧
        (ofIntervals L).fnOf i = some L[i].2.2.2.2 :=
  ofIntervals_spec hpos
    (disj_of_pairwise (D := SrcDisj) (fun _ _ h y hy => h y ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩) hdisjS) hinS
    (disj_of_pairwise (D := ImgDisj) (fun _ _ h y hy => h y ⟨hy.2.2.1, hy.2.2.2, hy.1, hy.2.1⟩) hdisj) hin

end System

end SymPlGH.Algorithm.Bands
