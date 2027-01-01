module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalks

/-!
# Splitting an overlap into two classes of positions

See Lemma 10.8 and Theorem 15.22.

The site types are split by a Boolean `lab` and the spinors by a Boolean `cls`, such that a block
of a spinor of class `b` sits on sites of class `b`. Relabel the positions by `splitOrder`: the
positions of class `true` in order, then those of class `false` (`overlapValue_relabel`). Reorder
both block lists so that the blocks of class `true` come first (`overlapValue_reorder`). Then the
overlap is the product of the overlaps of the two parts (`overlapValue_append`), up to the sign of
the two reorderings (`overlapValue_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-! ### Selecting indices of a list -/

section Select

variable {α : Type}

/-- The entries of a list paired with their indices. -/
def enumPos (l : List α) : List (ℕ × α) := l.mapIdx fun i a => (i, a)

/-- Enumerating positions keeps the length. -/
theorem length_enumPos (l : List α) : (enumPos l).length = l.length := by simp [enumPos]

/-- Forgetting the positions of an enumerated list recovers the list. -/
theorem map_snd_enumPos (l : List α) : (enumPos l).map Prod.snd = l := by
  apply List.ext_getElem <;> simp [enumPos]

/-- The positions of the enumeration are the range. -/
theorem map_fst_enumPos (l : List α) : (enumPos l).map Prod.fst = List.range l.length := by
  apply List.ext_getElem <;> simp [enumPos]

/-- The enumeration consists of the positions paired with their entries. -/
theorem mem_enumPos {l : List α} {e : ℕ × α} : e ∈ enumPos l ↔ ∃ h : e.1 < l.length, l[e.1] = e.2 := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < l.length := by simpa [length_enumPos] using hi
    exact ⟨by simpa [enumPos] using hi', by simp [enumPos]⟩
  · rintro ⟨h, he⟩
    have hi : e.1 < (enumPos l).length := by rwa [length_enumPos]
    have : (enumPos l)[e.1] = e := by
      obtain ⟨a, b⟩ := e
      simp only at he h
      simp [enumPos, he]
    exact this ▸ List.getElem_mem hi

/-- The indices of the entries satisfying `h`, in order. -/
def selIdx (h : α → Bool) (l : List α) : List ℕ := ((enumPos l).filter fun e => h e.2).map Prod.fst

/-- The selected indices are the positions whose entries satisfy the test. -/
theorem mem_selIdx {h : α → Bool} {l : List α} {p : ℕ} :
    p ∈ selIdx h l ↔ ∃ hp : p < l.length, h l[p] = true := by
  unfold selIdx
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hh⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mem_enumPos.mp he
    exact ⟨h1, h2 ▸ hh⟩
  · rintro ⟨hp, hh⟩
    exact ⟨(p, l[p]), ⟨mem_enumPos.mpr ⟨hp, rfl⟩, hh⟩, rfl⟩

/-- Reading the selected positions of a list gives its filter. -/
theorem filterMap_selIdx (h : α → Bool) (l : List α) :
    (selIdx h l).filterMap (fun p => l[p]?) = l.filter h := by
  unfold selIdx
  rw [List.filterMap_map]
  have : ∀ e ∈ (enumPos l).filter (fun e => h e.2), ((fun p => l[p]?) ∘ Prod.fst) e = some e.2 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_enumPos.mp (List.mem_filter.mp he).1
    simp [List.getElem?_eq_getElem h1, h2]
  rw [List.filterMap_congr rfl this,
    show (fun x : ℕ × α => some x.2) = some ∘ Prod.snd from rfl, List.filterMap_eq_map,
    show (fun e : ℕ × α => h e.2) = h ∘ Prod.snd from rfl, ← List.filter_map, map_snd_enumPos]

/-- The number of selected positions is the length of the filter. -/
theorem length_selIdx (h : α → Bool) (l : List α) : (selIdx h l).length = (l.filter h).length := by
  rw [← filterMap_selIdx]
  symm
  have hlt : ∀ p ∈ selIdx h l, p < l.length := fun p hp => (mem_selIdx.mp hp).1
  have key : ∀ ps : List ℕ, (∀ p ∈ ps, p < l.length) →
      (ps.filterMap fun p => l[p]?).length = ps.length := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hps
      have hp := hps p (by simp)
      rw [List.filterMap_cons, List.getElem?_eq_getElem hp]
      simp only [List.length_cons]
      rw [ih fun q hq => hps q (List.mem_cons_of_mem _ hq)]
  exact key _ hlt

/-- The indices of the entries satisfying `h`, then those of the others. -/
def splitOrder (h : α → Bool) (l : List α) : List ℕ := selIdx h l ++ selIdx (fun a => !h a) l

/-- The split order is a permutation of the positions. -/
theorem splitOrder_perm (h : α → Bool) (l : List α) : (splitOrder h l).Perm (List.range l.length) := by
  unfold splitOrder selIdx
  rw [← List.map_append, ← map_fst_enumPos]
  exact (List.filter_append_perm (fun e => h e.2) (enumPos l)).map _

/-- Reading a list in split order gives the selected elements followed by the others. -/
theorem filterMap_splitOrder (h : α → Bool) (l : List α) :
    (splitOrder h l).filterMap (fun p => l[p]?) = l.filter h ++ l.filter (fun a => !h a) := by
  unfold splitOrder
  rw [List.filterMap_append, filterMap_selIdx, filterMap_selIdx]

/-- A selected position is placed among the first entries of the split order. -/
theorem idxOf_splitOrder_lt {h : α → Bool} {l : List α} {p : ℕ} (hp : p < l.length) (hh : h l[p] = true) :
    (splitOrder h l).idxOf p < (l.filter h).length := by
  unfold splitOrder
  have hm : p ∈ selIdx h l := mem_selIdx.mpr ⟨hp, hh⟩
  rw [List.idxOf_append_of_mem hm, ← length_selIdx]
  exact List.idxOf_lt_length_of_mem hm

/-- An unselected position is placed after the selected entries of the split order. -/
theorem idxOf_splitOrder_ge {h : α → Bool} {l : List α} {p : ℕ} (hp : p < l.length) (hh : h l[p] = false) :
    (l.filter h).length ≤ (splitOrder h l).idxOf p := by
  unfold splitOrder
  have hm : p ∉ selIdx h l := by
    intro hm
    obtain ⟨_, h'⟩ := mem_selIdx.mp hm
    rw [hh] at h'
    exact absurd h' (by simp)
  rw [List.idxOf_append_of_notMem hm, ← length_selIdx]
  omega

end Select

/-! ### The split of a raw pair -/

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

section Split

variable {m : ℕ} (lab : Fin S.types → Bool) (cls : Fin m → Bool)

/-- Blocks moved down by `k` positions. -/
def downBlocks (k : ℕ) (bl : List (Block m)) : List (Block m) :=
  bl.map fun β => (β.1, β.2.map (· - k))

/-- The blocks of class `true` of the relabelled list. -/
def splitBlocksQ (u : List (Fin S.types)) (bl : List (Block m)) : List (Block m) :=
  (relabelBlocks (splitOrder lab u) bl).filter fun β => cls β.1

/-- The blocks of class `false` of the relabelled list, moved down to the second part. -/
def splitBlocksP (u : List (Fin S.types)) (bl : List (Block m)) : List (Block m) :=
  downBlocks (u.filter lab).length
    ((relabelBlocks (splitOrder lab u) bl).filter fun β => !cls β.1)

/-- The pair on the positions of class `true`. -/
def splitRawQ (raw : RawProductPair S m) : RawProductPair S m :=
  (raw.1.filter lab, splitBlocksQ lab cls raw.1 raw.2.1, splitBlocksQ lab cls raw.1 raw.2.2)

/-- The pair on the positions of class `false`. -/
def splitRawP (raw : RawProductPair S m) : RawProductPair S m :=
  (raw.1.filter fun t => !lab t, splitBlocksP lab cls raw.1 raw.2.1, splitBlocksP lab cls raw.1 raw.2.2)

/-- The exponent of the reordering of a block list moving the blocks of class `true` first. -/
def splitExponent (par : Fin m → ZMod 2) (bl : List (Block m)) : ZMod 2 :=
  reorderExponent par bl (splitOrder (fun β => cls β.1) bl)

/-- Blocks of a class sit on sites of that class. -/
def ClassFit (spinors : SpinorList L S) (cls : Fin spinors.size → Bool) (bl : List (Block spinors.size)) :
    Prop :=
  ∀ β ∈ bl, ∀ f ∈ spinors.sites β.1, lab f = cls β.1

end Split

/-- Reordering blocks in split order gives the selected blocks followed by the others. -/
theorem reorderBlocks_splitOrder {m : ℕ} (h : Block m → Bool) (bl : List (Block m)) :
    reorderBlocks (splitOrder h bl) bl = bl.filter h ++ bl.filter fun β => !h β :=
  filterMap_splitOrder h bl

/-- Shifting down and back up by `k` recovers blocks whose positions are at least `k`. -/
theorem shiftBlocks_downBlocks {m : ℕ} (k : ℕ) (bl : List (Block m)) (h : ∀ p ∈ positions bl, k ≤ p) :
    shiftBlocks k (downBlocks k bl) = bl := by
  unfold shiftBlocks downBlocks
  rw [List.map_map]
  conv_rhs => rw [← List.map_id bl]
  apply List.map_congr_left
  intro β hβ
  simp only [Function.comp_apply, List.map_map, id]
  congr 1
  conv_rhs => rw [← List.map_id β.2]
  apply List.map_congr_left
  intro p hp
  have := h p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩)
  simp only [Function.comp_apply, id]
  omega

section Main

variable (spinors : SpinorList L S) (conj : L.K →+* L.K) (lab : Fin S.types → Bool)
  (cls : Fin spinors.size → Bool)

/-- After relabelling in split order, blocks of the first class lie in the first part and the
    others in the second. -/
theorem positions_relabel_class {u : List (Fin S.types)} {X : List (Block spinors.size)}
    (fit : BlocksFit spinors u X) (hc : ClassFit lab spinors cls X) :
    ∀ β ∈ relabelBlocks (splitOrder lab u) X, ∀ p ∈ β.2,
      (cls β.1 = true → p < (u.filter lab).length) ∧
      (cls β.1 = false → (u.filter lab).length ≤ p) := by
  intro β hβ p hp
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  have hfit := fit.2 α hα
  have hmem : u[p']? ∈ (spinors.sites α.1).map some := by
    rw [← hfit]; exact List.mem_map.mpr ⟨p', hp', rfl⟩
  obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
  have hlt : p' < u.length := by
    by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hte; exact absurd hte (by simp)
  have hut : u[p'] = t := by rw [List.getElem?_eq_getElem hlt] at hte; exact (Option.some.inj hte).symm
  have hl : lab u[p'] = cls α.1 := by rw [hut]; exact hc α hα t ht
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · exact idxOf_splitOrder_lt hlt (hl.trans h1)
  · exact idxOf_splitOrder_ge hlt (hl.trans h2)

variable {spinors lab cls}

/-- **The overlap split into the two classes of positions.** -/
theorem overlapValue_split {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {raw : RawProductPair S spinors.size} (hv : OverlapValid spinors raw)
    (hA : ClassFit lab spinors cls raw.2.1) (hB : ClassFit lab spinors cls raw.2.2) :
    OverlapValid spinors (splitRawQ lab cls raw) ∧ OverlapValid spinors (splitRawP lab cls raw) ∧
    overlapValue spinors conj raw =
      signOf L (splitExponent cls par (relabelBlocks (splitOrder lab raw.1) raw.2.1) +
        splitExponent cls par (relabelBlocks (splitOrder lab raw.1) raw.2.2)) *
      (overlapValue spinors conj (splitRawQ lab cls raw) *
        overlapValue spinors conj (splitRawP lab cls raw)) := by
  obtain ⟨u, A, B⟩ := raw
  set order := splitOrder lab u
  have hord : order.Perm (List.range u.length) := splitOrder_perm lab u
  have hword : relabelWord order u = u.filter lab ++ u.filter (fun t => !lab t) :=
    filterMap_splitOrder lab u
  set A' := relabelBlocks order A
  set B' := relabelBlocks order B
  have cA : BlocksCover spinors (relabelWord order u) A' := cover_relabel spinors hord hv.1
  have cB : BlocksCover spinors (relabelWord order u) B' := cover_relabel spinors hord hv.2
  have hlen : ∀ X : List (Block spinors.size), (relabelBlocks order X).length = X.length := by
    intro X; simp [relabelBlocks]
  -- the two classes of the relabelled blocks
  have one : ∀ X : List (Block spinors.size), BlocksCover spinors u X → ClassFit lab spinors cls X →
      let X' := relabelBlocks order X
      reorderBlocks (splitOrder (fun β => cls β.1) X') X' =
          X'.filter (fun β => cls β.1) ++
            shiftBlocks (u.filter lab).length (splitBlocksP lab cls u X) ∧
        BlocksCover spinors (u.filter lab) (splitBlocksQ lab cls u X) ∧
        BlocksCover spinors (u.filter fun t => !lab t) (splitBlocksP lab cls u X) := by
    intro X cX hcX X'
    have hpos := positions_relabel_class spinors lab cls cX.1 hcX
    have hshift : shiftBlocks (u.filter lab).length (splitBlocksP lab cls u X) =
        X'.filter fun β => !cls β.1 := by
      unfold splitBlocksP
      apply shiftBlocks_downBlocks
      intro p hp
      obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hp
      have hβ' := List.mem_filter.mp hβ
      exact (hpos β hβ'.1 p hpβ).2 (by simpa using hβ'.2)
    have hre : reorderBlocks (splitOrder (fun β => cls β.1) X') X' =
        X'.filter (fun β => cls β.1) ++ shiftBlocks (u.filter lab).length (splitBlocksP lab cls u X) := by
      rw [reorderBlocks_splitOrder, hshift]
    refine ⟨hre, ?_⟩
    have cX' : BlocksCover spinors (relabelWord order u) X' := cover_relabel spinors hord cX
    have hperm : X'.Perm (X'.filter (fun β => cls β.1) ++
        shiftBlocks (u.filter lab).length (splitBlocksP lab cls u X)) := by
      rw [hshift]; exact (List.filter_append_perm _ _).symm
    have cY := cover_perm spinors cX' hperm
    rw [hword] at cY
    exact cover_split spinors cY fun p hp => by
      obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hp
      have hβ' := List.mem_filter.mp hβ
      exact (hpos β hβ'.1 p hpβ).1 (by simpa using hβ'.2)
  obtain ⟨eA, qA, pA⟩ := one A hv.1 hA
  obtain ⟨eB, qB, pB⟩ := one B hv.2 hB
  refine ⟨⟨qA, qB⟩, ⟨pA, pB⟩, ?_⟩
  have h1 := overlapValue_relabel hord spinors conj hv
  have h2 := overlapValue_reorder spinors conj hpar (u := relabelWord order u) (A := A') (B := B')
    ⟨cA, cB⟩ (splitOrder_perm (fun β => cls β.1) A') (splitOrder_perm (fun β => cls β.1) B')
  rw [eA, eB, hword] at h2
  have h3 := overlapValue_append spinors conj (u₁ := u.filter lab) (u₂ := u.filter fun t => !lab t)
    (A₂ := splitBlocksP lab cls u A) (B₂ := splitBlocksP lab cls u B) (A₁ := splitBlocksQ lab cls u A)
    (B₁ := splitBlocksQ lab cls u B) ⟨qA, qB⟩
  unfold splitBlocksQ at h3
  rw [h3] at h2
  change overlapValue spinors conj (relabelWord order u, A', B') = _ at h1
  rw [hword] at h1
  rw [← h1]
  unfold splitExponent
  have hsq : ∀ e : ZMod 2, signOf L e * signOf L e = 1 := by
    intro e; unfold signOf; split_ifs <;> simp
  unfold splitRawQ splitRawP splitBlocksQ
  simp only
  rw [h2, ← mul_assoc, hsq, one_mul]

end Main

end SymPlGH.Evaluation.Odd.Overlap
