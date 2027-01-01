module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowOrder
public import SymPlGH.Paper.Section14PlusDiscFamilyRowUnique

/-! ## Order of the rows at reached stations (Lemma 14.36) -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {W A Ω : Type} (d : Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω)

/-- No row has a strict descendant later in the list. Two rows can have
the same position when their stations differ. -/
theorem plusDiscList_order :
    (plusDiscList d leaf stations).Pairwise (fun a b => a.2.1 <+: b.2.1 → a.2.1 = b.2.1) := by
  rw [plusDiscList, List.pairwise_flatMap]
  constructor
  · intro e _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ _ => rfl
  · rw [List.pairwise_reverse]
    refine (discPrunedFamily_order leaf d).imp ?_
    intro a b hn x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact fun hp => (hn hp).elim

/-- Every row at a strict descendant lies before the row that refers to it. -/
theorem plusDiscList_descendant_lt {i j : ℕ} (hi : i < (plusDiscList d leaf stations).length)
    (hj : j < (plusDiscList d leaf stations).length)
    (hp : (plusDiscList d leaf stations)[i].2.1 <+: (plusDiscList d leaf stations)[j].2.1)
    (hne : (plusDiscList d leaf stations)[i].2.1 ≠ (plusDiscList d leaf stations)[j].2.1) : j < i := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hne (List.pairwise_iff_getElem.mp (plusDiscList_order d leaf stations) i j hi hj h hp)).elim
  · exact (hne rfl).elim
  · exact h

variable [DecidableEq Ω]

/-- Row number found from a position and its station. -/
def plusRowIdx (p : List Step) (ω : Ω) : ℕ :=
  ((plusDiscList d leaf stations).map Prod.snd).idxOf (p, ω)

theorem plusRowIdx_get (hs : ∀ δ p, (stations δ p).Nodup)
    (i : ℕ) (hi : i < (plusDiscList d leaf stations).length) :
    plusRowIdx d leaf stations (plusDiscList d leaf stations)[i].2.1 (plusDiscList d leaf stations)[i].2.2 = i := by
  have h := (plusDiscList_pos_nodup d leaf stations hs).idxOf_getElem i (by simpa)
  rw [List.getElem_map] at h
  exact h

theorem plusRowIdx_mem (hs : ∀ δ p, (stations δ p).Nodup)
    {δ : Disc W A} {p : List Step} {ω : Ω} (hm : (δ, p, ω) ∈ plusDiscList d leaf stations) :
    ∃ h : plusRowIdx d leaf stations p ω < (plusDiscList d leaf stations).length,
      (plusDiscList d leaf stations)[plusRowIdx d leaf stations p ω] = (δ, p, ω) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  have h := plusRowIdx_get d leaf stations hs i hi
  rw [e] at h
  change plusRowIdx d leaf stations p ω = i at h
  rw [h]
  exact ⟨hi, e⟩

theorem plusRowIdx_child_lt (hs : ∀ δ p, (stations δ p).Nodup)
    {i : ℕ} (hi : i < (plusDiscList d leaf stations).length)
    {δ : Disc W A} {q : List Step} {ω : Ω} (hq : q ≠ [])
    (hm : (δ, (plusDiscList d leaf stations)[i].2.1 ++ q, ω) ∈ plusDiscList d leaf stations) :
    plusRowIdx d leaf stations ((plusDiscList d leaf stations)[i].2.1 ++ q) ω < i := by
  obtain ⟨hj, he⟩ := plusRowIdx_mem d leaf stations hs hm
  refine plusDiscList_descendant_lt d leaf stations hi hj ?_ ?_
  · rw [he]
    exact ⟨q, rfl⟩
  · rw [he]
    simpa using hq

end SymPlGH.Paper.Section14Record
