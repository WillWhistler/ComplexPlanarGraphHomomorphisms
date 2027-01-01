module

public import SymPlGH.Even.Direct.Leaf.LeafHistory
public import SymPlGH.Even.Direct.Degree.DegreeTwoShape

/-!
# The leaf-labelled words through the writes of a drawing

See Section 14. A ribbon is a name with the
address of its word, so the operations of the writers on a drawing that keep, merge or rename ribbons, or append nodes
to the word program, keep the leaf-labelled word of every kept ribbon, as they keep its word: the region replacement
(`Macro.leafWord_replaceRegion`, and a created ribbon reads the leaf-labelled word of its address,
`Macro.leafWord_replaceRegion_fresh`), the merge of ribbons (`Macro.leafWord_mergeRegion`), the extension of the word
program (`Macro.leafWord_extendWords`, `Macro.leafWord_extendEmpty`) and the renaming (`Macro.leafWord_rename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Macro

/-- Replacing a region keeps the leaf words of kept ribbons. -/
theorem leafWord_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) (e : ℕ)
    (notI : e ∉ I) (notFresh : e ∉ fresh.map Prod.fst) :
    (m.replaceRegion R R' I fresh).leafWord e = m.leafWord e := by
  unfold Macro.leafWord Macro.replaceRegion
  simp only
  rw [lookup_append_of_not_mem _ _ e notFresh, lookup_filter_of_keep _ _ e fun v => by simp [notI]]

/-- Replacing a region gives a fresh ribbon the leaf word at its address. -/
theorem leafWord_replaceRegion_fresh (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (e a : ℕ) (mem : (e, a) ∈ fresh) (notKept : e ∈ m.2.1.map Prod.fst → e ∈ I) :
    (m.replaceRegion R R' I fresh).leafWord e = m.1.leafWord a := by
  unfold Macro.leafWord Macro.replaceRegion
  simp only
  have none : (m.2.1.filter fun r => decide (r.1 ∉ I)).lookup e = none := by
    refine lookup_eq_none_of_not_mem _ e fun h => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have keep := (List.mem_filter.mp hr).2
    have inI := notKept (List.mem_map_of_mem (List.mem_filter.mp hr).1)
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at keep
    exact keep inI
  rw [lookup_append_of_none _ _ e none, lookup_of_mem_nodup _ nd e a mem]
  rfl

/-- Merging a region keeps the leaf words. -/
theorem leafWord_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) (e : ℕ)
    (eI : e ∉ I) (eS : e ∉ pairs.map Prod.snd) : (m.mergeRegion R I pairs).leafWord e = m.leafWord e := by
  unfold Macro.leafWord Macro.mergeRegion
  simp only
  rw [lookup_filter_of_keep _ _ e fun v => by simp [eI, eS]]

/-- Extending the words keeps the leaf words. -/
theorem leafWord_extendWords (m : Macro) (wf : m.WellFormed) (more : WordProgram) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) : (m.extendWords more).leafWord e = m.leafWord e := by
  unfold Macro.leafWord Macro.extendWords
  simp only
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have lk : m.2.1.lookup r.1 = some r.2 := lookup_of_mem_nodup _ wf.names r.1 r.2 hr
  rw [lk]
  exact WordProgram.leafWord_append _ _ (wf.addresses r hr)

/-- Adding the empty word at the end keeps the leaf-labelled word of every ribbon name. -/
theorem leafWord_extendEmpty (m : Macro) (wf : m.WellFormed) (e : ℕ) :
    (m.extendWords [.empty]).leafWord e = m.leafWord e := by
  by_cases he : e ∈ m.2.1.map Prod.fst
  · exact leafWord_extendWords m wf _ e he
  · unfold Macro.leafWord Macro.extendWords
    simp only
    rw [lookup_eq_none_of_not_mem _ e he]
    simp only [Option.getD_none]
    rcases Nat.eq_zero_or_pos m.1.length with h | h
    · have hm : m.1 = [] := List.eq_nil_of_length_eq_zero h
      rw [hm, WordProgram.leafWord_of_le [] (by simp)]
      exact WordProgram.leafWord_empty _ rfl
    · exact WordProgram.leafWord_append _ _ h

/-- Renaming moves the leaf words with the names. -/
theorem leafWord_rename {σ : ℕ → ℕ} (inj : Function.Injective σ) (m : Macro) (e : ℕ) :
    (m.rename σ).leafWord (σ e) = m.leafWord e := by
  unfold Macro.leafWord Macro.rename
  simp only [lookup_rename inj]

/-- Renaming by a transposition swaps the leaf words. -/
theorem leafWord_rename_swap (m : Macro) (a b e : ℕ) :
    (m.rename (Equiv.swap a b)).leafWord e = m.leafWord (Equiv.swap a b e) := by
  have := leafWord_rename (Equiv.swap a b).injective m (Equiv.swap a b e)
  rwa [Equiv.swap_apply_self] at this

end Macro

end SymPlGH.Record.Direct
