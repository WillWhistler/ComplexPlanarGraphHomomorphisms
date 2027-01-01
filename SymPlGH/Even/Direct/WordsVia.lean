module

public import SymPlGH.Even.Direct.Degree.DegreeTwoMoveA

/-!
# The words of the ribbons through a sequence of writer steps

See Section 14. The history of a move compares the word of every ribbon of the new
drawing with the replay of the record; for this the ribbons of the new drawing are classified step by step: a ribbon
of the new drawing is a ribbon of the old drawing with the same word, or one of the ribbons the step creates, with
its word (`WordsVia`, composed by `WordsVia.trans`). The steps are: extending the word program, rewriting a region with
fresh ribbons at given addresses, merging a region, and renaming by a permutation. The words of the ribbons are read
at their addresses, which lie inside the word program and are named once (`NamesOK`), an invariant of these steps.

* `WordsVia`, `WordsVia.trans`, `WordsVia.mono`, `wordsVia_extendWords`, `wordsVia_replaceRegion`,
  `wordsVia_mergeRegion`, `wordsVia_rename`.
* `NamesOK`, its preservation, `macroWord_extendWords'`, `word_crossAt'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Every ribbon of `m'` is a ribbon of `m` with the same word, or satisfies `F` with its word in `m'`. -/
def WordsVia (m m' : Macro) (F : ℕ → Word → Prop) : Prop :=
  ∀ e ∈ m'.2.1.map Prod.fst, (e ∈ m.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∨ F e (macroWord m' e)

/-- Words through two sequences of steps compose. -/
theorem WordsVia.trans {m₀ m₁ m₂ : Macro} {F G : ℕ → Word → Prop} (h₁ : WordsVia m₀ m₁ F) (h₂ : WordsVia m₁ m₂ G) :
    WordsVia m₀ m₂ (fun e w => F e w ∨ G e w) := by
  intro e he
  rcases h₂ e he with ⟨h1,hw⟩ | hG
  · rcases h₁ e h1 with ⟨h0,hw'⟩ | hF
    · exact Or.inl ⟨h0,hw.trans hw'⟩
    · exact Or.inr (Or.inl (by rw [hw]; exact hF))
  · exact Or.inr (Or.inr hG)

/-- Words through steps are monotone in the predicate. -/
theorem WordsVia.mono {m m' : Macro} {F G : ℕ → Word → Prop} (h : WordsVia m m' F) (hFG : ∀ e w, F e w → G e w) :
    WordsVia m m' G := fun e he => (h e he).imp_right (hFG e _)

/-- The ribbons of a drawing are named once and their addresses lie inside the word program. -/
def NamesOK (m : Macro) : Prop := (m.2.1.map Prod.fst).Nodup ∧ ∀ r ∈ m.2.1, r.2 < m.1.length

/-- A well-formed drawing has correct names. -/
theorem NamesOK.of_wellFormed {m : Macro} (wf : m.WellFormed) : NamesOK m := ⟨wf.names,wf.addresses⟩

/-- The address of a name of a drawing with correct names is in range. -/
theorem NamesOK.address_lt {m : Macro} (h : NamesOK m) {e : ℕ} (he : e ∈ m.2.1.map Prod.fst) :
    m.address e < m.1.length := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have lk : m.2.1.lookup r.1 = some r.2 := lookup_of_mem_nodup _ h.1 r.1 r.2 hr
  simp only [Macro.address,lk,Option.getD_some]
  exact h.2 r hr

/-- Extending the words keeps the word of a name of the drawing. -/
theorem macroWord_extendWords' (m : Macro) (h : NamesOK m) (more : WordProgram) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) : macroWord (m.extendWords more) e = macroWord m e := by
  unfold macroWord Macro.extendWords
  simp only
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have lk : m.2.1.lookup r.1 = some r.2 := lookup_of_mem_nodup _ h.1 r.1 r.2 hr
  rw [lk]
  exact WordProgram.word_append _ _ (h.2 r hr)

/-- The word at the crossing address is the crossing word. -/
theorem word_crossAt' (m : Macro) (h : NamesOK m) (ξ : List (ℕ × Bool))
    (inM : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    (m.withCross ξ).1.word (m.crossAt ξ) = crossWord (macroWord m) ξ :=
  word_crossNodes (macroWord m) m.address ξ m.1 fun e he => ⟨h.address_lt (inM e he),rfl⟩

/-- Extending the words keeps the names correct. -/
theorem NamesOK.extendWords {m : Macro} (h : NamesOK m) (more : WordProgram) : NamesOK (m.extendWords more) :=
  ⟨h.1,fun r hr => by
    have := h.2 r hr
    simp only [Macro.extendWords,List.length_append]
    omega⟩

/-- Replacing a region with fresh names keeps the names correct. -/
theorem NamesOK.replaceRegion {m : Macro} (h : NamesOK m) (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ)) (nd : (fresh.map Prod.fst).Nodup)
    (hf : ∀ x ∈ fresh.map Prod.fst, x ∈ m.2.1.map Prod.fst → x ∈ I) (addr : ∀ p ∈ fresh, p.2 < m.1.length) :
    NamesOK (m.replaceRegion R R' I fresh) := by
  refine ⟨?_,fun r hr => ?_⟩
  · simp only [Macro.replaceRegion,List.map_append]
    refine List.nodup_append.mpr ⟨h.1.sublist (List.Sublist.map _ List.filter_sublist),nd,?_⟩
    · intro a ha b hb e
      subst e
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hr',hI⟩ := List.mem_filter.mp hr
      simp only [decide_eq_true_eq] at hI
      exact hI (hf _ hb (List.mem_map_of_mem hr'))
  · simp only [Macro.replaceRegion,List.mem_append,List.mem_filter] at hr
    rcases hr with ⟨hr,-⟩ | hr
    · exact h.2 r hr
    · exact addr r hr

/-- Merging a region keeps the names correct. -/
theorem NamesOK.mergeRegion {m : Macro} (h : NamesOK m) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    NamesOK (m.mergeRegion R I pairs) :=
  ⟨h.1.sublist (List.Sublist.map _ List.filter_sublist),fun r hr => h.2 r (List.mem_filter.mp hr).1⟩

/-- Renaming keeps the names correct. -/
theorem NamesOK.rename {m : Macro} (h : NamesOK m) (σ : ℕ → ℕ) (inj : Function.Injective σ) :
    NamesOK (m.rename σ) := by
  refine ⟨?_,fun r hr => ?_⟩
  · simp only [Macro.rename,List.map_map]
    have : ((m.2.1.map fun r => (σ r.1,r.2)).map Prod.fst) = (m.2.1.map Prod.fst).map σ := by
      simp [List.map_map,Function.comp_def]
    simpa [this,Function.comp_def] using h.1.map inj
  · simp only [Macro.rename,List.mem_map] at hr
    obtain ⟨r',hr',rfl⟩ := hr
    exact h.2 r' hr'

/-- Extending the words gives words through the step. -/
theorem wordsVia_extendWords (m : Macro) (h : NamesOK m) (more : WordProgram) (F : ℕ → Word → Prop) :
    WordsVia m (m.extendWords more) F := fun e he =>
  Or.inl ⟨he,macroWord_extendWords' m h more e he⟩

/-- **The words after a rewritten region**: a kept ribbon keeps its word, a fresh ribbon reads its address. -/
theorem wordsVia_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (hf : ∀ x ∈ fresh.map Prod.fst, x ∈ m.2.1.map Prod.fst → x ∈ I) :
    WordsVia m (m.replaceRegion R R' I fresh) (fun e w => ∃ a, (e,a) ∈ fresh ∧ w = m.1.word a) := by
  intro e he
  rcases (mem_names_replaceRegion m R R' I fresh e).mp he with ⟨hm,hI⟩ | hF
  · by_cases hF : e ∈ fresh.map Prod.fst
    · exact absurd (hf e hF hm) hI
    · exact Or.inl ⟨hm,macroWord_replaceRegion m R R' I fresh e hI hF⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
    exact Or.inr ⟨p.2,hp,macroWord_replaceRegion_fresh m R R' I fresh nd p.1 p.2 hp (hf _ hF)⟩

/-- Merging a region gives words through the step. -/
theorem wordsVia_mergeRegion (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (F : ℕ → Word → Prop) : WordsVia m (m.mergeRegion R I pairs) F := fun e he => by
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  exact Or.inl ⟨hm,Macro.macroWord_mergeRegion m R I pairs e hI hS⟩

/-- **The words after a renaming**: a ribbon moved by the permutation carries the word of its original. -/
theorem wordsVia_rename (m : Macro) (σ : Equiv.Perm ℕ) :
    WordsVia m (m.rename σ) (fun e w => σ.symm e ≠ e ∧ σ.symm e ∈ m.2.1.map Prod.fst ∧ w = macroWord m (σ.symm e)) := by
  intro e he
  simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  have w : macroWord (m.rename σ) (σ r.1) = macroWord m r.1 := macroWord_rename σ.injective m r.1
  have back : σ.symm (σ r.1) = r.1 := σ.symm_apply_apply r.1
  by_cases hfix : σ r.1 = r.1
  · left
    refine ⟨by rw [hfix]; exact List.mem_map_of_mem hr,?_⟩
    rw [w,hfix]
  · right
    refine ⟨by rw [back]; exact fun h => hfix h.symm,by rw [back]; exact List.mem_map_of_mem hr,?_⟩
    rw [w,back]

/-- Every drawing has words through no steps. -/
theorem wordsVia_refl (m : Macro) (F : ℕ → Word → Prop) : WordsVia m m F := fun _ he => Or.inl ⟨he,rfl⟩

end SymPlGH.Record.Direct
