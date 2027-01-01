module

public import SymPlGH.Even.Direct.WordsVia

/-!
# The words of the ribbons created by a corner pass, a clearing and a fusion

Lemmas 14.7, 14.8 and 14.23. The corner pass creates the
renamed old ribbons of the passed leaves (each with the word of its original), the new leg (the word of the corner leg)
and the two bundles (the concatenated word of the crossings of the path) (`passOpt_words`); the clearing of a stem
creates its two bundles and the middles of the moved chain (the concatenated word of the crossings of the chain) and
the new legs (the word of the root) (`clearOpt_words`); the fusion of two corners keeps every ribbon but gives the leg
of the first corner the name of the leg of the second (`fuse_words`). Every other ribbon keeps its word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words after a corner pass** (Section 14). -/
theorem passOpt_words (m : Macro) (h : NamesOK m) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (nd : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (inI : ∀ e ∈ h₀ :: pathInternal fs, e ∈ m.2.1.map Prod.fst)
    (inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) (inℓ : ℓ ∈ m.2.1.map Prod.fst) :
    NamesOK (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) ∧
    WordsVia m (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) (fun e w =>
      (∃ e' ∈ fs.flatMap leafOld, e = σ e' ∧ w = macroWord m e') ∨ (e = g ∧ w = macroWord m ℓ) ∨
        ((e = B ∨ e = B') ∧ w = crossWord (macroWord m) (pathCrossings fs))) := by
  unfold passOpt
  split_ifs with hfs
  · exact ⟨h,wordsVia_refl m _⟩
  unfold passStep
  set ξ := pathCrossings fs with hξ
  set mw := m.withCross ξ with hmw
  have hw : NamesOK mw := h.extendWords _
  have namesW : mw.2.1.map Prod.fst = m.2.1.map Prod.fst := rfl
  have wordW : ∀ e ∈ m.2.1.map Prod.fst, macroWord mw e = macroWord m e := fun e he =>
    macroWord_extendWords' m h _ e he
  have crossIn : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he =>
    inOld e ((pathCrossings_perm fs).subset he)
  set fresh := bundlePassFresh mw σ (fs.flatMap leafOld) ℓ g B B' (m.crossAt ξ) (h₀ :: pathInternal fs) with hfresh
  have ndF : (fresh.map Prod.fst).Nodup := by rw [hfresh,bundlePassFresh_names]; exact nd
  have hf : ∀ x ∈ fresh.map Prod.fst, x ∈ mw.2.1.map Prod.fst → x ∈ h₀ :: pathInternal fs := by
    intro x hx hm
    rw [hfresh,bundlePassFresh_names] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd hm (freshNew x (List.mem_append_left _ hx))
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact absurd hm (freshNew _ (by simp))
      · exact absurd hm (freshNew _ (by simp))
      · exact absurd hm (freshNew _ (by simp))
      · exact List.mem_cons.mpr hx
  have addr : ∀ p ∈ fresh, p.2 < mw.1.length := by
    intro p hp
    simp only [hfresh,bundlePassFresh,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with ⟨e,he,rfl⟩ | (rfl | rfl | rfl) | ⟨e,he,rfl⟩
    · exact hw.address_lt (inOld e he)
    · exact hw.address_lt inℓ
    · exact Macro.crossAt_lt m ξ
    · exact Macro.crossAt_lt m ξ
    · exact hw.address_lt (inI e (List.mem_cons.mpr he))
  refine ⟨hw.replaceRegion _ _ _ fresh ndF hf addr,?_⟩
  have W₀ := wordsVia_replaceRegion mw (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
    (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (m.crossAt ξ)) (h₀ :: pathInternal fs) fresh ndF hf
  intro e he
  rcases W₀ e he with ⟨hm,hwd⟩ | ⟨p,hp,hwd⟩
  · exact Or.inl ⟨hm,by rw [hwd,wordW e hm]⟩
  · simp only [hfresh,bundlePassFresh,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at hp
    rcases hp with ⟨e',he',rfl,rfl⟩ | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨e',he',rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨e',he',rfl,by rw [hwd]; exact wordW e' (inOld e' he')⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by rw [hwd]; exact wordW ℓ inℓ⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,by rw [hwd]; exact word_crossAt' m h ξ crossIn⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,by rw [hwd]; exact word_crossAt' m h ξ crossIn⟩))
    · exact Or.inl ⟨inI e' (List.mem_cons.mpr he'),by rw [hwd]; exact wordW e' (inI e' (List.mem_cons.mpr he'))⟩

/-- A clearing step keeps the names admissible and carries the ribbon words. -/
theorem clearStep_words (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (hl : links ≠ []) (inRoot : root ∈ m.2.1.map Prod.fst)
    (rootOut : root ∉ (linkLegs root links).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    NamesOK (T.clearStep m s root links ts B B' e₀) ∧
    WordsVia m (T.clearStep m s root links ts B B' e₀) (fun e w =>
      (links ≠ [] ∧ (e = B ∨ e = B' ∨ e ∈ chainMiddles ts) ∧ w = crossWord (macroWord m) (chainCross links)) ∨
        (links ≠ [] ∧ e ∈ ts.map (·.2.1) ∧ w = macroWord m root)) := by
  unfold clearStep bundleChainStep
  set ξ := chainCross links with hξ
  set mw := m.withCross ξ with hmw
  have hw : NamesOK mw := h.extendWords _
  have wordW : ∀ e ∈ m.2.1.map Prod.fst, macroWord mw e = macroWord m e := fun e he =>
    macroWord_extendWords' m h _ e he
  set I := (linkLegs root links).tail.dropLast with hI
  set f₁ : List (ℕ × ℕ) := [(B,m.crossAt ξ),(B',m.crossAt ξ)] with hf₁
  have nd₁ : (f₁.map Prod.fst).Nodup := by simp [hf₁,BB']
  have hf₁' : ∀ x ∈ f₁.map Prod.fst, x ∈ mw.2.1.map Prod.fst → x ∈ I := by
    intro x hx hm
    simp only [hf₁,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd hm BNew
    · exact absurd hm B'New
  have addr₁ : ∀ p ∈ f₁, p.2 < mw.1.length := by
    intro p hp
    simp only [hf₁,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> exact Macro.crossAt_lt m ξ
  set R₁ := linkNodes (T.strip s) root links with hR₁
  set R₁' := [bundleNode e₀ (m.crossAt ξ) B' ξ,stripNode (T.strip s) root B B' (linkEnd root links),
    unbundleNode e₀ (m.crossAt ξ) B (chainPartner links) ξ] with hR₁'
  set mb := mw.replaceRegion R₁ R₁' I f₁ with hmb
  have hb : NamesOK mb := hw.replaceRegion _ _ _ f₁ nd₁ hf₁' addr₁
  have namesB : ∀ x, x ∈ mb.2.1.map Prod.fst → x ∈ m.2.1.map Prod.fst ∨ x = B ∨ x = B' := by
    intro x hx
    rcases (mem_names_replaceRegion mw R₁ R₁' I f₁ x).mp hx with ⟨hm,-⟩ | hF
    · exact Or.inl hm
    · simp only [hf₁,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hF
      exact Or.inr hF
  have rootB : root ∈ mb.2.1.map Prod.fst := (mem_names_replaceRegion mw R₁ R₁' I f₁ root).mpr (Or.inl ⟨inRoot,rootOut⟩)
  have rootF : root ∉ f₁.map Prod.fst := by
    simp only [hf₁,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨fun e => BNew (e ▸ inRoot),fun e => B'New (e ▸ inRoot)⟩
  have wRoot : macroWord mb root = macroWord m root := by
    rw [hmb,macroWord_replaceRegion mw R₁ R₁' I f₁ root rootOut rootF,wordW root inRoot]
  have BmB : B ∈ mb.2.1.map Prod.fst := (mem_names_replaceRegion mw R₁ R₁' I f₁ B).mpr (Or.inr (by simp [hf₁]))
  have wB : macroWord mb B = crossWord (macroWord m) ξ := by
    rw [hmb,macroWord_replaceRegion_fresh mw R₁ R₁' I f₁ nd₁ B (m.crossAt ξ) (by simp [hf₁])
      (fun hm => absurd hm BNew)]
    exact word_crossAt' m h ξ inCross
  have wB' : macroWord mb B' = crossWord (macroWord m) ξ := by
    rw [hmb,macroWord_replaceRegion_fresh mw R₁ R₁' I f₁ nd₁ B' (m.crossAt ξ) (by simp [hf₁])
      (fun hm => absurd hm B'New)]
    exact word_crossAt' m h ξ inCross
  set f₂ := moveStripFresh mb root B ts with hf₂
  have nd₂ : (f₂.map Prod.fst).Nodup := by rw [hf₂,moveStripFresh_names]; exact ndts
  have hf₂' : ∀ x ∈ f₂.map Prod.fst, x ∈ mb.2.1.map Prod.fst → x ∈ [root] := by
    intro x hx hm
    rw [hf₂,moveStripFresh_names] at hx
    obtain ⟨n₁,n₂,n₃⟩ := tsFresh x hx
    rcases namesB x hm with h' | h' | h'
    · exact absurd h' n₁
    · exact absurd h' n₂
    · exact absurd h' n₃
  have addr₂ : ∀ p ∈ f₂, p.2 < mb.1.length := by
    intro p hp
    simp only [hf₂,moveStripFresh,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨t,-,rfl⟩ | ⟨w,-,rfl⟩
    · exact hb.address_lt rootB
    · exact hb.address_lt BmB
  refine ⟨hb.replaceRegion _ _ _ f₂ nd₂ hf₂' addr₂,?_⟩
  have W₁ : WordsVia m mb (fun e w => (e = B ∨ e = B') ∧ w = crossWord (macroWord m) ξ) := by
    intro e he
    rcases (wordsVia_replaceRegion mw R₁ R₁' I f₁ nd₁ hf₁') e he with ⟨hm,hwd⟩ | ⟨a,ha,hwd⟩
    · exact Or.inl ⟨hm,by rw [hwd,wordW e hm]⟩
    · simp only [hf₁,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha
      rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨Or.inl rfl,by rw [hwd]; exact word_crossAt' m h ξ inCross⟩
      · exact Or.inr ⟨Or.inr rfl,by rw [hwd]; exact word_crossAt' m h ξ inCross⟩
  have W₂ : WordsVia mb (mb.replaceRegion [copyNode T.L (root :: ts.map (·.1)),
      stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
      (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root] f₂)
      (fun e w => (e ∈ chainMiddles ts ∧ w = crossWord (macroWord m) ξ) ∨ (e ∈ ts.map (·.2.1) ∧ w = macroWord m root)) := by
    intro e he
    rcases (wordsVia_replaceRegion mb _ _ [root] f₂ nd₂ hf₂') e he with ⟨hm,hwd⟩ | ⟨a,ha,hwd⟩
    · exact Or.inl ⟨hm,hwd⟩
    · simp only [hf₂,moveStripFresh,List.mem_append,List.mem_map,Prod.mk.injEq] at ha
      rcases ha with ⟨t,ht,rfl,rfl⟩ | ⟨w,hw',rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨List.mem_map_of_mem ht,by rw [hwd]; exact wRoot⟩)
      · exact Or.inr (Or.inl ⟨hw',by rw [hwd]; exact wB⟩)
  refine (W₁.trans W₂).mono fun e w hw' => ?_
  rcases hw' with ⟨hB,hw'⟩ | (⟨hM,hw'⟩ | ⟨hL,hw'⟩)
  · exact Or.inl ⟨hl,hB.elim Or.inl (fun h => Or.inr (Or.inl h)),hw'⟩
  · exact Or.inl ⟨hl,Or.inr (Or.inr hM),hw'⟩
  · exact Or.inr ⟨hl,hL,hw'⟩

/-- **The words after a clearing** (Section 14). -/
theorem clearOpt_words (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (inRoot : root ∈ m.2.1.map Prod.fst)
    (rootOut : root ∉ (linkLegs root links).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    NamesOK (T.clearOpt m s root links ts B B' e₀) ∧
    WordsVia m (T.clearOpt m s root links ts B B' e₀) (fun e w =>
      (links ≠ [] ∧ (e = B ∨ e = B' ∨ e ∈ chainMiddles ts) ∧ w = crossWord (macroWord m) (chainCross links)) ∨
        (links ≠ [] ∧ e ∈ ts.map (·.2.1) ∧ w = macroWord m root)) := by
  unfold clearOpt
  split_ifs with hl
  · exact ⟨h,wordsVia_refl m _⟩
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have names₁ : m₁.2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have word₁ : macroWord m₁ = macroWord m := funext (T.permCopy_word m _ _)
  have h₁ : NamesOK m₁ := h.replaceRegion _ _ [] [] List.nodup_nil (fun _ h' => absurd h' List.not_mem_nil)
    (fun _ h' => absurd h' List.not_mem_nil)
  have outs := revChain_out ts
  have mem_r : ∀ x, x ∈ (revChain ts).map (·.2.1) ++ chainMiddles (revChain ts) ↔ x ∈ ts.map (·.2.1) ++ chainMiddles ts := by
    intro x; rw [revChain_new, chainMiddles_of_outs _ _ outs]; simp
  obtain ⟨hN,hW⟩ := T.clearStep_words m₁ h₁ s root links (revChain ts) B B' e₀ hl (by rw [names₁]; exact inRoot) rootOut
    (by rw [names₁]; exact inCross) (by rw [names₁]; exact BNew) (by rw [names₁]; exact B'New) BB'
    (fun x hx => by rw [names₁]; exact tsFresh x ((mem_r x).mp hx))
    (by rw [revChain_new, chainMiddles_of_outs _ _ outs]
        exact ((List.reverse_perm _).append_right _).nodup_iff.mpr ndts)
  refine ⟨hN.replaceRegion _ _ [] [] List.nodup_nil (fun _ h' => absurd h' List.not_mem_nil)
    (fun _ h' => absurd h' List.not_mem_nil),fun e he => ?_⟩
  rw [T.permCopy_names_eq] at he
  rcases hW e he with ⟨hm,hw⟩ | hF
  · exact Or.inl ⟨by rwa [names₁] at hm,by rw [T.permCopy_word, hw, word₁]⟩
  · right
    rw [T.permCopy_word]
    rw [word₁] at hF
    rcases hF with ⟨h₁',h₂',h₃'⟩ | ⟨h₁',h₂',h₃'⟩
    · refine Or.inl ⟨h₁',?_,h₃'⟩
      rw [chainMiddles_of_outs _ _ outs] at h₂'
      exact h₂'
    · refine Or.inr ⟨h₁',?_,h₃'⟩
      rw [revChain_new] at h₂'
      exact List.mem_reverse.mp h₂'

/-- **The words after the fusion of two corners** (Section 14): the leg `ℓ` of the first corner takes the
name `ℓ'` of the leg of the second, the second leg and the host ribbon between the corners disappear. -/
theorem fuse_words (m₃ : Macro) (h : NamesOK m₃) (R R' : List MacroVertex) (ℓ ℓ' bx : ℕ)
    (inℓ : ℓ ∈ m₃.2.1.map Prod.fst) (ne : ℓ ≠ ℓ') :
    NamesOK ((m₃.replaceRegion R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)]).rename (Equiv.swap ℓ ℓ')) ∧
    WordsVia m₃ ((m₃.replaceRegion R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)]).rename (Equiv.swap ℓ ℓ'))
      (fun e w => e = ℓ' ∧ w = macroWord m₃ ℓ) := by
  set mr := m₃.replaceRegion R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] with hmr
  have nd : (([(ℓ,(m₃.2.1.lookup ℓ).getD 0)] : List (ℕ × ℕ)).map Prod.fst).Nodup := by simp
  have hf : ∀ x ∈ ([(ℓ,(m₃.2.1.lookup ℓ).getD 0)] : List (ℕ × ℕ)).map Prod.fst, x ∈ m₃.2.1.map Prod.fst →
      x ∈ [ℓ,ℓ',bx] := by
    intro x hx _; simp at hx; simp [hx]
  have hr : NamesOK mr := h.replaceRegion _ _ _ _ nd hf (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact h.address_lt inℓ)
  refine ⟨hr.rename _ (Equiv.swap ℓ ℓ').injective,?_⟩
  have W₁ : WordsVia m₃ mr (fun _ _ => False) := by
    intro e he
    rcases (wordsVia_replaceRegion m₃ R R' [ℓ,ℓ',bx] _ nd hf) e he with ⟨hm,hwd⟩ | ⟨a,ha,hwd⟩
    · exact Or.inl ⟨hm,hwd⟩
    · simp only [List.mem_singleton,Prod.mk.injEq] at ha
      obtain ⟨rfl,rfl⟩ := ha
      exact Or.inl ⟨inℓ,hwd⟩
  have ℓ'out : ℓ' ∉ mr.2.1.map Prod.fst := by
    intro hm
    rcases (mem_names_replaceRegion m₃ R R' [ℓ,ℓ',bx] _ ℓ').mp hm with ⟨-,hI⟩ | hF
    · exact hI (by simp)
    · simp at hF; exact ne hF.symm
  have W₂ := wordsVia_rename mr (Equiv.swap ℓ ℓ')
  refine (W₁.trans W₂).mono fun e w hw' => ?_
  rcases hw' with hF | ⟨hne,hm,hwd⟩
  · exact hF.elim
  · rw [Equiv.symm_swap] at hne hm hwd
    by_cases eℓ : e = ℓ
    · subst eℓ; rw [Equiv.swap_apply_left] at hm; exact absurd hm ℓ'out
    by_cases eℓ' : e = ℓ'
    · refine ⟨eℓ',?_⟩
      rw [hwd,eℓ',Equiv.swap_apply_right]
      have k := W₁ ℓ ((mem_names_replaceRegion m₃ R R' [ℓ,ℓ',bx] _ ℓ).mpr (Or.inr (by simp)))
      rcases k with ⟨-,k⟩ | k
      · exact k
      · exact k.elim
    · exact absurd (Equiv.swap_apply_of_ne_of_ne eℓ eℓ') hne

/-- The ribbons kept and created by a corner pass. -/
theorem passOpt_names (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ h₀ :: pathInternal fs →
      e ∈ (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).2.1.map Prod.fst) ∧
    (fs ≠ [] → ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'],
      x ∈ (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).2.1.map Prod.fst) := by
  unfold passOpt
  split_ifs with hfs
  · exact ⟨fun e he _ => he,fun h => absurd hfs h⟩
  unfold passStep
  refine ⟨fun e he hI => (mem_names_replaceRegion _ _ _ _ _ e).mpr (Or.inl ⟨he,hI⟩),fun _ x hx => ?_⟩
  refine (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inr ?_)
  rw [bundlePassFresh_names]
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ hx
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp

/-- The ribbons kept and created by a clearing. -/
theorem clearStep_names (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) (_hl : links ≠ []) (BRoot : B ≠ root) (B'Root : B' ≠ root) :
    (∀ e ∈ m.2.1.map Prod.fst, e ≠ root → e ∉ (linkLegs root links).tail.dropLast →
      e ∈ (T.clearStep m s root links ts B B' e₀).2.1.map Prod.fst) ∧
    (links ≠ [] → ∀ x ∈ B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts),
      x ∈ (T.clearStep m s root links ts B B' e₀).2.1.map Prod.fst) := by
  unfold clearStep bundleChainStep
  refine ⟨fun e he hr hI => ?_,fun _ x hx => ?_⟩
  · refine (mem_names_replaceRegion _ _ _ _ _ e).mpr (Or.inl ⟨?_,by simpa using hr⟩)
    exact (mem_names_replaceRegion _ _ _ _ _ e).mpr (Or.inl ⟨he,hI⟩)
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inl ⟨?_,by simpa using BRoot⟩)
      exact (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inr (by simp))
    rcases List.mem_cons.mp hx with rfl | hx
    · refine (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inl ⟨?_,by simpa using B'Root⟩)
      exact (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inr (by simp))
    · refine (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inr ?_)
      rw [moveStripFresh_names]; exact hx

/-- The optional clearing keeps every old name other than the root and the inner legs of the chain,
    and, when there are links, it has the bundle names `B`, `B'` and the middle names of the
    triples among its names. -/
theorem clearOpt_names (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) (BRoot : B ≠ root) (B'Root : B' ≠ root) :
    (∀ e ∈ m.2.1.map Prod.fst, e ≠ root → e ∉ (linkLegs root links).tail.dropLast →
      e ∈ (T.clearOpt m s root links ts B B' e₀).2.1.map Prod.fst) ∧
    (links ≠ [] → ∀ x ∈ B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts),
      x ∈ (T.clearOpt m s root links ts B B' e₀).2.1.map Prod.fst) := by
  unfold clearOpt
  split_ifs with hl
  · exact ⟨fun e he _ _ => he,fun h => absurd hl h⟩
  have names₁ : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).2.1 = m.2.1 :=
    T.permCopy_names_eq m _ _
  obtain ⟨k₁,k₂⟩ := T.clearStep_names (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)) s root
    links (revChain ts) B B' e₀ hl BRoot B'Root
  refine ⟨fun e he hr hI => ?_,fun hl' x hx => ?_⟩
  · rw [T.permCopy_names_eq]; exact k₁ e (by rw [names₁]; exact he) hr hI
  · rw [T.permCopy_names_eq]
    refine k₂ hl' x ?_
    rw [revChain_new, chainMiddles_of_outs _ _ (revChain_out ts)]
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hx ⊢
    exact hx

end ReplayTable

end SymPlGH.Record.Direct
