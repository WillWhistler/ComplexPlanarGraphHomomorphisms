module

public import SymPlGH.Even.Direct.Leaf.LeafStepWords
public import SymPlGH.Even.Direct.ClearStepLabels

/-!
# The leaf-labelled replay of the events of a clearing and of a corner pass

Lemmas 14.23, 14.34 and 14.37 (in replay retain only old letters; at a join concatenate the two lists, at a turn reverse
and dualize; thus forward replay of a recorded operation preserves the origin and transported position of every
surviving old letter). Labelled
words that reproduce the leaf-labelled words of the ribbons of old letters of a drawing still do so after a clearing
(`leafReplaysOn_clearOpt`) and after a corner pass (`leafReplaysOn_passOpt`): the labelled replay of their events
(`replay_clearEvents_labels`, `replay_passEvents_labels`) writes on every new ribbon of old letters the leaf-labelled
word the step gives it (`leafClearOpt_words`, `leafPassOpt_words`), and leaves the kept ribbons alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled replay of a clearing** (Lemmas 14.7, 14.23, 14.34 and 14.37): its bundles and the middles of its
moved chain receive the concatenated leaf-labelled word of the cleared chain; its new legs read the word of the root,
which is not old. -/
theorem leafReplaysOn_clearOpt (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (inRoot : root ∈ m.2.1.map Prod.fst)
    (rootOut : root ∉ (linkLegs root links).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (rootWord : ∃ a ∈ macroWord m root, a.1 ∉ T.oldLetters)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (fresh : ∀ w ∈ B :: (chainMiddles ts ++ [B']), L w = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ ∀ w ∈ B :: (chainMiddles ts ++ [B']), tmp j ≠ w) :
    LeafReplaysOn T.oldLetters (T.clearOpt m s root links ts B B' e₀)
      (replayRecord L (if links = [] then [] else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B')) ∧
    ∀ x, x ∉ B :: (chainMiddles ts ++ [B']) → (∀ j, x ≠ tmp j) →
      replayRecord L (if links = [] then [] else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B') x = L x := by
  have off₀ := (T.replaysOn_clearOpt m h s root links ts B B' e₀ inRoot rootOut inCross BNew B'New BB' tsFresh ndts
    rootWord oldCross tmp inj L rep.replays_on freshT fresh tmpOut).2
  refine ⟨?_, off₀⟩
  obtain ⟨-,words⟩ := T.leafClearOpt_words m h s root links ts B B' e₀ inRoot rootOut inCross BNew B'New BB' tsFresh
    ndts
  by_cases hl : links = []
  · have e₁ : T.clearOpt m s root links ts B B' e₀ = m := by unfold clearOpt; simp [hl]
    have e₂ : (if links = [] then ([] : List WiringEvent) else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B') = [] := by simp [hl]
    rw [e₁,e₂]
    exact rep
  have e₂ : (if links = [] then ([] : List WiringEvent) else
      clearEvents (fun e => (macroWord m e).length) tmp links ts B B') =
      clearEvents (fun e => (macroWord m e).length) tmp links ts B B' := by simp [hl]
  rw [e₂] at off₀ ⊢
  -- the outputs of the events are fresh and distinct
  have midFresh : ∀ x ∈ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B' := fun x hx =>
    tsFresh x (List.mem_append_right _ hx)
  have outsFresh : ∀ w ∈ B :: (chainMiddles ts ++ [B']), w ∉ m.2.1.map Prod.fst := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact BNew
    rcases List.mem_append.mp hw with hw | hw
    · exact (midFresh w hw).1
    · rw [List.mem_singleton.mp hw]; exact B'New
  have nd : (B :: (chainMiddles ts ++ [B'])).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hB => ?_,List.nodup_append.mpr ⟨(List.nodup_append.mp ndts).2.1,
      List.nodup_singleton _,fun a ha c hc e => ?_⟩⟩
    · rcases List.mem_append.mp hB with hB | hB
      · exact (midFresh B hB).2.1 rfl
      · exact BB' (List.mem_singleton.mp hB)
    · rw [List.mem_singleton.mp hc] at e
      exact (midFresh a ha).2.2 e
  -- the crossed ribbons carry old letters, so the labelled words reproduce their leaf-labelled words
  have crossL : ∀ p ∈ chainCross links, L p.1 = m.leafWord p.1 := fun p hp =>
    rep p.1 (inCross p.1 (List.mem_map_of_mem hp)) (oldCross p.1 (List.mem_map_of_mem hp))
  obtain ⟨wW,-⟩ := replay_clearEvents_labels (fun e => (macroWord m e).length) tmp inj links ts B B' L
    (fun p hp => by rw [crossL p hp, ← Macro.map_fst_leafWord, List.length_map])
    freshT (fresh B List.mem_cons_self) (fun w hw => fresh w (List.mem_cons_of_mem _ hw))
    (List.nodup_cons.mp nd).2 (List.nodup_cons.mp nd).1
    (fun j => ⟨(tmpOut j).2 B List.mem_cons_self,
      fun p hp e => (tmpOut j).1 (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)),
      fun w hw => (tmpOut j).2 w (List.mem_cons_of_mem _ hw)⟩)
    (fun p hp e => BNew (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)))
  have cross : (chainCross links).flatMap (crossLabelled L) =
      (chainCross links).flatMap (crossLabelled m.leafWord) := flatMap_crossLabelled_congr crossL
  refine rep.step words (fun e he => off₀ e (fun h' => outsFresh e h' he) (fun j h' => (tmpOut j).1 (h' ▸ he)))
    (fun e _ hF hold => ?_)
  rcases hF with ⟨-,hB,hw⟩ | ⟨-,-,hw⟩
  · rw [hw, ← cross]
    refine wW e ?_
    rcases hB with rfl | rfl | hmid
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmid)
  · exfalso
    obtain ⟨a,ha,hna⟩ := rootWord
    rw [← Macro.map_fst_leafWord, hw, Macro.map_fst_leafWord] at hold
    exact hna (hold a ha)

/-- **The leaf-labelled replay of a corner pass** (Lemmas 14.9, 14.23, 14.34 and 14.37): its two bundles receive the
concatenated leaf-labelled word of the crossings of the passed path, every renamed old ribbon of a passed leaf the
leaf-labelled word of its original; its new leg reads the word of the corner leg, which is not old. -/
theorem leafReplaysOn_passOpt (m : Macro) (h : NamesOK m) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (nd : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (inI : ∀ e ∈ h₀ :: pathInternal fs, e ∈ m.2.1.map Prod.fst)
    (inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) (inℓ : ℓ ∈ m.2.1.map Prod.fst)
    (ℓWord : ∃ a ∈ macroWord m ℓ, a.1 ∉ T.oldLetters)
    (oldOld : ∀ e ∈ fs.flatMap leafOld, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e) :
    LeafReplaysOn T.oldLetters (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀)
      (replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B')) ∧
    ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
      replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B') x = L x := by
  have off₀ := (T.replaysOn_passOpt m h s σ fs ℓ a b h₀ g B B' e₀ freshNew nd inI inOld inℓ ℓWord oldOld tmp inj L
    rep.replays_on freshT freshB freshB' freshσ tmpOut).2
  refine ⟨?_, off₀⟩
  obtain ⟨-,words⟩ := T.leafPassOpt_words m h s σ fs ℓ a b h₀ g B B' e₀ freshNew nd inI inOld inℓ
  by_cases hf : fs = []
  · have e₁ : T.passOpt m s σ fs ℓ a b h₀ g B B' e₀ = m := by unfold passOpt; simp [hf]
    have e₂ : (if fs = [] then ([] : List WiringEvent) else
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B') = [] := by simp [hf]
    rw [e₁,e₂]
    exact rep
  have e₂ : (if fs = [] then ([] : List WiringEvent) else
      passEvents (fun e => (macroWord m e).length) tmp σ fs B B') =
      passEvents (fun e => (macroWord m e).length) tmp σ fs B B' := by simp [hf]
  rw [e₂] at off₀ ⊢
  have σFresh : ∀ e ∈ fs.flatMap leafOld, σ e ∉ m.2.1.map Prod.fst := fun e he =>
    freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have BFresh : B ∉ m.2.1.map Prod.fst := freshNew _ (by simp)
  have B'Fresh : B' ∉ m.2.1.map Prod.fst := freshNew _ (by simp)
  have ndσ : ((fs.flatMap leafOld).map σ).Nodup := (List.nodup_append.mp nd).1
  have BB' : B ≠ B' := by
    have := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).1
    exact fun e => this (by rw [e]; exact List.mem_cons_self)
  have ne : ∀ {x y : ℕ}, x ∈ m.2.1.map Prod.fst → y ∉ m.2.1.map Prod.fst → y ≠ x := fun hx hy e => hy (e ▸ hx)
  -- the bundles are none of the renamed old ribbons
  have apart := (List.nodup_append.mp nd).2.2
  have Bσ : ∀ e ∈ fs.flatMap leafOld, B ≠ σ e := fun e he h' =>
    apart (σ e) (List.mem_map_of_mem he) B (by simp) h'.symm
  have B'σ : ∀ e ∈ fs.flatMap leafOld, B' ≠ σ e := fun e he h' =>
    apart (σ e) (List.mem_map_of_mem he) B' (by simp) h'.symm
  -- the old ribbons of the passed leaves carry old letters, so the labelled words reproduce their leaf-labelled words
  have oldL : ∀ e ∈ fs.flatMap leafOld, L e = m.leafWord e := fun e he => rep e (inOld e he) (oldOld e he)
  obtain ⟨wB,wB',wσ,-⟩ := replay_passEvents_labels (fun e => (macroWord m e).length) tmp σ inj fs B B' L
    (fun e he => by rw [oldL e he, ← Macro.map_fst_leafWord, List.length_map]) freshT freshB freshB' freshσ BB' ndσ
    (fun j => ⟨(tmpOut j).2.1,(tmpOut j).2.2.1,fun e he => ⟨ne (inOld e he) (tmpOut j).1,(tmpOut j).2.2.2 e he⟩⟩)
    (fun e he => ⟨ne (inOld e he) BFresh,ne (inOld e he) B'Fresh,Bσ e he,B'σ e he,
      fun e' he' => ne (inOld e' he') (σFresh e he)⟩)
  have cross : (pathCrossings fs).flatMap (crossLabelled L) =
      (pathCrossings fs).flatMap (crossLabelled m.leafWord) :=
    flatMap_crossLabelled_congr fun p hp => oldL p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp))
  have notσ : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (fs.flatMap leafOld).map σ := fun e he h' => by
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp h'
    exact σFresh e' he' he
  refine rep.step words (fun e he => off₀ e (ne he BFresh).symm (ne he B'Fresh).symm (notσ e he)
    (fun j h' => (tmpOut j).1 (h' ▸ he))) (fun e _ hF hold => ?_)
  rcases hF with ⟨e',he',rfl,hw⟩ | ⟨-,hw⟩ | ⟨hB,hw⟩
  · rw [hw, ← oldL e' he']; exact wσ e' he'
  · exfalso
    obtain ⟨a,ha,hna⟩ := ℓWord
    rw [← Macro.map_fst_leafWord, hw, Macro.map_fst_leafWord] at hold
    exact hna (hold a ha)
  · rw [hw, ← cross]
    rcases hB with rfl | rfl
    · exact wB
    · exact wB'

end ReplayTable

end SymPlGH.Record.Direct
