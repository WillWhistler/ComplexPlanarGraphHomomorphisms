module

public import SymPlGH.Even.Direct.StepWords
public import SymPlGH.Even.Direct.BundleEvents

/-!
# The replay of the events of a move, step by step

See Section 14. Labelled words that reproduce every ribbon of old letters of a drawing
(`ReplaysOn`) still do so after a step whose events write its new ribbons of old letters with their words and leave the
labels of its kept ribbons alone (`ReplaysOn.step`). A clearing writes its bundles and the middles of its moved chain
with the concatenated word of the cleared chain, and its new legs carry the letter of the root, which is not old
(`replaysOn_clearOpt`); a corner pass writes its two bundles with the concatenated word of the crossings of the passed
path and every renamed old ribbon of a passed leaf with the word of its original (`replaysOn_passOpt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The labelled words `L` reproduce every ribbon of old letters of the drawing `m`.** -/
def ReplaysOn (oldLetters : List ℕ) (m : Macro) (L : ℕ → LabelledWord) : Prop :=
  ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ oldLetters) → (L e).map Prod.fst = macroWord m e

/-- **A step keeps the replay** when the labels of the kept ribbons stay and every new ribbon of old letters receives
its word. -/
theorem ReplaysOn.step {oldLetters : List ℕ} {m m' : Macro} {L L' : ℕ → LabelledWord} {F : ℕ → Word → Prop}
    (h : ReplaysOn oldLetters m L) (words : WordsVia m m' F) (keep : ∀ e ∈ m.2.1.map Prod.fst, L' e = L e)
    (new : ∀ e ∈ m'.2.1.map Prod.fst, F e (macroWord m' e) → (∀ a ∈ macroWord m' e, a.1 ∈ oldLetters) →
      (L' e).map Prod.fst = macroWord m' e) :
    ReplaysOn oldLetters m' L' := by
  intro e he hold
  rcases words e he with ⟨hm,hw⟩ | hF
  · rw [keep e hm,hw]
    exact h e hm (by rw [← hw]; exact hold)
  · exact new e he hF hold

/-- **The replay of the event of a slide**: the new wire receives the labels of its source; no other label changes. -/
theorem replay_slideEvents (len : ℕ → ℕ) (y ym : ℕ) (L : ℕ → LabelledWord) (hn : (L y).length ≤ len y)
    (ne : y ≠ ym) (fresh : L ym = []) :
    replayRecord L (slideEvents len y ym) ym = L y ∧ ∀ x, x ≠ ym → replayRecord L (slideEvents len y ym) x = L x := by
  obtain ⟨w,o⟩ := replay_contEvents y (len y) [ym] L hn (by simpa using ne) (List.nodup_singleton _)
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact fresh)
  exact ⟨w ym List.mem_cons_self,fun x hx => o x (by simpa using hx)⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The replay of a clearing** (Section 14): its bundles and the middles of its moved chain receive the
concatenated word of the cleared chain; its new legs read the word of the root, which is not old. -/
theorem replaysOn_clearOpt (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (inRoot : root ∈ m.2.1.map Prod.fst)
    (rootOut : root ∉ (linkLegs root links).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (rootWord : ∃ a ∈ macroWord m root, a.1 ∉ T.oldLetters)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (fresh : ∀ w ∈ B :: (chainMiddles ts ++ [B']), L w = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ ∀ w ∈ B :: (chainMiddles ts ++ [B']), tmp j ≠ w) :
    ReplaysOn T.oldLetters (T.clearOpt m s root links ts B B' e₀)
      (replayRecord L (if links = [] then [] else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B')) ∧
    ∀ x, x ∉ B :: (chainMiddles ts ++ [B']) → (∀ j, x ≠ tmp j) →
      replayRecord L (if links = [] then [] else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B') x = L x := by
  obtain ⟨-,words⟩ := T.clearOpt_words m h s root links ts B B' e₀ inRoot rootOut inCross BNew B'New BB' tsFresh ndts
  by_cases hl : links = []
  · have e₁ : T.clearOpt m s root links ts B B' e₀ = m := by unfold clearOpt; simp [hl]
    have e₂ : (if links = [] then ([] : List WiringEvent) else
        clearEvents (fun e => (macroWord m e).length) tmp links ts B B') = [] := by simp [hl]
    rw [e₁,e₂]
    exact ⟨rep,fun _ _ _ => rfl⟩
  have e₂ : (if links = [] then ([] : List WiringEvent) else
      clearEvents (fun e => (macroWord m e).length) tmp links ts B B') =
      clearEvents (fun e => (macroWord m e).length) tmp links ts B B' := by simp [hl]
  rw [e₂]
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
  obtain ⟨wW,off⟩ := replay_clearEvents (fun e => (macroWord m e).length) tmp (macroWord m) inj links ts B B' L
    (fun p hp => ⟨rep p.1 (inCross p.1 (List.mem_map_of_mem hp)) (oldCross p.1 (List.mem_map_of_mem hp)),rfl⟩)
    freshT fresh nd
    (fun j => ⟨(tmpOut j).2,fun p hp e => (tmpOut j).1 (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp))⟩)
    (fun w hw p hp e => outsFresh w hw (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)))
  refine ⟨rep.step words (fun e he => off e (fun h' => outsFresh e h' he) (fun j h' => (tmpOut j).1 (h' ▸ he)))
    (fun e _ hF hold => ?_),off⟩
  rcases hF with ⟨-,hB,hw⟩ | ⟨-,-,hw⟩
  · rw [hw]
    refine wW e ?_
    rcases hB with rfl | rfl | hmid
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmid)
  · exfalso
    obtain ⟨a,ha,hna⟩ := rootWord
    rw [hw] at hold
    exact hna (hold a ha)

/-- **The replay of a corner pass** (Section 14): its two bundles receive the concatenated word of the crossings
of the passed path, every renamed old ribbon of a passed leaf the word of its original; its new leg reads the word of
the corner leg, which is not old. -/
theorem replaysOn_passOpt (m : Macro) (h : NamesOK m) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (nd : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (inI : ∀ e ∈ h₀ :: pathInternal fs, e ∈ m.2.1.map Prod.fst)
    (inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) (inℓ : ℓ ∈ m.2.1.map Prod.fst)
    (ℓWord : ∃ a ∈ macroWord m ℓ, a.1 ∉ T.oldLetters)
    (oldOld : ∀ e ∈ fs.flatMap leafOld, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, L (σ e) = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e) :
    ReplaysOn T.oldLetters (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀)
      (replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B')) ∧
    ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
      replayRecord L (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B') x = L x := by
  obtain ⟨-,words⟩ := T.passOpt_words m h s σ fs ℓ a b h₀ g B B' e₀ freshNew nd inI inOld inℓ
  by_cases hf : fs = []
  · have e₁ : T.passOpt m s σ fs ℓ a b h₀ g B B' e₀ = m := by unfold passOpt; simp [hf]
    have e₂ : (if fs = [] then ([] : List WiringEvent) else
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B') = [] := by simp [hf]
    rw [e₁,e₂]
    exact ⟨rep,fun _ _ _ _ _ => rfl⟩
  have e₂ : (if fs = [] then ([] : List WiringEvent) else
      passEvents (fun e => (macroWord m e).length) tmp σ fs B B') =
      passEvents (fun e => (macroWord m e).length) tmp σ fs B B' := by simp [hf]
  rw [e₂]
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
  obtain ⟨wB,wB',wσ,off⟩ := replay_passEvents (fun e => (macroWord m e).length) tmp σ (macroWord m) inj fs B B' L
    (fun e he => ⟨rep e (inOld e he) (oldOld e he),rfl⟩) freshT freshB freshB' freshσ BB' ndσ
    (fun j => ⟨(tmpOut j).2.1,(tmpOut j).2.2.1,fun e he => ⟨ne (inOld e he) (tmpOut j).1,(tmpOut j).2.2.2 e he⟩⟩)
    (fun e he => ⟨ne (inOld e he) BFresh,ne (inOld e he) B'Fresh,Bσ e he,B'σ e he,
      fun e' he' => ne (inOld e' he') (σFresh e he)⟩)
  have notσ : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (fs.flatMap leafOld).map σ := fun e he h' => by
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp h'
    exact σFresh e' he' he
  refine ⟨rep.step words (fun e he => off e (ne he BFresh).symm (ne he B'Fresh).symm (notσ e he)
    (fun j h' => (tmpOut j).1 (h' ▸ he))) (fun e _ hF hold => ?_),off⟩
  rcases hF with ⟨e',he',rfl,hw⟩ | ⟨-,hw⟩ | ⟨hB,hw⟩
  · rw [hw]; exact wσ e' he'
  · exfalso
    obtain ⟨a,ha,hna⟩ := ℓWord
    rw [hw] at hold
    exact hna (hold a ha)
  · rw [hw]
    rcases hB with rfl | rfl
    · exact wB
    · exact wB'

end ReplayTable

end SymPlGH.Record.Direct
