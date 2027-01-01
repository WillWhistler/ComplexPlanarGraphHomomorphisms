module

public import SymPlGH.Even.Direct.StemBundlePlanar
public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.StepReplay

/-!
# The bundling of a chain of strips on the record

Theorem 14.10 and Lemma 14.23. The bundling of a chain of strips into
one strip between two grouping junctions (`bundleChainStep`) adds the two junctions to the non-physical nodes, both on
the concatenated word of the crossings of the chain (`nonPhys_bundleChainStep`, `oldSteps_bundleChainStep`); its new
ribbons are the two bundles, with that word (`bundleChainStep_words`). Its events are those of a clearing with no
moved chain (`clearEvents` with `ts = []`: the bundled wire on the crossings and its continuation onto the second
bundle), whose replay keeps labelled words reproducing the ribbons of old letters (`replaysOn_bundleChainStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The bundling adds its two grouping junctions to the non-physical nodes.** -/
theorem nonPhys_bundleChainStep (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) :
    T.nonPhys (T.bundleChainStep m s root links B B' e₀).2.2 = T.nonPhys m.2.2 ++ bundleJunctions m links B B' e₀ := by
  unfold bundleChainStep
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (T.physNode_linkNodes _ _ _)]
  rw [show (m.withCross (chainCross links)).2.2 = m.2.2 from rfl]
  rw [T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _), T.nonPhys_cons_phys _ _ (T.physNode_strip _ _ _ _ _),
    T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _), T.nonPhys_nil]
  rfl

/-- The word program after the bundling: the concatenated word of the crossings appended. -/
theorem bundleChainStep_prog (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) :
    (T.bundleChainStep m s root links B B' e₀).1 = m.1 ++ crossNodes m.address m.1.length (chainCross links) := rfl

/-- **The junctions of a bundling read the concatenated word of the crossings of the chain.** -/
theorem addsOldJunctions_bundleChainStep (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (s : Bool) (root : ℕ)
    (links : List StripLink) (B B' e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.bundleChainStep m s root links B B' e₀) := by
  refine AddsOldJunctions.of_eq T _ (T.nonPhys_bundleChainStep m s root links B B' e₀) fun v hv => ?_
  have prog : (T.bundleChainStep m s root links B B' e₀).1 = (m.withCross (chainCross links)).1 := rfl
  have junc : v.1 = .inr (junctionRecipe e₀ (m.crossAt (chainCross links))) := by
    simp only [bundleJunctions, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  refine ⟨_, junc, ?_, ?_⟩
  · rw [prog]; exact m.crossAt_lt _
  · rw [prog, word_crossAt_pos m h pos]
    exact crossWord_old T.oldLetters (macroWord m) _ oldCross

/-- **The bundling of a chain carrying old words** writes junctions on old words and the concatenated word of its
crossings. -/
theorem oldSteps_bundleChainStep (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (h : NamesOK m)
    (pos : 0 < m.1.length) (s : Bool) (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (T.bundleChainStep m s root links B B' e₀) := by
  have hle : ws.length ≤ m.1.length := by
    obtain ⟨more, hm⟩ := pre
    rw [hm, List.length_append]; omega
  refine ⟨T.addsOldJunctions_bundleChainStep m h pos s root links B B' e₀ oldCross,
    crossNodes m.address m.1.length (chainCross links), T.bundleChainStep_prog m s root links B B' e₀,
    fun n hn => ?_⟩
  exact crossNodes_letters ws T.LetterOK m.address (chainCross links)
    (fun e he => T.refLetters_of_old pre (oldCross e he)) m.1.length hle n hn

/-- **The words after a bundling** (Theorem 14.10 and Lemma 14.23): the two bundles carry the
concatenated word of the crossings of
the chain; every other ribbon is a ribbon before the step with its word. -/
theorem bundleChainStep_words (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (B B' e₀ : ℕ) (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B') :
    NamesOK (T.bundleChainStep m s root links B B' e₀) ∧
    WordsVia m (T.bundleChainStep m s root links B B' e₀)
      (fun e w => (e = B ∨ e = B') ∧ w = crossWord (macroWord m) (chainCross links)) := by
  unfold bundleChainStep
  set ξ := chainCross links with hξ
  set mw := m.withCross ξ with hmw
  have hw : NamesOK mw := h.extendWords _
  have wordW : ∀ e ∈ m.2.1.map Prod.fst, macroWord mw e = macroWord m e := fun e he =>
    macroWord_extendWords' m h _ e he
  set I := (linkLegs root links).tail.dropLast with hI
  set f₁ : List (ℕ × ℕ) := [(B,m.crossAt ξ),(B',m.crossAt ξ)] with hf₁
  have nd₁ : (f₁.map Prod.fst).Nodup := by simp [hf₁, BB']
  have hf₁' : ∀ x ∈ f₁.map Prod.fst, x ∈ mw.2.1.map Prod.fst → x ∈ I := by
    intro x hx hm
    simp only [hf₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd hm BNew
    · exact absurd hm B'New
  have addr₁ : ∀ p ∈ f₁, p.2 < mw.1.length := by
    intro p hp
    simp only [hf₁, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact Macro.crossAt_lt m ξ
  refine ⟨hw.replaceRegion _ _ _ f₁ nd₁ hf₁' addr₁, fun e he => ?_⟩
  rcases (wordsVia_replaceRegion mw _ _ I f₁ nd₁ hf₁') e he with ⟨hm, hwd⟩ | ⟨a, ha, hwd⟩
  · exact Or.inl ⟨hm, by rw [hwd, wordW e hm]⟩
  · simp only [hf₁, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨Or.inl rfl, by rw [hwd]; exact word_crossAt' m h ξ inCross⟩
    · exact Or.inr ⟨Or.inr rfl, by rw [hwd]; exact word_crossAt' m h ξ inCross⟩

/-- The events of a bundling: the bundled wire `B` on the crossings of the chain and its continuation onto `B'`. -/
theorem bundleEvents_mid : chainMiddles ([] : List (ℕ × ℕ × ℕ)) = [] := rfl

set_option maxHeartbeats 800000 in
/-- **The replay of a bundling** (Section 14): its two bundles receive the concatenated word of the crossings of
the chain; no other ribbon but the auxiliary ones changes. -/
theorem replaysOn_bundleChainStep (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (B B' e₀ : ℕ) (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B') :
    ReplaysOn T.oldLetters (T.bundleChainStep m s root links B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links [] B B')) ∧
    ∀ x, x ≠ B → x ≠ B' → (∀ j, x ≠ tmp j) →
      replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links [] B B') x = L x := by
  obtain ⟨-, words⟩ := T.bundleChainStep_words m h s root links B B' e₀ inCross BNew B'New BB'
  have outs : ∀ w, w ∈ B :: (chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [B']) ↔ w = B ∨ w = B' := by
    intro w; simp [bundleEvents_mid]
  have nd : (B :: (chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [B'])).Nodup := by simp [bundleEvents_mid, BB']
  have fresh : ∀ w ∈ B :: (chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [B']), L w = [] := by
    intro w hw
    rcases (outs w).mp hw with rfl | rfl
    · exact freshB
    · exact freshB'
  have outsNew : ∀ w ∈ B :: (chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [B']), w ∉ m.2.1.map Prod.fst := by
    intro w hw
    rcases (outs w).mp hw with rfl | rfl
    · exact BNew
    · exact B'New
  obtain ⟨wW, off⟩ := replay_clearEvents (fun e => (macroWord m e).length) tmp (macroWord m) inj links [] B B' L
    (fun p hp => ⟨rep p.1 (inCross p.1 (List.mem_map_of_mem hp)) (oldCross p.1 (List.mem_map_of_mem hp)), rfl⟩)
    freshT fresh nd
    (fun j => ⟨fun w hw e => by
        rcases (outs w).mp hw with rfl | rfl
        · exact (tmpOut j).2.1 e
        · exact (tmpOut j).2.2 e,
      fun p hp e => (tmpOut j).1 (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp))⟩)
    (fun w hw p hp e => outsNew w hw (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)))
  refine ⟨rep.step words (fun e he => off e (fun h' => outsNew e h' he) (fun j h' => (tmpOut j).1 (h' ▸ he)))
    (fun e _ hF _ => ?_), fun x hB hB' hj => off x (fun h' => ?_) hj⟩
  · rw [hF.2]
    exact wW e ((outs e).mpr hF.1)
  · rcases (outs x).mp h' with h'' | h''
    · exact hB h''
    · exact hB' h''

end ReplayTable

end SymPlGH.Record.Direct
