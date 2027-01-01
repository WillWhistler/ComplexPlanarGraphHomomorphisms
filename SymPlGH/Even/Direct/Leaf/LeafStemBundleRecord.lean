module

public import SymPlGH.Even.Direct.Leaf.LeafStepReplay
public import SymPlGH.Even.Direct.StemBundleRecord

/-!
# The bundling of a chain of strips on the leaf-labelled record

Theorem 14.10 and Lemmas 14.23, 14.34 and 14.37. The two bundles of the bundling of a chain of
strips (`bundleChainStep`) read the
concatenated leaf-labelled word of the crossings of the chain written at their address; every other ribbon keeps its
leaf-labelled word (`leafBundleChainStep_words`). The labelled replay of its events, those of a clearing with no moved
chain, keeps labelled words reproducing the leaf-labelled ribbons of old letters (`leafReplaysOn_bundleChainStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled words after a bundling** (Theorem 14.10 and Lemmas 14.23, 14.34 and 14.37): the two bundles
carry the concatenated leaf-labelled word of the crossings of the chain; every other ribbon is a ribbon before the step
with its leaf-labelled word. -/
theorem leafBundleChainStep_words (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (B B' e₀ : ℕ) (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B') :
    NamesOK (T.bundleChainStep m s root links B B' e₀) ∧
    LeafWordsVia m (T.bundleChainStep m s root links B B' e₀)
      (fun e w => (e = B ∨ e = B') ∧ w = (chainCross links).flatMap (crossLabelled m.leafWord)) := by
  refine ⟨(T.bundleChainStep_words m h s root links B B' e₀ inCross BNew B'New BB').1, ?_⟩
  unfold bundleChainStep
  set ξ := chainCross links with hξ
  set mw := m.withCross ξ with hmw
  have wordW : ∀ e ∈ m.2.1.map Prod.fst, mw.leafWord e = m.leafWord e := fun e he =>
    Macro.leafWord_extendWords' m h _ e he
  set I := (linkLegs root links).tail.dropLast with hI
  set f₁ : List (ℕ × ℕ) := [(B,m.crossAt ξ),(B',m.crossAt ξ)] with hf₁
  have nd₁ : (f₁.map Prod.fst).Nodup := by simp [hf₁, BB']
  have hf₁' : ∀ x ∈ f₁.map Prod.fst, x ∈ mw.2.1.map Prod.fst → x ∈ I := by
    intro x hx hm
    simp only [hf₁, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd hm BNew
    · exact absurd hm B'New
  intro e he
  rcases (leafWordsVia_replaceRegion mw _ _ I f₁ nd₁ hf₁') e he with ⟨hm, hwd⟩ | ⟨a, ha, hwd⟩
  · exact Or.inl ⟨hm, by rw [hwd, wordW e hm]⟩
  · simp only [hf₁, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨Or.inl rfl, by rw [hwd]; exact Macro.leafWord_crossAt m h ξ inCross⟩
    · exact Or.inr ⟨Or.inr rfl, by rw [hwd]; exact Macro.leafWord_crossAt m h ξ inCross⟩

/-- **The leaf-labelled replay of a bundling** (Theorem 14.10 and Lemmas 14.23, 14.34 and 14.37): its two bundles
receive the concatenated leaf-labelled word of the crossings of the chain; no other ribbon but the auxiliary ones
changes. -/
theorem leafReplaysOn_bundleChainStep (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (B B' e₀ : ℕ) (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (freshT : ∀ j, L (tmp j) = []) (freshB : L B = []) (freshB' : L B' = [])
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B') :
    LeafReplaysOn T.oldLetters (T.bundleChainStep m s root links B B' e₀)
      (replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links [] B B')) ∧
    ∀ x, x ≠ B → x ≠ B' → (∀ j, x ≠ tmp j) →
      replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links [] B B') x = L x := by
  have off₀ := (T.replaysOn_bundleChainStep m h s root links B B' e₀ inCross BNew B'New BB' oldCross tmp inj L
    rep.replays_on freshT freshB freshB' tmpOut).2
  refine ⟨?_, off₀⟩
  obtain ⟨-, words⟩ := T.leafBundleChainStep_words m h s root links B B' e₀ inCross BNew B'New BB'
  -- the crossed ribbons carry old letters, so the labelled words reproduce their leaf-labelled words
  have crossL : ∀ p ∈ chainCross links, L p.1 = m.leafWord p.1 := fun p hp =>
    rep p.1 (inCross p.1 (List.mem_map_of_mem hp)) (oldCross p.1 (List.mem_map_of_mem hp))
  have outs : ∀ w, w ∈ chainMiddles ([] : List (ℕ × ℕ × ℕ)) ++ [B'] ↔ w = B' := by
    intro w; simp [bundleEvents_mid]
  obtain ⟨wW, -⟩ := replay_clearEvents_labels (fun e => (macroWord m e).length) tmp inj links [] B B' L
    (fun p hp => by rw [crossL p hp, ← Macro.map_fst_leafWord, List.length_map])
    freshT freshB (fun w hw => by rw [(outs w).mp hw]; exact freshB') (by simp [bundleEvents_mid])
    (fun hB => BB' ((outs B).mp hB))
    (fun j => ⟨(tmpOut j).2.1, fun p hp e => (tmpOut j).1 (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)),
      fun w hw => by rw [(outs w).mp hw]; exact (tmpOut j).2.2⟩)
    (fun p hp e => BNew (by rw [e]; exact inCross p.1 (List.mem_map_of_mem hp)))
  have cross : (chainCross links).flatMap (crossLabelled L) =
      (chainCross links).flatMap (crossLabelled m.leafWord) := flatMap_crossLabelled_congr crossL
  refine rep.step words (fun e he => off₀ e (fun h' => BNew (h' ▸ he)) (fun h' => B'New (h' ▸ he))
    (fun j h' => (tmpOut j).1 (h' ▸ he))) (fun e _ hF _ => ?_)
  rw [hF.2, ← cross]
  refine wW e ?_
  rcases hF.1 with h' | h'
  · rw [h']; exact List.mem_cons_self
  · rw [h']; exact List.mem_cons_of_mem _ ((outs B').mpr rfl)

end ReplayTable

end SymPlGH.Record.Direct
