module

public import SymPlGH.Even.Direct.WordsVia

/-!
# The wires of a clearing

See Section 14. The bundle, the middles and the output of the moved chain of a
clearing carry the concatenated word of the cleared chain (`clearOpt_wires`), for the clearing step along any chain
(`clearStep_wires`) and for the plane clearing along `revChain`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The `Y` ribbons of a chain of strips are ports of its nodes. -/
theorem chainYs_mem_portList (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ y ∈ chainYs links,
    y ∈ portList (linkNodes label prev links)
  | _, [], y, hy => by simp [chainYs] at hy
  | prev, (y₁,y₂,next,fr) :: rest, y, hy => by
      simp only [chainYs,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy
      rw [linkNodes,portList_cons]
      rcases hy with (rfl | rfl) | hy
      · refine List.mem_append_left _ ?_
        split_ifs <;> simp [stripNode]
      · refine List.mem_append_left _ ?_
        split_ifs <;> simp [stripNode]
      · exact List.mem_append_right _ (chainYs_mem_portList label next rest y hy)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The wires of a clearing step carry the concatenated word of the cleared chain. -/
theorem clearStep_wires (m : Macro) (h : NamesOK m) (s : Bool) (root : ℕ) (links : List StripLink)
    (_ne : links ≠ []) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (rootIn : root ∈ m.2.1.map Prod.fst)
    (crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    ∀ y ∈ B :: ts.map (·.2.2), macroWord (T.clearStep m s root links ts B B' e₀) y =
      crossWord (macroWord m) (chainCross links) := by
  set m' := T.bundleChainStep m s root links B B' e₀ with hm'
  have nd : ((moveStripFresh m' root B ts).map Prod.fst).Nodup := by rw [moveStripFresh_names]; exact ndts
  have freshNd : ([(B,m.crossAt (chainCross links)),(B',m.crossAt (chainCross links))].map Prod.fst).Nodup := by
    simp [BB']
  have wB : ∀ y ∈ [B,B'], macroWord m' y = crossWord (macroWord m) (chainCross links) := by
    intro y hy
    rw [hm',bundleChainStep,macroWord_replaceRegion_fresh _ _ _ _ _ freshNd y (m.crossAt (chainCross links))
      (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; rcases hy with rfl | rfl <;> simp)
      (fun h => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl
        · exact absurd h BNew
        · exact absurd h B'New)]
    exact word_crossAt' m h _ crossIn
  have keepB : ∀ y ∈ [B,B'], macroWord (m'.replaceRegion
      [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) (linkEnd root links)]
      (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root]
      (moveStripFresh m' root B ts)) y = macroWord m' y := by
    intro y hy
    refine macroWord_replaceRegion _ _ _ _ _ y ?_ ?_
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      rintro rfl
      rcases hy with rfl | rfl
      · exact BNew rootIn
      · exact B'New rootIn
    · rw [moveStripFresh_names]
      intro h
      have := tsFresh y h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact this.2.1 rfl
      · exact this.2.2 rfl
  intro y hy
  show macroWord (m'.replaceRegion _ _ [root] (moveStripFresh m' root B ts)) y = _
  rw [List.mem_cons,← chainMiddles_last' ts B tsne,List.mem_append,tsOut,List.mem_singleton] at hy
  rcases hy with rfl | hy | rfl
  · rw [keepB y (by simp)]; exact wB y (by simp)
  · have yNew : y ∉ m'.2.1.map Prod.fst := by
      intro h
      have tf := tsFresh y (List.mem_append_right _ hy)
      rcases Macro.names_replaceRegion_sub _ _ _ _ _ _ h with h | h
      · exact tf.1 h
      · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h
        · exact tf.2.1 h
        · exact tf.2.2 h
    rw [macroWord_moveStripFresh m' _ _ [root] root B ts nd y _ (by
      simp only [moveStripFresh,List.mem_append,List.mem_map]; right; exact ⟨y,hy,rfl⟩) yNew]
    exact wB B (by simp)
  · rw [keepB y (by simp)]; exact wB y (by simp)


/-- **The wires of a clearing carry the concatenated word** (Section 14): the bundle `B`, the middles of the
chain and its output `B'` all read the word of the cleared chain. -/
theorem clearOpt_wires (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (links : List StripLink)
    (ne : links ≠ []) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (rootIn : root ∈ m.2.1.map Prod.fst)
    (crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) :
    ∀ y ∈ B :: ts.map (·.2.2), macroWord (T.clearOpt m s root links ts B B' e₀) y =
      crossWord (macroWord m) (chainCross links) := by
  intro y hy
  have hc : T.clearOpt m s root links ts B B' e₀ = T.permCopy (T.clearStep (T.permCopy m (root :: ts.map (·.1))
      (root :: (ts.map (·.1)).reverse)) s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1)) := by
    simp only [clearOpt,ne,↓reduceIte]
  rw [hc, T.permCopy_word]
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have names₁ : m₁.2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have word₁ : macroWord m₁ = macroWord m := funext (T.permCopy_word m _ _)
  have h₁ : NamesOK m₁ := (NamesOK.of_wellFormed wf).replaceRegion _ _ [] [] List.nodup_nil
    (fun _ h' => absurd h' List.not_mem_nil) (fun _ h' => absurd h' List.not_mem_nil)
  have outs := revChain_out ts
  have rne : revChain ts ≠ [] := fun h' => tsne (by
    have := congrArg List.length (revChain_fst ts); rw [h'] at this; simpa using this.symm)
  have r := T.clearStep_wires m₁ h₁ s root links ne (revChain ts) B B' e₀ rne
    (by rw [chainOut_of_outs B _ _ outs]; exact tsOut) (by rw [names₁]; exact BNew) (by rw [names₁]; exact B'New) BB'
    (by rw [names₁]; exact rootIn) (by rw [names₁]; exact crossIn)
    (fun x hx => by
      rw [names₁]; rw [revChain_new, chainMiddles_of_outs _ _ outs] at hx
      refine tsFresh x ?_
      rcases List.mem_append.mp hx with h' | h'
      · exact List.mem_append_left _ (List.mem_reverse.mp h')
      · exact List.mem_append_right _ h')
    (by rw [revChain_new, chainMiddles_of_outs _ _ outs]
        exact ((List.reverse_perm _).append_right _).nodup_iff.mpr ndts) y (by rw [outs]; exact hy)
  rw [r, word₁]

end ReplayTable

end SymPlGH.Record.Direct
