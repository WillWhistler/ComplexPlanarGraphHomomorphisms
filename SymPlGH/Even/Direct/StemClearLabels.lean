module

public import SymPlGH.Even.Direct.ClearStepLabels

/-!
# The labels through the clearing of a stem

Lemmas 14.7, 14.8 and 14.23. The clearing of a stem
(`ReplayTable.clearStep`) with its events (`clearEvents`) keeps the labels (`ReplayTable.clearStep_labels`): it is one
step in region form (`ReplayTable.clearStep_regionStep`), the new region joins what the old one joined
(`ReplayTable.clearStep_joins`), the labelled old letters come from the drawing with their labels
(`ReplayTable.clearStep_origins`), the new nodes start no strand at an old letter (`ReplayTable.clearStep_starts`), and
the strips keep equal replays (`ReplayTable.clearStep_strips`). The labelled words that the events write are those of
`replay_clearEvents_labels`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The clearing of a stem keeps the labels** (Section 14): the items of a writer step, from the
hypotheses of the clearing, the replays of the crossings along their words and nothing on the new ribbons. -/
theorem clearStep_labels (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed)
    (ne : links ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord st.1 o = [(T.L.strand s,false)])
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord st.1 l.1)) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ st.1.ribbonNames ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ ts.map (·.2.1) ++ chainMiddles ts)
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
    (lens : ∀ p ∈ chainCross links,
      (replayRecord (startsLabelled st.strands) st.wiring p.1).length = (macroWord st.1 p.1).length)
    (freshT : ∀ j, replayRecord (startsLabelled st.strands) st.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled st.strands) st.wiring B = [])
    (freshO : ∀ w ∈ chainMiddles ts ++ [B'], replayRecord (startsLabelled st.strands) st.wiring w = []) :
    RegionStep st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀) ∧
    LocalJoins T listOne tsrc st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links)))
      (T.stemClearFresh st.1 s root links ts B B' e₀) ∧
    OriginsInDrawing T st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') ∧
    NewNodeStarts T listOne tsrc st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) ∧
    (StripLabels T st → StripLabels T (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))) := by
  have h := T.clearStep_regionStep st s root links ts B B' e₀ tmp X wf ne hn nd cw wOthers BNew B'New BB' empty
    helen mates tsne tsOut tsFresh ndts inj tmpNew tmpNe rec
  set st' := st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
    (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B') with hst'
  have midNew : ∀ x ∈ chainMiddles ts, x ∉ st.1.ribbonNames := fun x hx =>
    (tsFresh x (List.mem_append_right _ hx)).1
  have newLegs : ∀ x ∈ ts.map (·.2.1), x ∉ st.1.ribbonNames := fun x hx =>
    (tsFresh x (List.mem_append_left _ hx)).1
  obtain ⟨kept, -⟩ := T.clearStep_bundleWords h nd BNew B'New midNew
  have crossIn : ∀ p ∈ chainCross links, p.1 ∈ st.1.ribbonNames := fun p hp => by
    simp only [chainCross, List.mem_map] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact (kept _ (link_outer_inner cw hl).1).1
  -- the names
  have ndm : (chainMiddles ts).Nodup := (List.nodup_append.mp ndts).2.1
  have BO : B ∉ chainMiddles ts ++ [B'] := fun hB => by
    rcases List.mem_append.mp hB with hB | hB
    · exact (tsFresh B (List.mem_append_right _ hB)).2.1 rfl
    · exact BB' (List.mem_singleton.mp hB)
  have ndO : (chainMiddles ts ++ [B']).Nodup := List.nodup_append.mpr ⟨ndm, List.nodup_singleton _,
    fun a ha b hb e => by
      rw [List.mem_singleton.mp hb] at e
      exact (tsFresh a (List.mem_append_right _ ha)).2.2 e⟩
  have tmpO : ∀ j, ∀ w ∈ chainMiddles ts ++ [B'], tmp j ≠ w := fun j w hw hj => by
    rcases List.mem_append.mp hw with hw | hw
    · exact (tmpNe j).2.2 (List.mem_append_right _ (hj ▸ hw))
    · exact (tmpNe j).2.1 (hj.trans (List.mem_singleton.mp hw))
  -- the labelled words the events write
  obtain ⟨rep, -⟩ := replay_clearEvents_labels (fun e => (macroWord st.1 e).length) tmp inj links ts B B'
    (replayRecord (startsLabelled st.strands) st.wiring) lens freshT freshB freshO ndO BO
    (fun j => ⟨(tmpNe j).1, fun p hp hj => tmpNew j (hj ▸ crossIn p hp), tmpO j⟩)
    (fun p hp hB => BNew (hB ▸ crossIn p hp))
  -- the auxiliary ribbons are no ribbons of the new drawing
  have tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames := fun j hin => by
    rcases h.names_sub hin with h₁ | h₁
    · exact tmpNew j h₁
    · rw [T.stemClearFresh_names] at h₁
      rcases List.mem_cons.mp h₁ with h₁ | h₁
      · exact (tmpNe j).1 h₁
      · rcases List.mem_cons.mp h₁ with h₁ | h₁
        · exact (tmpNe j).2.1 h₁
        · exact (tmpNe j).2.2 h₁
  have outsNodup := clearEvents_outNames_nodup (fun e => (macroWord st.1 e).length) tmp links ts B B' inj
    (fun j => ⟨(tmpNe j).1, fun hj => tmpO j _ hj rfl⟩) (List.nodup_cons.mpr ⟨BO, ndO⟩)
  exact ⟨h, T.clearStep_joins listOne tsrc h nd cw BNew B'New midNew tsne tsOut tmpOut outsNodup,
    T.clearStep_origins h nd cw BNew B'New midNew newLegs lens rep,
    T.clearStep_starts listOne tsrc h ne nd cw BNew B'New midNew newLegs,
    T.clearStep_strips h tsne tsOut rep⟩

end ReplayTable

end SymPlGH.Record.Direct
