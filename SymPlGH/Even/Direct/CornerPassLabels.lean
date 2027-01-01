module

public import SymPlGH.Even.Direct.PassStepStarts

/-!
# The labels through the corner pass

Lemmas 14.8, 14.9, 14.23 and 14.34. The corner pass of the
sweep (`ReplayTable.passStep`) with its events (`passEvents`) keeps the labels (`ReplayTable.passStep_labels`): it is
a step in region form (`ReplayTable.passStep_regionStep`), the new region joins what the old one joined
(`ReplayTable.passStep_joins`), the labelled old letters come from the drawing with their labels
(`ReplayTable.passStep_origins`), the node starts continue those of the state (`ReplayTable.passStep_starts`), and the
strips keep equal replays (`ReplayTable.passStep_strips`). The labelled words that the events write are those of
`replay_passEvents_labels`; the words of the renamed old ribbons and of the new leg are those of
`ReplayTable.passStep_words`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The corner pass keeps the labels** (Section 14): the items of a writer step, from the shape of the passed
path, the replays of its old ribbons along their words and nothing on the new ribbons, and the two ends of every
decoder input. -/
theorem passStep_labels (st : MacroState) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex)
    (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord st.1) f)
    (hostsOld : ∀ f ∈ fs, macroWord st.1 f.hostOut = [(T.L.host,false)])
    (hostsIn : ∀ f ∈ fs, macroWord st.1 f.hostIn = [(T.L.host,false)])
    (wh₀ : macroWord st.1 h₀ = [(T.L.host,false)]) (wa : macroWord st.1 a = [(T.L.host,false)])
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ st.1.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)]) (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (macroWord st.1 e))
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ≠ g ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (rec : WiringWellFormed (st.wiring ++ passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
    (lens : ∀ e ∈ fs.flatMap leafOld,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length)
    (freshT : ∀ j, replayRecord (startsLabelled st.strands) st.wiring (tmp j) = [])
    (freshB : replayRecord (startsLabelled st.strands) st.wiring B = [])
    (freshB' : replayRecord (startsLabelled st.strands) st.wiring B' = [])
    (freshσ : ∀ e ∈ fs.flatMap leafOld, replayRecord (startsLabelled st.strands) st.wiring (σ e) = [])
    (hlen_owners : ∀ u ∈ st.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2,
      (portPlaces st q).length = (portLabels st q).length)
    (opp : ∀ f ∈ fs, (f.input, true) ∈ st.1.2.2.flatMap Prod.snd) :
    RegionStep st (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)) ∧
    LocalJoins T listOne tsrc st (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs)))
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)) ∧
    OriginsInDrawing T st (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') ∧
    NewNodeStarts T listOne tsrc st (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')) ∧
    (StripLabels T st → StripLabels T (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))) := by
  have h := T.passStep_regionStep st s σ fs ℓ a b h₀ g B B' e₀ tmp X wf hn fsne pathOld ndOld shapes hostsOld wh₀
    wa ℓOld aOld freshNew ndFresh wℓ empty helen mates inj tmpNew tmpNe rec
  set st' := st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
    (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') with hst'
  -- the names
  obtain ⟨ndσ, nd₂, apart⟩ := List.nodup_append.mp ndFresh
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd₂
  obtain ⟨-, ⟨BB', -⟩, -⟩ := nd₂
  have Bσ : B ∉ (fs.flatMap leafOld).map σ := fun hm =>
    apart _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have B'σ : B' ∉ (fs.flatMap leafOld).map σ := fun hm =>
    apart _ hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have BNew : B ∉ st.1.ribbonNames := freshNew B (by simp)
  have B'New : B' ∉ st.1.ribbonNames := freshNew B' (by simp)
  have σNew : ∀ e ∈ fs.flatMap leafOld, σ e ∉ st.1.ribbonNames := fun e he =>
    freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ st.1.ribbonNames := fun e he =>
    (T.passStep_bundleWords h BNew B'New).1 e he |>.1
  have internalIn := T.passStep_internalIn st.1 wf s ℓ a h₀ fs h.nodes
  have ℓIn : ℓ ∈ st.1.ribbonNames := wf.ports _ (h.nodes _ List.mem_cons_self) (ℓ, false) (by simp [cornerNode])
  obtain ⟨-, σw, gw, -⟩ := T.passStep_words st.1 wf s σ fs ℓ a b h₀ g B B' e₀ ndFresh freshNew internalIn ℓIn oldsIn
  -- the labelled words the events write
  obtain ⟨repB, repB', repσ, -⟩ := replay_passEvents_labels (fun e => (macroWord st.1 e).length) tmp σ inj fs B B'
    (replayRecord (startsLabelled st.strands) st.wiring) lens freshT freshB freshB' freshσ BB' ndσ
    (fun j => ⟨(tmpNe j).1, (tmpNe j).2.1, fun e he =>
      ⟨fun hj => tmpNew j (hj ▸ oldsIn e he), (tmpNe j).2.2.2 e he⟩⟩)
    (fun e he => ⟨fun hB => BNew (hB ▸ oldsIn e he), fun hB => B'New (hB ▸ oldsIn e he),
      fun hB => Bσ (hB ▸ List.mem_map_of_mem he), fun hB => B'σ (hB ▸ List.mem_map_of_mem he),
      fun e' he' hσ => σNew e he (hσ ▸ oldsIn e' he')⟩)
  have rep' : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (replayRecord (startsLabelled st.strands) st.wiring)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B') y := fun y => by
    rw [h.strands, h.wiring, replayRecord_append]
  -- the auxiliary ribbons are no ribbons of the new drawing
  have tmpOut : ∀ j, tmp j ∉ st'.1.ribbonNames := fun j hin => by
    rcases (mem_names_replaceRegion _ _ _ _ _ _).mp hin with ⟨h₁, -⟩ | h₁
    · exact tmpNew j h₁
    · rw [bundlePassFresh_names] at h₁
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · obtain ⟨e, he, hσ⟩ := List.mem_map.mp h₁
        exact (tmpNe j).2.2.2 e he hσ.symm
      · simp only [List.mem_cons] at h₁
        rcases h₁ with h₁ | h₁ | h₁ | h₁
        · exact (tmpNe j).2.2.1 h₁
        · exact (tmpNe j).1 h₁
        · exact (tmpNe j).2.1 h₁
        · exact tmpNew j (internalIn _ (List.mem_cons.mpr h₁))
  have outsNodup := passEvents_outNames_nodup (fun e => (macroWord st.1 e).length) tmp σ fs B B' inj
    (fun j => ⟨(tmpNe j).1, (tmpNe j).2.1, (tmpNe j).2.2.2⟩) ndσ BB' Bσ B'σ
  -- the legs of the passed leaves
  have legWords : ∀ f ∈ fs, ∀ e ∈ linkLegs f.leg f.links, macroWord st.1 e = [(T.L.strand f.shore,false)] :=
    fun f hf => (shapes f hf).chain.1
  have legNe : ∀ f ∈ fs, f.leg ≠ f.input := fun f hf hfe => by
    have nd := (List.nodup_flatMap.mp (List.nodup_cons.mp ndOld).2).1 f hf
    simp only [leafRibbons, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd
    exact nd.2.1.1 ((congrArg (· ∈ linkLegs f.leg f.links) hfe).mp (head_mem_linkLegs _ _))
  exact ⟨h, T.passStep_joins listOne tsrc h BNew B'New σw tmpOut outsNodup,
    T.passStep_origins h BNew B'New σw gw wℓ lens repB repB' repσ,
    T.passStep_starts listOne tsrc h fsne pathOld BNew B'New σNew ndσ σw (fun e he => by rw [rep', repσ e he])
      gw wℓ wa wh₀ (fun f hf => ⟨hostsIn f hf, hostsOld f hf⟩) legWords legNe hlen_owners lens opp,
    T.passStep_strips h repB repB' repσ⟩

end ReplayTable

end SymPlGH.Record.Direct
