module

public import SymPlGH.Even.Direct.BundleStrands
public import SymPlGH.Even.Direct.OppositePass

/-!
# The corner pass as a step in region form

Lemmas 14.8, 14.9, 14.23 and 14.34. The corner pass
(`ReplayTable.passStep`) appends the concatenated word of the crossings of the passed path and replaces the corner and
the leaves of the path by the bundling junction, the strip of the bundled wire, the unbundling junction, the renamed
leaves on the shifted path and the corner after them. Its events (`passEvents`) write the bundled wire `B` from the
crossings, continue it onto `B'`, and continue every old ribbon of a passed leaf onto its renamed copy.

* The events write distinct ribbons, so every letter once (`passEvents_outNames_nodup`).
* The pass is a step in region form (`ReplayTable.passStep_regionStep`): the region is the corner and the leaves, its
  internal ribbons the host ribbon after the corner and the internal ribbons of the path; every port of the region off
  them is a port of the new nodes with its flag (the leg and the host ribbon of the corner, the crossings at the
  bundling junction with their flags, the last host ribbon at the new corner).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The events of a corner pass write distinct ribbons.** -/
theorem passEvents_outNames_nodup (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ)
    (inj : Function.Injective tmp) (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (ndσ : ((fs.flatMap leafOld).map σ).Nodup) (BB' : B ≠ B') (Bσ : B ∉ (fs.flatMap leafOld).map σ)
    (B'σ : B' ∉ (fs.flatMap leafOld).map σ) :
    (outNames (passEvents len tmp σ fs B B')).Nodup := by
  have oldsO : ∀ es : List ℕ, outNames (es.map fun e => (WiringEvent.continuation, [(e, 0, len e),
      (σ e, 0, len e)])) = es.map σ := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
        simp only [List.map_cons, outNames, List.flatMap_cons] at ih ⊢
        rw [ih]
        simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join]
  have bundleIn : ∀ x ∈ outNames (bundleEvents len tmp B (pathCrossings fs)), x = B ∨ ∃ j, x = tmp j :=
    fun x hx => by
      obtain ⟨ev, hev, out, hout, e⟩ := mem_outNames.mp hx
      rcases bundleEvents_outputs _ _ _ _ ev hev out hout with h | ⟨i, h⟩
      · exact Or.inl (e.symm.trans h)
      · exact Or.inr ⟨i, e.symm.trans h⟩
  unfold passEvents
  refine outNames_nodup_append (outNames_nodup_append (bundleEvents_outNames _ _ _ inj (fun j => (tmpNe j).1) _)
    (by rw [outNames_cont]; exact List.nodup_singleton _) ?_) (by rw [oldsO]; exact ndσ) ?_
  · intro x hx hx'
    rw [outNames_cont, List.mem_singleton] at hx'
    subst hx'
    rcases bundleIn _ hx with h | ⟨j, h⟩
    · exact BB' h.symm
    · exact (tmpNe j).2.1 h.symm
  · intro x hx hx'
    rw [oldsO] at hx'
    rw [outNames_append, List.mem_append, outNames_cont, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rcases bundleIn _ hx with rfl | ⟨j, rfl⟩
      · exact Bσ hx'
      · obtain ⟨e, he, hσ⟩ := List.mem_map.mp hx'
        exact (tmpNe j).2.2 e he hσ.symm
    · exact B'σ hx'

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Every port of the region of a corner pass off its internal ribbons is a port of the new nodes**, with its flag:
the leg and the host ribbon of the corner, the crossings at the bundling junction, the last host ribbon at the new
corner. -/
theorem passStep_ports (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ) (fsne : fs ≠ [])
    (path : HostPath h₀ fs b) :
    ∀ v ∈ cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T), ∀ q ∈ v.2,
      q.1 ∉ h₀ :: pathInternal fs → ∃ v' ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w, q ∈ v'.2 := by
  have nB : bundleNode e₀ w B' (pathCrossings fs) ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := by
    simp [bundlePassNodes]
  have nS : stripNode (T.strip s) ℓ B B' g ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := by
    simp [bundlePassNodes]
  have nC : cornerNode (T.L.corner s) g h₀ b ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := by
    simp [bundlePassNodes]
  have nL : ∀ f ∈ shiftPath a h₀ (fs.map (renameLeaf σ)), ∀ v ∈ FringeLeaf.nodes T f,
      v ∈ bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w := fun f hf v hv => by
    unfold bundlePassNodes
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hv⟩))
  intro v hv q hq hI
  rcases List.mem_cons.mp hv with rfl | hv
  · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, nS, by simp [stripNode]⟩
    · obtain ⟨f', hf', e⟩ := shiftPath_head h₀ a (fs.map (renameLeaf σ)) (by simpa using fsne)
      refine ⟨_, nL f' hf' (cornerNode (T.L.corner f'.shore) (linkEnd f'.leg f'.links) f'.hostIn f'.hostOut)
        (by simp [FringeLeaf.nodes]), ?_⟩
      simp [cornerNode, e]
    · exact absurd List.mem_cons_self hI
  · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp hv
    rcases T.leafNode_ports f q (List.mem_flatMap.mpr ⟨v, hvf, hq⟩) with hl | rfl | rfl | hc
    · exact absurd (List.mem_cons_of_mem _ (legs_internal fs f hf _ hl)) hI
    · exact absurd (hostIn_mem_pathInternal fs h₀ b path f hf) hI
    · rcases hostOut_mem_pathInternal fs h₀ b path f hf with h | h
      · exact absurd (List.mem_cons_of_mem _ h) hI
      · exact ⟨_, nC, by simp [cornerNode, h]⟩
    · refine ⟨_, nB, ?_⟩
      simp only [bundleNode]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(q.1, !q.2),
        List.mem_reverse.mpr (List.mem_flatMap.mpr ⟨f, hf, hc⟩), by simp⟩)

/-- **The internal ribbons of the region of a corner pass are ribbons of the drawing**: the host ribbon after the corner
and the internal ribbons of the path are ports of the region. -/
theorem passStep_internalIn (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ a h₀ : ℕ) (fs : List FringeLeaf)
    (hv : ∀ v ∈ cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T), v ∈ m.2.2) :
    ∀ x ∈ h₀ :: pathInternal fs, x ∈ m.ribbonNames := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact wf.ports _ (hv _ List.mem_cons_self) (x, false) (by simp [cornerNode])
  · obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp ((pathInternal_sublist fs).subset hx)
    obtain ⟨v, hv', hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hv v (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f, hf, hv'⟩))) q hq

/-- The old ribbons of the passed leaves are ports of their nodes. -/
theorem leafOld_port (fs : List FringeLeaf) {e : ℕ} (he : e ∈ fs.flatMap leafOld) :
    ∃ v ∈ fs.flatMap (FringeLeaf.nodes T), ∃ q ∈ v.2, q.1 = e := by
  obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨fl, hc⟩ := leafOld_crossing f e he'
  obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp (T.leafNode_crossPorts f _ hc)
  exact ⟨v, List.mem_flatMap.mpr ⟨f, hf, hv⟩, _, hq, rfl⟩

/-- **The corner pass is a step in region form** (Section 14): the corner and the leaves of the path replaced,
the internal ribbons written again at their addresses, the renamed old ribbons, the new leg and the two bundled wires
new, with the events of the pass. -/
theorem passStep_regionStep (st : MacroState) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex)
    (wf : st.1.WellFormed)
    (hn : st.1.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord st.1) f)
    (hostsOld : ∀ f ∈ fs, macroWord st.1 f.hostOut = [(T.L.host,false)])
    (wh₀ : macroWord st.1 h₀ = [(T.L.host,false)]) (wa : macroWord st.1 a = [(T.L.host,false)])
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ st.1.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)]) (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (macroWord st.1 e))
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ≠ g ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (rec : WiringWellFormed (st.wiring ++ passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')) :
    RegionStep st (st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀)
        (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B'))
      (passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B')
      (crossNodes st.1.address st.1.1.length (pathCrossings fs))
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) (h₀ :: pathInternal fs)
      (bundlePassFresh (st.1.withCross (pathCrossings fs)) σ (fs.flatMap leafOld) ℓ g B B'
        (st.1.crossAt (pathCrossings fs)) (h₀ :: pathInternal fs)) := by
  set R := cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T) with hR
  set olds := fs.flatMap leafOld with holds
  set I := h₀ :: pathInternal fs with hI
  set fr := bundlePassFresh (st.1.withCross (pathCrossings fs)) σ olds ℓ g B B' (st.1.crossAt (pathCrossings fs)) I
    with hfr
  set E := passEvents (fun e => (macroWord st.1 e).length) tmp σ fs B B' with hE
  set st' := st.afterMove (T.passStep st.1 s σ fs ℓ a b h₀ g B B' e₀) E with hst'
  obtain ⟨-, wf', -⟩ := T.passStep_spec st.1 wf s σ fs ℓ a b h₀ g B B' e₀ X hn fsne pathOld ndOld shapes hostsOld wh₀
    wa ℓOld aOld freshNew ndFresh wℓ empty helen mates
  have sub : R.Subperm st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hv : ∀ v ∈ R, v ∈ st.1.2.2 := fun v hv => sub.subset hv
  -- the names
  have names : fr.map Prod.fst = olds.map σ ++ (g :: B :: B' :: I) := bundlePassFresh_names _ _ _ _ _ _ _ _ _
  obtain ⟨ndσ, nd₂, apart⟩ := List.nodup_append.mp ndFresh
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd₂
  obtain ⟨-, ⟨BB', -⟩, -⟩ := nd₂
  have Bσ : B ∉ olds.map σ := fun h => apart _ h _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have B'σ : B' ∉ olds.map σ :=
    fun h => apart _ h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have inI : ∀ x ∈ I, x ∈ st.1.ribbonNames := T.passStep_internalIn st.1 wf s ℓ a h₀ fs hv
  have newNames : ∀ x ∈ olds.map σ ++ [g, B, B'], x ∉ st.1.ribbonNames := freshNew
  -- the events write the new names and the auxiliary ribbons
  have outsE : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 = B ∨ iv.1 = B' ∨ iv.1 ∈ olds.map σ ∨ ∃ j, iv.1 = tmp j :=
    passEvents_outputs _ _ _ _ _ _
  have offI : ∀ e ∈ I, ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ e := by
    intro e he ev hev iv hiv hiv'
    have eIn := inI e he
    rw [← hiv'] at eIn
    rcases outsE ev hev iv hiv with h | h | h | ⟨j, h⟩
    · rw [h] at eIn
      exact newNames B (by simp) eIn
    · rw [h] at eIn
      exact newNames B' (by simp) eIn
    · exact newNames _ (List.mem_append_left _ h) eIn
    · rw [h] at eIn
      exact tmpNew j eIn
  have twice := cornerPath_internal_count T (T.L.corner s) ℓ a h₀ b fs pathOld fsne ndOld ℓOld aOld
  have h : RegionStep st st' E (crossNodes st.1.address st.1.1.length (pathCrossings fs)) R
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ (st.1.crossAt (pathCrossings fs))) I fr := {
    drawing := rfl
    strands := rfl
    wiring := rfl
    record := rec
    once := writesOnce_of_outNames (passEvents_outNames_nodup _ tmp σ fs B B' inj
      (fun j => ⟨(tmpNe j).1, (tmpNe j).2.1, (tmpNe j).2.2.2⟩) ndσ BB' Bσ B'σ)
    wf := wf
    wf' := wf'
    nodes := hv
    outside := fun v hvs hvR q hq hqI =>
      eraseAll_away st.1 wf R sub q.1 (twice q.1 hqI) v (mem_eraseAll_keep _ _ hvs hvR) (List.mem_map_of_mem hq)
    outputs := fun ev hev iv hiv hin => by
      rw [names]
      rcases outsE ev hev iv hiv with h | h | h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; simp
      · exact List.mem_append_left _ h
      · exfalso
        rw [h] at hin
        rcases (mem_names_replaceRegion _ _ _ _ _ _).mp hin with ⟨h₁, -⟩ | h₁
        · exact tmpNew j h₁
        · rw [names] at h₁
          rcases List.mem_append.mp h₁ with h₁ | h₁
          · obtain ⟨e, he, hσ⟩ := List.mem_map.mp h₁
            exact (tmpNe j).2.2.2 e he hσ.symm
          · simp only [List.mem_cons] at h₁
            rcases h₁ with h₁ | h₁ | h₁ | h₁
            · exact (tmpNe j).2.2.1 h₁
            · exact (tmpNe j).1 h₁
            · exact (tmpNe j).2.1 h₁
            · exact tmpNew j (inI _ h₁)
    inputs := fun ev hev iv hiv => by
      have hiv' : iv ∈ ev.2 := WiringEvent.mem_of_mem_inputs hiv
      rcases List.mem_append.mp hev with hev | hev
      · rcases List.mem_append.mp hev with hev | hev
        · rcases bundleEvents_names _ tmp B _ ev hev iv hiv' with h | ⟨p, hp, h⟩ | ⟨j, h⟩
          · exact Or.inr (Or.inr (h ▸ newNames B (by simp)))
          · have hpo : p.1 ∈ olds := (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
            obtain ⟨v, hvR, q, hq, hqe⟩ := T.leafOld_port fs hpo
            exact Or.inr (Or.inl ⟨v, List.mem_cons_of_mem _ hvR, q, hq, hqe.trans h.symm⟩)
          · exact Or.inr (Or.inr (h ▸ tmpNew j))
        · simp only [contEvents, List.map_cons, List.map_nil, List.mem_singleton] at hev
          subst hev
          simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
          simp at hiv
          rw [hiv]
          exact Or.inr (Or.inr (newNames B (by simp)))
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
        simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
        simp at hiv
        rw [hiv]
        obtain ⟨v, hvR, q, hq, hqe⟩ := T.leafOld_port fs he
        exact Or.inr (Or.inl ⟨v, List.mem_cons_of_mem _ hvR, q, hq, hqe⟩)
    ports := T.passStep_ports s σ fs ℓ a b h₀ g B B' e₀ _ fsne pathOld
    new := fun r hr => by
      simp only [hfr, bundlePassFresh, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨e, he, rfl⟩ | (rfl | rfl | rfl) | ⟨e, he, rfl⟩
      · exact Or.inl (newNames _ (List.mem_append_left _ (List.mem_map_of_mem he)))
      · exact Or.inl (newNames g (by simp))
      · exact Or.inl (newNames B (by simp))
      · exact Or.inl (newNames B' (by simp))
      · exact Or.inr ⟨rfl, offI e he⟩ }
  exact h

end ReplayTable

end SymPlGH.Record.Direct
