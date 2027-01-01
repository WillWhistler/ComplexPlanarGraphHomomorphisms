module

public import SymPlGH.Even.Direct.FaceDeleteLabels
public import SymPlGH.Even.Direct.CloseCarries
public import SymPlGH.Even.Direct.Leaf.LeafPetalDelete
public import SymPlGH.Even.Direct.Leaf.LeafDigonClose

/-!
# The labels through the deletions of a corner on its own host ribbon

Lemmas 14.9, 14.11 and 14.23. A corner that reads its own host
ribbon is deleted with its COPY leg (`ReplayTable.deleteLoop`), or with its COPY node of one leg
(`ReplayTable.deleteLoneCorner`). Each deletion is a step in region form without events whose new region holds no old
letter: the COPY node on the other legs reads strand letters, and the lone corner leaves no node. So each carries the
labels and the owner labels and keeps the replay facts (`ReplayTable.deleteLoop_carriesOwners`,
`ReplayTable.deleteLoneCorner_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The deletion of a corner that reads its own host ribbon keeps the labels** (Section 14): a step in region
form without events, its new COPY node reading the strand letters of the other legs, which is no strip. -/
theorem deleteLoop_labels (st : MacroState) (s : Bool) (ℓA h : ℕ) (ox : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (sub : [copyNode T.L (ℓA :: ox), cornerNode (T.L.corner s) ℓA h h].Subperm st.1.2.2) (nd : ℓA ≠ h)
    (away : ∀ o ∈ ox, o ≠ ℓA ∧ o ≠ h) (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)]) :
    RegionStep st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) [] []
        [copyNode T.L (ℓA :: ox), cornerNode (T.L.corner s) ℓA h h] [copyNode T.L ox] [ℓA,h] [] ∧
      LocalJoins T listOne tsrc st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) []
        [copyNode T.L (ℓA :: ox), cornerNode (T.L.corner s) ℓA h h] [copyNode T.L ox] [] ∧
      OriginsInDrawing T st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) [] ∧
      NewNodeStarts T listOne tsrc st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) ∧
      (StripLabels T st → StripLabels T (st.afterMove (T.deleteLoop st.1 s ℓA h ox) [])) := by
  set R := [copyNode T.L (ℓA :: ox), cornerNode (T.L.corner s) ℓA h h] with hR
  have ndAll : [ℓA,h].Nodup := by simp [nd]
  have away' : ∀ o ∈ ox, o ∉ [ℓA,h] := fun o ho hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · exact (away o ho).1 hm
    · exact (away o ho).2 hm
  have cnt0 : ∀ x ∈ [ℓA,h], ox.count x = 0 := fun x hx => List.count_eq_zero_of_not_mem fun hm => away' x hm hx
  have portsR : (portList R).Perm ([ℓA,h] ++ ([ℓA,h] ++ ox)) := by
    rw [List.perm_iff_count]; intro x
    have c0 := cnt0
    simp only [hR, portList, List.flatMap_cons, List.flatMap_nil, ports_copyNode, cornerNode, List.map_cons,
      List.map_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil]
    omega
  have twice : ∀ x ∈ [ℓA,h], (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x, List.count_append, List.count_append, List.count_eq_one_of_mem ndAll hx,
      cnt0 x hx]
  have wf' := st.1.wellFormed_replaceRegion_ports wf R [copyNode T.L ox] [ℓA,h] [] sub ox
    portsR (by simp [portList, ports_copyNode]) ndAll List.nodup_nil (fun x hx hm => away' x hm hx) (by simp)
    (by simp) (by simp) (by simp [copyNode])
  have h' : RegionStep st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) [] [] R [copyNode T.L ox] [ℓA,h] [] :=
    regionStep_noEvents (by rw [Macro.extendWords_nil]; rfl) rec wf wf' (fun v hv => sub.subset hv)
      (fun v hvs hvR q hq hqI => eraseAll_away st.1 wf _ sub q.1 (twice q.1 hqI) v (mem_eraseAll_keep _ _ hvs hvR)
        (List.mem_map_of_mem hq))
      (fun v hv q hq hqI => by
        simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd List.mem_cons_self hqI
          · exact ⟨_, List.mem_cons_self, List.mem_map_of_mem hx⟩
        · exfalso
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at hqI)
      (fun _ h => absurd h List.not_mem_nil)
  -- the other legs keep their strand words
  have keep : ∀ o ∈ ox, macroWord (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []).1 o = macroWord st.1 o :=
    fun o ho => macroWord_replaceRegion st.1 _ _ _ [] o (away' o ho) (by simp)
  have portsNoOld : ∀ v ∈ [copyNode T.L ox], ∀ q ∈ v.2,
      ∀ a ∈ macroWord (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []).1 q.1, a.1 ∉ T.oldLetters := by
    intro v hv q hq a ha
    rw [List.mem_singleton] at hv
    subst hv
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    rw [show ((o, false) : ℕ × Bool).1 = o from rfl, keep o ho, wox o ho, List.mem_singleton] at ha
    rw [ha]
    exact T.strand_not_old s
  -- the COPY node is no strip
  have strips : StripLabels T st → StripLabels T (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) :=
    fun hs => h'.stripLabels hs fun v hv _ _ _ _ _ _ hst => by
      rw [List.mem_singleton] at hv
      subst hv
      exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
        rfl) _ _ _ _ _)
  obtain ⟨j, o, n⟩ := h'.no_old T listOne tsrc portsNoOld (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h', j, o, n, strips⟩

/-- **The deletion of a corner that reads its own host ribbon carries the labels and the owner labels and keeps the
replay facts** (Lemmas 14.9, 14.23 and 14.34): a step without events whose new node, the COPY node on the other legs,
is a coupon and no strip. -/
theorem deleteLoop_carriesOwners (st : MacroState) (s : Bool) (ℓA h : ℕ) (ox : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (sub : [copyNode T.L (ℓA :: ox), cornerNode (T.L.corner s) ℓA h h].Subperm st.1.2.2) (nd : ℓA ≠ h)
    (away : ∀ o ∈ ox, o ≠ ℓA ∧ o ≠ h) (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)])
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) ∧
      LabelReplay T (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) (replayRecord L [])) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.deleteLoop st.1 s ℓA h ox) []) := by
  have items := T.deleteLoop_labels listOne tsrc st s ℓA h ox rec wf sub nd away wox
  have coup : ∀ v ∈ [copyNode T.L ox], ∃ l, v.1 = .inl l := fun v hv => by
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨_, rfl⟩
  refine ⟨⟨CarriesLabels.of_items items, lr.step items.1 (lr.replays.replaceRegion_nil _ _ _)
    (newOwners_of_inl coup) (newStripYs_of_unflagged fun v hv q hq => ?_)⟩,
    fun _ ho => items.1.ownerLabels_of_inl ho coup⟩
  rw [List.mem_singleton] at hv
  subst hv
  simp only [copyNode, List.mem_map] at hq
  obtain ⟨_, _, rfl⟩ := hq
  rfl

/-- **The deletion of a corner on its own host loop with its COPY node of one leg keeps the labels**
(Section 14): a step in region form without events and without new nodes. -/
theorem deleteLoneCorner_labels (st : MacroState) (s : Bool) (ℓA h : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (sub : [copyNode T.L [ℓA], cornerNode (T.L.corner s) ℓA h h].Subperm st.1.2.2) (nd : ℓA ≠ h) :
    RegionStep st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) [] []
        [copyNode T.L [ℓA], cornerNode (T.L.corner s) ℓA h h] [] [ℓA,h] [] ∧
      LocalJoins T listOne tsrc st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) []
        [copyNode T.L [ℓA], cornerNode (T.L.corner s) ℓA h h] [] [] ∧
      OriginsInDrawing T st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) [] ∧
      NewNodeStarts T listOne tsrc st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) ∧
      (StripLabels T st → StripLabels T (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) [])) := by
  set R := [copyNode T.L [ℓA], cornerNode (T.L.corner s) ℓA h h] with hR
  have ndAll : [ℓA,h].Nodup := by simp [nd]
  have portsR := T.deleteLoneCorner_portList s ℓA h
  have twice : ∀ x ∈ [ℓA,h], (portList R).count x = 2 :=
    count_two_of_perm portsR ndAll (fun x _ hx => absurd hx List.not_mem_nil)
  have wf' := st.1.wellFormed_replaceRegion_ports wf R [] [ℓA,h] [] sub [] portsR (by simp [portList]) ndAll
    List.nodup_nil (by simp) (by simp) (by simp) (by simp) (by simp)
  have h' : RegionStep st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) [] [] R [] [ℓA,h] [] :=
    regionStep_noEvents (by rw [Macro.extendWords_nil]; rfl) rec wf wf' (fun v hv => sub.subset hv)
      (fun v hvs hvR q hq hqI => eraseAll_away st.1 wf _ sub q.1 (twice q.1 hqI) v (mem_eraseAll_keep _ _ hvs hvR)
        (List.mem_map_of_mem hq))
      (fun v hv q hq hqI => by
        exfalso
        simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simp only [copyNode, List.map_cons, List.map_nil, List.mem_singleton] at hq
          subst hq
          simp at hqI
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at hqI)
      (fun _ h => absurd h List.not_mem_nil)
  have strips : StripLabels T st → StripLabels T (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) :=
    fun hs => h'.stripLabels hs fun v hv => absurd hv List.not_mem_nil
  obtain ⟨j, o, n⟩ := h'.no_old T listOne tsrc (fun v hv => absurd hv List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h', j, o, n, strips⟩

/-- **The deletion of a corner on its own host loop with its COPY node of one leg carries the labels and the owner
labels and keeps the replay facts** (Lemmas 14.9, 14.11, 14.23 and 14.34): a step without events and without new
nodes. -/
theorem deleteLoneCorner_carriesOwners (st : MacroState) (s : Bool) (ℓA h : ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (sub : [copyNode T.L [ℓA], cornerNode (T.L.corner s) ℓA h h].Subperm st.1.2.2) (nd : ℓA ≠ h)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) ∧
      LabelReplay T (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) (replayRecord L [])) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.deleteLoneCorner st.1 s ℓA h) []) := by
  have items := T.deleteLoneCorner_labels listOne tsrc st s ℓA h rec wf sub nd
  have coup : ∀ v ∈ ([] : List MacroVertex), ∃ l, v.1 = .inl l := fun v hv => absurd hv List.not_mem_nil
  exact ⟨⟨CarriesLabels.of_items items, lr.step items.1 (lr.replays.replaceRegion_nil _ _ _)
    (newOwners_of_inl coup) (newStripYs_of_unflagged fun v hv => absurd hv List.not_mem_nil)⟩,
    fun _ ho => items.1.ownerLabels_of_inl ho coup⟩

end ReplayTable

end SymPlGH.Record.Direct
