module

public import SymPlGH.Even.Direct.WriterStepLabels
public import SymPlGH.Even.Direct.Bigon.BigonDelete

/-!
# The labels through the deletion of a black face

Lemmas 14.9 and 14.23. After the sweep and the two clearings, the
black face is bounded by its two corners alone. It is deleted together with the two corner legs of the COPY nodes
(`ReplayTable.deleteFace`). The deletion writes no event, and its new nodes, the COPY nodes on the other legs, read
strand letters only. So it keeps the labels (`ReplayTable.deleteFace_labels`): it is a step in region form without
events, its new region holds no old letter, and its new nodes are no strips.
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

/-- **The internal ribbons of a deleted face have both ports in the face**: a corner leg at its COPY node and its
corner, a host ribbon at the two corners. -/
theorem deleteFace_count (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) (nd : [ℓA,ℓQ,h₁,h₂].Nodup)
    (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂]) :
    ∀ x ∈ [ℓA,ℓQ,h₁,h₂], (portList (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy)).count x = 2 := by
  have cnt0 : ∀ x ∈ [ℓA,ℓQ,h₁,h₂], (ox ++ oy).count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => away x h hx
  have portsR : (portList (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy)).Perm
      ([ℓA,ℓQ,h₁,h₂] ++ ([ℓA,ℓQ,h₁,h₂] ++ (ox ++ oy))) := by
    rw [List.perm_iff_count]; intro x
    have hx := cnt0 x
    simp only [deleteFaceNodes,portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,
      List.map_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hx ⊢
    by_cases a : x = ℓA <;> by_cases b : x = ℓQ <;> by_cases c₁ : x = h₁ <;> by_cases c₂ : x = h₂ <;>
      simp_all <;> omega
  intro x hx
  rw [(List.perm_iff_count.mp portsR) x, List.count_append, List.count_append, List.count_eq_one_of_mem nd hx,
    cnt0 x hx]

/-- **The deletion of a black face keeps the labels** (Section 14): a step in region form without events, its
new COPY nodes reading the strand letters of the other legs, which are no strips. -/
theorem deleteFace_labels (st : MacroState) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (rec : WiringWellFormed st.wiring) (wf : st.1.WellFormed)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm st.1.2.2)
    (nd : [ℓA,ℓQ,h₁,h₂].Nodup) (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : macroWord st.1 ℓA = [(T.L.strand s,false)]) (wℓQ : macroWord st.1 ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : macroWord st.1 h₁ = [(T.L.host,false)]) (wh₂ : macroWord st.1 h₂ = [(T.L.host,false)])
    (wox : ∀ o ∈ ox, macroWord st.1 o = [(T.L.strand s,false)])
    (woy : ∀ o ∈ oy, macroWord st.1 o = [(T.L.strand (!s),false)]) :
    RegionStep st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) [] []
        (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy) [copyNode T.L ox, copyNode T.L oy] [ℓA,ℓQ,h₁,h₂] [] ∧
      LocalJoins T listOne tsrc st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) []
        (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy) [copyNode T.L ox, copyNode T.L oy] [] ∧
      OriginsInDrawing T st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) [] ∧
      NewNodeStarts T listOne tsrc st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) ∧
      (StripLabels T st → StripLabels T (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) [])) := by
  obtain ⟨-, wf'⟩ := T.macroDenote_deleteFace st.1 wf s ℓA ℓQ h₁ h₂ ox oy oxne oyne sub nd away wℓA wℓQ wh₁ wh₂
    wox woy
  have h : RegionStep st (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) [] []
      (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy) [copyNode T.L ox, copyNode T.L oy] [ℓA,ℓQ,h₁,h₂] [] :=
    regionStep_noEvents (by rw [Macro.extendWords_nil]; rfl) rec wf wf' (fun v hv => sub.subset hv)
      (fun v hvs hvR q hq hqI => eraseAll_away st.1 wf _ sub q.1
        (T.deleteFace_count s ℓA ℓQ h₁ h₂ ox oy nd away q.1 hqI) v (mem_eraseAll_keep _ _ hvs hvR)
        (List.mem_map_of_mem hq))
      (fun v hv q hq hqI => by
        simp only [deleteFaceNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd (List.mem_cons_self) hqI
          · exact ⟨_, List.mem_cons_self, List.mem_map_of_mem hx⟩
        · exfalso
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at hqI
        · exfalso
          simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp at hqI
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_map_of_mem hx⟩)
      (fun _ h => absurd h List.not_mem_nil)
  -- the other legs keep their strand words
  have keep : ∀ o ∈ ox ++ oy,
      macroWord (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []).1 o = macroWord st.1 o := fun o ho =>
    macroWord_replaceRegion st.1 _ _ _ [] o (away o ho) (by simp)
  have portsNoOld : ∀ v ∈ [copyNode T.L ox, copyNode T.L oy], ∀ q ∈ v.2,
      ∀ a ∈ macroWord (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []).1 q.1, a.1 ∉ T.oldLetters := by
    intro v hv q hq a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      rw [show ((o, false) : ℕ × Bool).1 = o from rfl, keep o (List.mem_append_left _ ho), wox o ho,
        List.mem_singleton] at ha
      rw [ha]
      exact T.strand_not_old s
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      rw [show ((o, false) : ℕ × Bool).1 = o from rfl, keep o (List.mem_append_right _ ho), woy o ho,
        List.mem_singleton] at ha
      rw [ha]
      exact T.strand_not_old (!s)
  -- the COPY nodes are no strips
  have strips : StripLabels T st → StripLabels T (st.afterMove (T.deleteFace st.1 s ℓA ℓQ h₁ h₂ ox oy) []) :=
    fun hs => h.stripLabels hs fun v hv _ _ _ _ _ _ hst => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;>
      exact absurd hst (ne_stripNode_of_unflagged (fun q hq => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
        rfl) _ _ _ _ _)
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc portsNoOld (fun _ h => absurd h List.not_mem_nil)
  exact ⟨h, j, o, n, strips⟩

end ReplayTable

end SymPlGH.Record.Direct
