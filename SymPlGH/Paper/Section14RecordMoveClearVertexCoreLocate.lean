module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreSlots

/-!
# Where a leg of a sector of the cleared vertex is read (proof of Theorem 14.10, `Clearing`)

In the cleared state, a leg of the contour of the chains in the sector of the white corner `y` lies in the corner `y`
or, for the first sector, in the grafts moved to the edge of `x`; so the only entry of a white face that reads it is
the entry whose white corner is `y` (`VertexClearedAt.sector_leg_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The dart across the edge of a dart of a white face lies in a black face. -/
theorem right_mem_blacks {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState Dt} (hu : UInv Kt letters decs PM st) {w : Dt}
    (hcolw : st.C.faceColour w = false) : st.S.right w ∈ st.blacks.flatten := by
  have hcol : st.C.faceColour (st.S.right w) = true := by rw [st.C.colourAcrossEdge, hcolw]; rfl
  have cover := hu.records.face_cover (st.S.right w)
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · exact h
  · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
    rw [(hu.records.whiteCycle L' hL').2 _ hw'] at hcol
    exact absurd hcol (by decide)
  · obtain ⟨L', hL', hw'⟩ := List.mem_flatten.mp h
    rw [(hu.records.outerCycle L' hL').2 _ hw'] at hcol
    exact absurd hcol (by decide)

/-- A black corner lies in a white face. -/
theorem faceColour_of_black {st : OState Dt} {x : Dt} (hx : st.black x = true) : st.C.faceColour x = false := by
  have h1 := st.C.colourAtFace (st.S.right x)
  have h2 := st.C.colourAcrossEdge x
  have hinv : st.S.right (st.S.right x) = x := st.C.pairInvolutive x
  simp only [Equiv.Perm.mul_apply, hinv] at h1
  unfold OState.black at hx
  rw [h1, h2] at hx
  simpa using hx

theorem itemLegs_flatMap_items (L : List CTree) : itemLegs (L.flatMap CTree.items) = L.flatMap CTree.legs := by
  unfold itemLegs
  rw [List.filterMap_flatMap]
  exact List.flatMap_congr fun c _ => (CTree.legs_eq_items c).symm

section Locate

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- **A leg of the sector of the white corner `y` is read only by the entry of `y`**: in an entry of a dart `w` of a
white face, `w'` the dart before it, a leg of the contour of the chains in the sector of `y` makes `right w' = y`. -/
theorem VertexClearedAt.sector_leg_entry {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) (hu₃ : UInv Kt letters decs PM S₃)
    (hgraft : ∀ y ∈ (chS.take (graftCount chR)).flatMap CTree.items, IsLeg y)
    {j : ℕ} {y : Dt} (hj : (evens dsx)[j]? = some y) {a : ℕ}
    (ha : a ∈ itemLegs ((splitInr (chS.flatMap CTree.items)).getD j []))
    {w w' : Dt} (hw' : S.black (S.S.right w') = false) (hfw : S.S.left (S.S.right w') = w)
    (hwc : S.C.faceColour w = false) (haw : a ∈ itemLegs (S₃.deco.entry w w')) : S.S.right w' = y := by
  have hS₃ : S₃.S = S.S := OState.S_of_base h.base
  have hb₃ : S₃.black = S.black := OState.black_of_base h.base
  have hc₃ : S₃.C.faceColour = S.C.faceColour := OState.faceColour_of_base h.base
  have hyw : S.black y = false := evens_white (altDarts_cycle h.cycle h.black) y (List.mem_of_getElem? hj)
  have hy₃ : S₃.black y = false := by rw [hb₃]; exact hyw
  have hw'₃ : S₃.black (S.S.right w') = false := by rw [hb₃]; exact hw'
  have hrw : S.S.right w ∈ S₃.blacks.flatten := by
    have := right_mem_blacks hu₃ (w := w) (by rw [hc₃]; exact hwc)
    rwa [hS₃] at this
  have hrx : S.S.right x ∈ S₃.blacks.flatten := by
    have := right_mem_blacks hu₃ (w := x) (by rw [hc₃]; exact faceColour_of_black h.black)
    rwa [hS₃] at this
  have hentry : itemLegs (S₃.deco.entry w w') =
      S₃.deco.fringeLegs (S.S.right w) ++ itemLegs (S₃.seg (S.S.right w')) := by
    show itemLegs ((S₃.deco.fringeLegs (S₃.S.right w)).map Sum.inl ++ S₃.seg (S₃.S.right w')) = _
    rw [hS₃, Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
  rw [hentry, List.mem_append] at haw
  have hseg := h.seg_hub j y hj
  set P := (splitInr (chS.flatMap CTree.items)).getD j [] with hP
  set k := (if j = 0 then ((chS.take (graftCount chR)).flatMap CTree.items).length else 0) with hk
  have hPs : P = P.take k ++ S₃.seg y := by rw [hseg, List.take_append_drop]
  rw [hPs, Decision.Even.Open.itemLegs_append, List.mem_append] at ha
  rcases ha with ha | ha
  · have hj0 : j = 0 := by
      by_contra hne
      simp only [hk, hne, ↓reduceIte, List.take_zero] at ha
      exact List.not_mem_nil ha
    have htk : P.take k = (chS.take (graftCount chR)).flatMap CTree.items := by
      subst hj0
      obtain ⟨s₀, ss, hs₁, hs₂⟩ :=
        splitInr_head_legs (R := (chS.drop (graftCount chR)).flatMap CTree.items) hgraft
      have hsplit : chS.flatMap CTree.items = (chS.take (graftCount chR)).flatMap CTree.items ++
          (chS.drop (graftCount chR)).flatMap CTree.items := by
        rw [← List.flatMap_append, List.take_append_drop]
      have : P = (chS.take (graftCount chR)).flatMap CTree.items ++ s₀ := by rw [hP, hsplit, hs₂]; rfl
      rw [this, hk]
      simp
    rw [htk, itemLegs_flatMap_items] at ha
    have hga : a ∈ S₃.deco.fringeLegs (S.S.right x) := by
      show a ∈ (S₃.fringes (S.S.right x)).flatMap _
      rw [h.fringes, Function.update_self, List.flatMap_append, List.mem_append, List.flatMap_map]
      exact Or.inr ha
    rcases haw with haw | haw
    · have := Decision.Even.Open.eq_of_mem_flatMap_nodup (fun d => S₃.deco.fringeLegs d)
        (uinv_fringeLegs_nodup hu₃) hrw hrx haw hga
      have hwx : w = x := S.S.right.injective this
      have h₁ : S.S.right w' = S.S.left⁻¹ x := by rw [← hwx, ← hfw]; simp
      subst hj0
      rw [evens_getElem?] at hj
      have hlt : 0 < dsx.length := by
        rcases dsx with _ | ⟨_, _⟩
        · simp at hj
        · simp
      rw [cycle_getElem? h.cycle 0 hlt] at hj
      rw [h₁, ← Option.some.inj hj]
      simp
    · exact (uinv_seg_leg_not_fringe hu₃ hw'₃ (mem_itemLegs.mp haw) hrx hga).elim
  · rcases haw with haw | haw
    · exact (uinv_seg_leg_not_fringe hu₃ hy₃ (mem_itemLegs.mp ha) hrw haw).elim
    · exact (uinv_seg_leg_unique hu₃ hy₃ hw'₃ (mem_itemLegs.mp ha) (mem_itemLegs.mp haw)).symm

end Locate

end SymPlGH.Paper.Section14Record
