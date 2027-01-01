module

public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSeg
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMid
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEdges

/-!
# Front intervals in the unmodified rotation

Each surrounding wrap contributes the length of its word at the left.
An inclusion, adjoint or seam preserves the offset.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐃" => Disc Letter (Piece P)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)

theorem frontMid_incl (Δ : 𝐃) :
    FrontSeg (𝐊) (inclR oR oL (inclL Cat oR oL Δ)) (inclPre oR ++ inclPre oL) Δ 0 := by
  cases oR <;> cases oL
  · exact .self _
  · exact .seam _ _ (.self _)
  · exact .seam _ _ (.self _)
  · exact .seam _ _ (.seam _ _ (.self _))

theorem frontMid_adj (Δ : 𝐃) :
    FrontSeg (𝐊) (adjL Cat oR oL (adjR Cat oR oL Δ)) (inclPre oL ++ inclPre oR) Δ 0 := by
  cases oL <;> cases oR
  · exact .self _
  · exact .seam _ _ (.self _)
  · exact .seam _ _ (.self _)
  · exact .seam _ _ (.seam _ _ (.self _))

theorem frontMid_seam (s : 𝐒) (Δ : 𝐃) :
    FrontSeg (𝐊) (seamDisc Cat oR oL s Δ) (seamPre s) Δ 0 := by
  obtain ⟨sR,sL⟩ := s
  cases sL <;> cases sR
  · exact .self _
  · exact .seam _ _ (.seam _ _ (.self _))
  · exact .seam _ _ (.seam _ _ (.self _))
  · exact .seam _ _ (.seam _ _ (.seam _ _ (.seam _ _ (.self _))))

theorem frontMid_wrap (q : ℕ × Bool) (Δ : 𝐃) :
    FrontSeg (𝐊) (rotWrap Cat ws oR oL q Δ) [.compR, .compR, .tens_r, .tens_l] Δ
      (Cat.pws ws [q]).length := .wrap _ _ _ (.self _)

variable (ss : List (𝐒))

theorem frontMid_wraps (D : List (ℕ × Bool)) (Δ : 𝐃) :
    FrontSeg (𝐊) (rotWraps' Cat ws oR oL ss D Δ) (seamInnerSteps ss D.length) Δ
      (Cat.pws ws D).length := by
  induction D generalizing ss with
  | nil => exact .self _
  | cons q qs ih =>
    cases qs with
    | nil => exact frontMid_wrap Cat ws oR oL q Δ
    | cons r rs =>
      let E := rotWraps' Cat ws oR oL ss.tail (r :: rs) Δ
      have h := ((frontMid_wrap Cat ws oR oL q (seamDisc Cat oR oL (ss.headD (none,none)) E)).trans
        (frontMid_seam Cat ws oR oL (ss.headD (none,none)) E)).trans (ih ss.tail)
      have hw : Cat.pws ws (q :: r :: rs) = Cat.pws ws [q] ++ Cat.pws ws (r :: rs) := by
        simp [PlusCatalogue.pws]
      rw [rotWraps', hw, List.length_append]
      simpa only [List.length_cons, seamInnerSteps, Nat.add_zero] using h

theorem frontMid_layout (D : List (ℕ × Bool)) (dJ : 𝐃) :
    FrontSeg (𝐊) (rotMidDisc Cat ws oR oL ss D dJ) (rotMidPath oR oL ss D) dJ
      (Cat.pws ws D).length := by
  have h := ((frontMid_incl Cat ws oR oL _).trans
    (frontMid_wraps Cat ws oR oL ss D (adjL Cat oR oL (adjR Cat oR oL dJ)))).trans
      (frontMid_adj Cat ws oR oL dJ)
  simpa only [rotMidPath, rotMidDisc, List.append_assoc, Nat.add_zero, Nat.zero_add] using h

/-- The original child of the rotation before its final pairing. -/
theorem frontMid_rotation (dJ : 𝐃) (c₁ : List Item) :
    FrontSeg (𝐊) (rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ)
      (rotMidPath oR oL ss (rotPorts Cat ws c₁)) dJ
      (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)).sum := by
  have h := frontMid_layout Cat ws oR oL ss (rotPorts Cat ws c₁) dJ
  rw [rot_pws_rotPorts, pws_dualPorts] at h
  rw [portLens_sum]
  simpa only [WordNode.dualWord, List.length_reverse, List.length_map,
    PlusCatalogue.pws, PlusCatalogue.portsWord] using h

theorem frontEdge_wraps (pre : List (ℕ × Bool)) (q : ℕ × Bool) (suf : List (ℕ × Bool)) (Δ : 𝐃) :
    FrontSeg (𝐊) (rotWraps' Cat ws oR oL ss (pre ++ q :: suf) Δ)
      (seamWrapSteps ss pre.length)
      (rotWrap Cat ws oR oL q (rotEdgeTail Cat ws oR oL (ss.drop pre.length) suf Δ))
      (Cat.pws ws pre).length := by
  induction pre generalizing ss with
  | nil =>
    cases suf <;> exact .self _
  | cons a pre ih =>
    have he : rotWraps' Cat ws oR oL ss (a :: pre ++ q :: suf) Δ =
        rotWrap Cat ws oR oL a (seamDisc Cat oR oL (ss.headD (none, none))
          (rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ)) := by
      cases pre <;> rfl
    let E := rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ
    have h := ((frontMid_wrap Cat ws oR oL a (seamDisc Cat oR oL (ss.headD (none, none)) E)).trans
      (frontMid_seam Cat ws oR oL (ss.headD (none, none)) E)).trans (ih ss.tail)
    have hw : Cat.pws ws (a :: pre) = Cat.pws ws [a] ++ Cat.pws ws pre := by
      simp [PlusCatalogue.pws]
    have hd : ss.drop (pre.length + 1) = ss.tail.drop pre.length := by cases ss <;> simp
    rw [he, hw, List.length_append, List.length_cons, hd, seamWrapSteps]
    simpa only [Nat.add_zero] using h

/-- A selected wrap in the unmodified rotation occupies the interval after the prefix. -/
theorem frontEdge_layout {D pre suf : List (ℕ × Bool)} {q : ℕ × Bool} (dJ : 𝐃)
    (hs : D = pre ++ q :: suf) :
    FrontSeg (𝐊) (rotMidDisc Cat ws oR oL ss D dJ) (rotEdgePath oR oL ss pre)
      (rotWrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ)) (Cat.pws ws pre).length := by
  subst D
  have h := (frontMid_incl Cat ws oR oL _).trans
    (frontEdge_wraps Cat ws oR oL ss pre q suf (adjL Cat oR oL (adjR Cat oR oL dJ)))
  rw [Nat.zero_add] at h
  exact h

end SymPlGH.Paper.Section14Composite
