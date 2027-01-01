module

public import SymPlGH.Paper.Section14PlusDiscFamilyHeadDef
public import SymPlGH.Paper.Section14PlusDiscRotSidesPlaced

/-! # Rotated letters start in heads no later than the middle child -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section
variable {W A : Type} {K : Kinds W A} {G F : Disc W A} {p q q' : List Step} {i u : ℕ}

private theorem pairHeadLift (h : FrontSeg K G p F i) (hi : i ≤ u) (hf : FrontHead K F 0 q)
    (he : q' = .compL :: (p ++ q)) : PairHead K G u q' := by
  obtain ⟨r,j,hj,hj'⟩ := hf
  refine ⟨_, he, p ++ r, i + j, by omega, ?_⟩
  rcases hj' with ⟨w,l,a,t,hs,hq⟩ | ⟨w,Y,l,a,hs,hq⟩
  · exact .inl ⟨w,l,a,t,h.trans hs, by rw [hq, List.append_assoc]⟩
  · exact .inr ⟨w,Y,l,a,h.trans hs, by rw [hq, List.append_assoc]⟩

private theorem frontHeadHere {w : List W} {l : Term W A} {a : Disc W A} (t : List Step) :
    FrontHead K (.local w (some l) (.disc a .nil)) u (.compL :: t) :=
  ⟨[], 0, Nat.zero_le _, .inl ⟨w,l,a,t,.self _,rfl⟩⟩

private theorem frontHeadCup {w Y : List W} {l : Term W A} {a : Disc W A} :
    FrontHead K (.wrap w Y l a) 0 [.compL,.tens_r] :=
  ⟨[], 0, le_rfl, .inr ⟨w,Y,l,a,.self _,rfl⟩⟩

end

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
  (c₁ : List Item) (dJ : Disc Letter (Piece P))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐃" => dualPorts (Cat.ports ws c₁)
local notation "𝐍" => (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)).sum
local notation "𝐆" => rotMidDisc Cat ws oR oL ss (rotPorts Cat ws c₁) dJ
local notation "𝐉" => adjL Cat oR oL (adjR Cat oR oL dJ)

private theorem headWidth : (Cat.pws ws (𝐃)).length = 𝐍 := by
  rw [pws_dualPorts, portLens_sum]
  simp only [WordNode.dualWord, List.length_reverse, List.length_map,
    PlusCatalogue.pws, PlusCatalogue.portsWord]

private theorem headBottom (hn : (𝐃) ≠ []) :
    FrontSeg (𝐊) (𝐆) (inclPre oR ++ inclPre oL ++ seamInnerSteps ss (𝐃).length) (𝐉) (𝐍) := by
  rw [rotPorts_eq_of_ne Cat ws hn, ← headWidth Cat ws c₁]
  have h := (frontMid_incl Cat ws oR oL _).trans (frontMid_wraps Cat ws oR oL ss (𝐃) (𝐉))
  rw [Nat.zero_add] at h
  exact h

private theorem headSplit {t : ℕ} (ht : t < (𝐃).length) :
    ∃ pre q suf, (𝐃) = pre ++ q :: suf ∧ pre.length = t ∧
      (Cat.pws ws pre).length + (Cat.pws ws [q]).length ≤ (𝐍) := by
  have hs : (𝐃) = (𝐃).take t ++ (𝐃)[t] :: (𝐃).drop (t+1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  refine ⟨_, _, _, hs, by simp [Nat.min_eq_left ht.le], ?_⟩
  have hw := headWidth Cat ws c₁
  rw [hs] at hw
  simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append] at hw ⊢
  omega

theorem pairHead_cup (hn : (𝐃) ≠ []) {t : ℕ} (ht : t < (𝐃).length) :
    PairHead (𝐊) (𝐆) (𝐍) (rotWrapPath oR oL ss t ++ [.compL,.tens_r]) := by
  obtain ⟨pre,q,suf,hs,hlen,hi⟩ := headSplit Cat ws c₁ ht
  have h := frontEdge_layout Cat ws oR oL ss dJ ((rotPorts_eq_of_ne Cat ws hn).trans hs)
  exact pairHeadLift h (by omega) frontHeadCup (by simp [rotWrapPath, rotEdgePath, hlen])

theorem pairHead_PI (hn : (𝐃) ≠ []) (t u : ℕ) :
    PairHead (𝐊) (𝐆) (𝐍) (rotSidesPI oR oL ss (𝐃).length t u).1 := by
  have hl := List.length_pos_of_ne_nil hn
  exact pairHead_cup Cat ws oR oL ss c₁ dJ hn (by omega)

private theorem headSeam (hn : (𝐃) ≠ []) {t : ℕ} (ht : t + 1 < (𝐃).length) :
    ∃ δ i, i ≤ (𝐍) ∧ FrontSeg (𝐊) (𝐆)
      (inclPre oR ++ inclPre oL ++ seamWrapSteps ss t ++ [.compR,.compR,.tens_r,.tens_l])
      (seamDisc Cat oR oL (ss.getD t (none,none)) δ) i := by
  obtain ⟨pre,q,suf,hs,hlen,hi⟩ := headSplit Cat ws c₁ (show t < (𝐃).length by omega)
  have h := frontEdge_layout Cat ws oR oL ss dJ ((rotPorts_eq_of_ne Cat ws hn).trans hs)
  have hi' := h.trans (frontMid_wrap Cat ws oR oL q _)
  cases suf with
  | nil => rw [hs,List.length_append,hlen] at ht; simp at ht
  | cons r rs =>
    have he : (ss.drop t).headD (none,none) = ss.getD t (none,none) := by
      simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]
    simp only [rotEdgePath, rotEdgeInside, rotEdgeTail, hlen, he] at hi'
    exact ⟨_,_,hi,hi'⟩

private theorem headSeamR (sp' : RotSide P) (s : Option (RotSide P)) (δ : Disc Letter (Piece P)) :
    FrontHead (𝐊) (seamDisc Cat oR oL (some sp', s) δ) 0
      (inclPre s ++ inclPre s ++ inclPre (some sp') ++ [.compL,.tens_l]) := by
  cases s
  · exact ⟨_, 0, le_rfl, .inl ⟨_,_,_,[.tens_l], .seam _ _ (.self _), rfl⟩⟩
  · exact ⟨_, 0, le_rfl, .inl ⟨_,_,_,[.tens_l], .seam _ _ (.seam _ _ (.seam _ _ (.self _))), rfl⟩⟩

private theorem headSeamL (s : Option (RotSide P)) (sp' : RotSide P) (δ : Disc Letter (Piece P)) :
    FrontHead (𝐊) (seamDisc Cat oR oL (s, some sp') δ) 0
      (inclPre (some sp') ++ [.compL,.tens_r]) :=
  ⟨_, 0, le_rfl, .inl ⟨_,_,_,[.tens_r], .seam _ _ (.self _), rfl⟩⟩

private theorem headBottomR (sp : RotSide P) :
    FrontHead (𝐊) (adjL Cat (some sp) oL (adjR Cat (some sp) oL dJ)) 0
      (inclPre oL ++ [.compL,.tens_l]) := by
  cases oL
  · exact frontHeadHere _
  · exact ⟨_, 0, le_rfl, .inl ⟨_,_,_,[.tens_l], .seam _ _ (.self _), rfl⟩⟩

theorem pairHead_SIR (hn : (𝐃) ≠ []) (hss : SeamsShaped oR oL ss (𝐃).length) (m : ℕ) :
    PairHead (𝐊) (𝐆) (𝐍) (rotSideSIR oR oL ss (𝐃).length m).1 := by
  cases oR with
  | none => exact pairHead_cup Cat ws none oL ss c₁ dJ hn (List.length_pos_of_ne_nil hn)
  | some sp =>
    unfold rotSideSIR
    split_ifs with h0 hm
    · exact ⟨[.compL,.tens_l],rfl,frontHeadHere _⟩
    · obtain ⟨hR,-⟩ := hss (m-1) (by omega)
      obtain ⟨δ,i,hi,h⟩ := headSeam Cat ws (some sp) oL ss c₁ dJ hn (t := m-1) (by omega)
      generalize hs : ss.getD (m-1) (none,none) = s at hR h ⊢
      obtain ⟨s1,s2⟩ := s
      have hs1 : s1.isSome := hR rfl
      obtain ⟨sp',rfl⟩ := Option.isSome_iff_exists.mp hs1
      exact pairHeadLift h hi (headSeamR Cat ws (some sp) oL sp' s2 δ)
        (by simp [rotSeamPath, rotWrapPath])
    · exact pairHeadLift (headBottom Cat ws (some sp) oL ss c₁ dJ hn) le_rfl
        (headBottomR Cat ws oL dJ sp) (by simp [rotBottomPath])

theorem pairHead_SIL (hn : (𝐃) ≠ []) (hss : SeamsShaped oR oL ss (𝐃).length) (m : ℕ) :
    PairHead (𝐊) (𝐆) (𝐍) (rotSideSIL oR oL ss (𝐃).length m).1 := by
  cases oL with
  | none => exact pairHead_cup Cat ws oR none ss c₁ dJ hn (List.length_pos_of_ne_nil hn)
  | some sp =>
    unfold rotSideSIL
    split_ifs with h0 hm
    · refine ⟨inclPre oR ++ [.compL,.tens_r], by simp, ?_⟩
      cases oR
      · exact frontHeadHere _
      · exact ⟨_, 0, Nat.zero_le _, .inl ⟨_,_,_,[.tens_r], .seam _ _ (.self _),rfl⟩⟩
    · obtain ⟨-,hL⟩ := hss (m-1) (by omega)
      obtain ⟨δ,i,hi,h⟩ := headSeam Cat ws oR (some sp) ss c₁ dJ hn (t := m-1) (by omega)
      generalize hs : ss.getD (m-1) (none,none) = s at hL h ⊢
      obtain ⟨s1,s2⟩ := s
      have hs2 : s2.isSome := hL rfl
      obtain ⟨sp',rfl⟩ := Option.isSome_iff_exists.mp hs2
      exact pairHeadLift h hi (headSeamL Cat ws oR (some sp) s1 sp' δ)
        (by simp [rotSeamPath, rotWrapPath])
    · exact pairHeadLift (headBottom Cat ws oR (some sp) ss c₁ dJ hn) le_rfl
        (frontHeadHere [.tens_r]) (by simp [rotBottomPath])


end SymPlGH.Paper.Section14Composite
