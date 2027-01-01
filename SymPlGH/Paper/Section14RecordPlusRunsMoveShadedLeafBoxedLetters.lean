module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedAbsent
public import SymPlGH.Paper.Section14RecordMoveShadedMergedWords

/-!
# The runs of the shaded doubled leaf: the letters before the block for the leaf at `x` (proof of Lemma 14.23)

The near side of the crossing of a tree of the left side reads as many letters as the tree, so a stretch with the near
sides reads the letters of its contour (`sbStretchNear_letters`), and the far sides read the letters of the trees of
the left side (`sbStretchFar_letters`). For the leaf at `x` the items `S_h M' C_r` that `W` and the box face read after
the box therefore read the letters of `S_h ρ A` and of the contour of the closed tree of the leaf after the block `V`
(`Record.slBox_i₀_x`); with the leaf at `y` (`Record.slBox_i₀`) this holds on both sides (`Record.slBox_i₀_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The near sides read the letters of the trees**: a stretch with each tree of the left side replaced by the near
side of its crossing reads the letters of its contour, on a program extending the strings. -/
theorem sbStretchNear_letters : ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (keys : List ℕ) {P : WordProgram},
    Backward ws → (∀ f ∈ fs, f.2.NodesBelow ws.length) → (∃ more, P = (leftNodes ws fs).2 ++ more) →
    sbItemsLen P (sbStretchNear fs keys (leftNodes ws fs).1) = slLetters P (stretchContour fs) ∧
      sbItemsLen P (sbStretchFar fs keys (leftNodes ws fs).1) =
        slLetters P (stretchContour (fs.filter fun f => !f.1))
  | [], _, _, _, _, _, _ => by simp [sbStretchNear, sbStretchFar, sbItemsLen, slLetters, stretchContour, itemsString]
  | f :: fs, ws, keys, P, hB, hbel, hP => by
    have hc : ∀ g ∈ f :: fs, slLetters P g.2.contour = sbItemsLen P g.2.ritems := fun g _ => by
      unfold slLetters; rw [RTree.sbItemsLen_ritems]
    by_cases hf : f.1 = true
    · have hLN : leftNodes ws (f :: fs) = leftNodes ws fs := by simp only [leftNodes, hf, ↓reduceIte]
      rw [hLN] at hP ⊢
      obtain ⟨h1, h2⟩ := sbStretchNear_letters fs ws keys hB (fun g hg => hbel g (List.mem_cons_of_mem _ hg)) hP
      rw [sbStretchNear.eq_2, sbStretchFar.eq_2]
      simp only [hf, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true]
      refine ⟨?_, h2⟩
      show _ = slLetters P (f.2.contour ++ stretchContour fs)
      rw [sbItemsLen_append_ex, h1, slLetters_append_ex, hc f List.mem_cons_self]
    · have hf' : f.1 = false := by simpa using hf
      have hcb : ∀ y ∈ f.2.contour, y.1 < ws.length := RTree.contour_below f.2 (hbel f List.mem_cons_self)
      obtain ⟨⟨m, hm⟩, hBW, hacc, hwd, -⟩ := pushAll_spec hB f.2.contour hcb
      have hbel' : ∀ g ∈ fs, g.2.NodesBelow (pushAll ws f.2.contour).2.length := fun g hg =>
        RTree.nodesBelow_le (by rw [hm, List.length_append]; omega) _ (hbel g (List.mem_cons_of_mem _ hg))
      have hLN1 : (leftNodes ws (f :: fs)).1 =
          (pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1 := by
        simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte]; rfl
      have hLN2 : (leftNodes ws (f :: fs)).2 = (leftNodes (pushAll ws f.2.contour).2 fs).2 := by
        simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hLN2] at hP
      obtain ⟨h1, h2⟩ := sbStretchNear_letters fs (pushAll ws f.2.contour).2 keys.tail hBW hbel' hP
      obtain ⟨mm, hmm⟩ := leftNodes_prefix (pushAll ws f.2.contour).2 fs
      obtain ⟨mP, hmP⟩ := hP
      have hPW : P = (pushAll ws f.2.contour).2 ++ (mm ++ mP) := by rw [hmP, hmm, List.append_assoc]
      -- the letters of the string of the tree
      have hstr : slLetters P f.2.contour = slLetters ws f.2.contour := by
        rw [hPW, hm, List.append_assoc, slLetters_grow_ex _ _ _ hcb]
      have eC : stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := rfl
      have eF : stretchContour ((f :: fs).filter fun f => !f.1) =
          f.2.contour ++ stretchContour (fs.filter fun f => !f.1) := by
        simp only [List.filter_cons, hf', Bool.not_false, ↓reduceIte]; rfl
      rw [hLN1, sbStretchNear.eq_2, sbStretchFar.eq_2, eC, eF, slLetters_append_ex, slLetters_append_ex]
      simp only [hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      cases hP0 : (pushAll ws f.2.contour).1 with
      | none =>
        have h0 := pushAll_none_iff ws _ hP0
        have hz : slLetters P f.2.contour = 0 := by rw [h0]; rfl
        simp only [hz, Nat.zero_add]
        exact ⟨h1, h2⟩
      | some p =>
        have hwp : (P.word p).length = slLetters P f.2.contour := by
          rw [hstr]
          have hlt := hacc p hP0
          rw [hPW, WordProgram.word_append _ _ hlt]
          have : accWordS (pushAll ws f.2.contour).2 (pushAll ws f.2.contour).1 = itemsString ws f.2.contour := hwd
          rw [hP0] at this
          unfold slLetters; rw [← this]; rfl
        refine ⟨?_, ?_⟩
        · simp only [sbItemsLen, List.map_cons, List.sum_cons] at h1 ⊢
          rw [h1, hwp]
        · simp only [sbItemsLen, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] at h2 ⊢
          rw [h2, hwp]; omega

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **For the leaf at `x` the items `S_h M' C_r` read the letters of `S_h ρ A` and of the contour of the closed tree of
the leaf after the block `V`.** -/
theorem slBox_i₀_x {r : Record} (hI : RunInv K r) (d : ℕ)
    (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d)
    (hs : r.graph.slSide d = false) :
    sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d) := by
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have eA : r.slA d = stretchItemsOf (r.sbParts d).J := ((Record.sl_stretch_sides hRL hFF).1 hs).2
  have hB := slBlock_nodes hI d
  have hR0 := Record.sl_items_lt hI d
  -- the program of the normal forms extends the strings of the trees of the left side
  have hextL : ∃ more, (r.slProgram d) = (r.sbParts d).sL.2 ++ more := by
    obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
    obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
    obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
    exact ⟨mL ++ a ++ b, by
      show (r.slParts d).ny.2.1.1 = _
      rw [eb]; show (r.slParts d).nx.2.1.1 ++ b = _; rw [ea]
      show (r.sbParts d).sLL.2 ++ a ++ b = _; rw [hmL]; simp⟩
  obtain ⟨⟨mI, hmI⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  have hbel : ∀ g ∈ r.sbJI d, g.2.NodesBelow (r.sbParts d).sI.2.length := fun g hg =>
    RTree.nodesBelow_le (by rw [hmI, List.length_append]; omega) _ (Record.sb_JI_fine hI d g hg).1
  obtain ⟨hNear₀, hFar₀⟩ := sbStretchNear_letters (r.sbJI d) (r.sbParts d).sI.2 (r.sbLeftKeys d) hBI hbel hextL
  have hNear : sbItemsLen (r.slProgram d) (sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) =
      slLetters (r.slProgram d) (stretchContour (r.sbJI d)) := hNear₀
  have hFar : sbItemsLen (r.slProgram d) (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) =
      slLetters (r.slProgram d) (stretchContour ((r.sbJI d).filter fun f => !f.1)) := hFar₀
  -- the left-hand side
  have hL : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      sbItemsLen (r.slProgram d) (r.slSegR d) + sbItemsLen (r.slProgram d) (r.slRho d) +
        slLetters (r.slProgram d) (stretchContour (r.sbJI d)) +
        slLetters (r.slProgram d) (stretchContour ((r.sbJI d).filter fun f => !f.1)) := by
    have e1 : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
        sbItemsLen (r.slRf₂ ops d).1.program (r.slSegR d ++ r.slRho d ++ (r.slNearJ d ++ r.slNearI d) ++ r.slFarL d) := by
      unfold slBoxSg slBoxM slBoxCr
      simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append, sbItemsLen_append_ex, sbItemsLen_relabel_ex]
      omega
    have hn : ∀ x ∈ r.slSegR d ++ r.slRho d ++ (r.slNearJ d ++ r.slNearI d) ++ r.slFarL d,
        x.node < (r.slProgram d).length := fun x hx => hB x (by simp only [List.mem_append] at hx ⊢; tauto)
    rw [e1, hm₂, sbItemsLen_append_prog _ hn, ← slNearJI]
    simp only [sbItemsLen_append_ex]
    rw [hNear, show r.slFarL d = sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 from rfl, hFar]
  -- the right-hand side
  have hX : r.slNX d = sbItemsLen (r.slProgram d) (r.slSegR d) + sbItemsLen (r.slProgram d) (r.slRho d) +
      slLetters (r.slProgram d) (stretchContour (r.sbParts d).J) := by
    unfold slNX
    rw [slLetters_flags]
    have hn : ∀ x ∈ r.slSegR d ++ r.slRho d ++ r.slA d, x.node < r.program.length := by
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (h | h) | h
      · exact hR0 x (by simp [h])
      · exact hR0 x (List.mem_append_right _ h)
      · exact hR0 x (by simp [h])
    rw [← sbItemsLen_append_prog m₀ hn, ← hm₀]
    simp only [sbItemsLen_append_ex, eA, sbItemsLen_stretchItemsOf]
    rfl
  have hC : slLetters (r.slRf₂ ops d).1.program (r.slTu₀ d).contour - slLetters (r.slRf₂ ops d).1.program (r.slV d) =
      slLetters (r.slProgram d) (stretchContour (r.sbParts d).I) +
        slLetters (r.slProgram d) (stretchContour ((r.sbJI d).filter fun f => !f.1)) := by
    have hcl := Record.sl_tu₀_contour_lt hI d
    have e0 : (r.slTu₀ d).contour = r.slV d ++ (r.slTu₀ d).contour.drop (r.slCntU d) :=
      (List.take_append_drop _ _).symm
    have hdrop : ∀ x ∈ (r.slTu₀ d).contour.drop (r.slCntU d), x.1 < (r.slProgram d).length :=
      fun x hx => hcl x (List.mem_of_mem_drop hx)
    rw [e0, slLetters_append_ex, Nat.add_sub_cancel_left, hm₂, slLetters_grow_ex _ _ _ hdrop]
    obtain ⟨-, hstr⟩ := sl_cfineString hI d
    have e2 : slLetters (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)) =
        slLetters (r.slProgram d) (r.slCfine d) := by
      unfold slLetters; rw [hstr, length_dualWord']
    rw [e2]
    unfold Record.slCfine
    rw [if_neg (by simp [hs]), slLetters_append_ex, slLetters_dualList]
    rfl
  have hJI : slLetters (r.slProgram d) (stretchContour (r.sbJI d)) =
      slLetters (r.slProgram d) (stretchContour (r.sbParts d).J) +
        slLetters (r.slProgram d) (stretchContour (r.sbParts d).I) := by
    rw [stretchContour_append, slLetters_append_ex]
  unfold slRetI₀
  rw [hL, hX, hC, hJI]
  omega

/-- **The items `S_h M' C_r` read the letters of `S_h ρ A` and of the contour of the closed tree of the leaf after the
block `V`**, on both sides. -/
theorem slBox_i₀_all {r : Record} (hI : RunInv K r) (d : ℕ)
    (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hFF : r.graph.F (r.graph.F d) = d) :
    sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d) := by
  cases hs : r.graph.slSide d
  · exact slBox_i₀_x ops hI d hRL hFF hs
  · exact slBox_i₀ ops hI d hRL hFF hs

end Record

end SymPlGH.Paper.Section14Record
