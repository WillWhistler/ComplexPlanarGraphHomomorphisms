module

public import SymPlGH.Paper.Section14RecordNodesShadedLeafStrings
public import SymPlGH.Paper.Section14RecordWiringShadedLeafSeries
public import SymPlGH.Paper.Section14RecordNodesShadedBigonMove

/-!
# The record before the box of the shaded doubled leaf is a record of the diagram on the way (Lemma 14.39 (b))

At a record of the run where the shaded doubled leaf applies, the record before the box (`Record.slPreBox`) keeps the
runs of the diagram and is reached from the record before the move by a step of the wiring record: the head of the row
and the row up to it send the old occurrences back (`slPreBox_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The trees of the record before the box lie on the program of the move. -/
theorem Record.slPreBox_treesBelow {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {r R : Record} (hI : RunInv K r) (d : ℕ)
    (hR : (r.sbParts d).sLL.2 <+: R.program) :
    ∀ t ∈ (r.slPreBox ops R d).trees, t.NodesBelow (r.slPreBox ops R d).program.length := by
  have hRl : (r.sbParts d).sLL.2.length ≤ R.program.length := hR.length_le
  obtain ⟨⟨mr, hmr⟩, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hrl : r.program.length ≤ R.program.length := by
    have : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmr]; simp
    omega
  intro t ht
  show t.NodesBelow R.program.length
  have htr : (r.slPreBox ops R d).trees = (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++
      r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  rw [htr] at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp hv with hv | hv
    · unfold Record.sbRrTrees at hv
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · exact RTree.nodesBelow_le hrl _ (hI.treesBelow _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
        · rw [Record.sbParts_vx]
          exact RTree.nodesBelow_le hrl _ (rerootAt_fine _ _ _ (Record.fine_vertex hI _)).1
      · rw [Record.sbParts_vy]
        exact RTree.nodesBelow_le hrl _ (rerootAt_fine _ _ _ (Record.fine_vertex hI _)).1
    · unfold Record.sbNewCross at hv
      rcases List.mem_append.mp hv with hv | hv
      · cases hs : (r.sbParts d).sI.1 with
        | none => rw [hs] at hv; simp at hv
        | some P =>
          rw [hs] at hv
          simp only [List.mem_singleton] at hv
          subst hv
          obtain ⟨-, -, hP⟩ := Record.sb_sI_spec hI d
          have := hP P hs
          have : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sLL.2.length := by rw [hmI]; simp
          exact ⟨by omega, trivial⟩
      · obtain ⟨κ, P, hP', rfl⟩ := sbStretchCross_nodes _ _ _ v hv
        obtain ⟨-, -, hL⟩ := Record.sb_sL_spec hI d
        have := hL P hP'
        have : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sLL.2.length := by rw [hmL]; simp
        exact ⟨by omega, trivial⟩
  · exact RTree.nodesBelow_le hrl _ (hI.treesBelow _ (List.mem_append_right _ ht))

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

variable {D Cat K Kt letters decs PM ops test scale}

set_option maxHeartbeats 1000000 in
/-- **The record before the box is a record of the diagram on the way** (Lemma 14.39 (b)): it keeps the runs of the
diagram and is reached from the record before the move by a step of the wiring record. -/
theorem slPreBox_stage (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hP : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRow : SLPreBoxRow D Cat K Kt letters decs PM ops test scale)
    (hPreO : SLPreBoxOccs D Cat K Kt letters decs PM ops test scale)
    (x : Input D) (r : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hI : PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape) (hT : ExprsTgtShape r.exprs)
    (hRS : r.RotSides) (r' : Record) (hop : shadedLeafOp ops test scale r d = some r') :
    PlusRunInvW Cat K (r.slPreBox ops r' (r.graph.slDart d)) ∧
      Record.RunRow Cat K r (r.slPreBox ops r' (r.graph.slDart d)) := by
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hH' := hM'.1
  have hcov' : Record.Covered Cat K r' := (hP x r d hH hA hI hT hRS r' hop).1.covered
  have hI₀ := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', hfeq, -, hfs⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d with hd'
  have hop' : shadedLeafOpAt ops test scale r d' = some r' := hop
  have h : SLShape r d' := slShape_of_denotes hde hu hI₀ ha'
  have hG := plusInvCover_slGrow Cat K hCat hNew hK hI₀ d' ⟨hI.1, hI.2.1⟩
  have hPG := hG.1
  have hFCG := hG.2
  -- the head of the row
  obtain ⟨⟨more, hmore, -⟩, ⟨new, hnew, -⟩⟩ := shadedLeafOp_grows ops test scale hop'
  have hRp : ∃ more, (r.slCupR ops r' d').program = r.slProgram d' ++ more := ⟨more, hmore⟩
  have hRe : ∃ new, (r.slCupR ops r' d').exprs = r.exprs ++ new := by
    show ∃ new', (r.slCupExprs ops r' d').1 = r.exprs ++ new'
    simp only [Record.slCupExprs, slCupWrite, hnew, List.append_assoc]
    exact ⟨_, rfl⟩
  have hfl : 0 < r.faces.length := lt_of_le_of_lt (Nat.zero_le _) (sl_W_lt hde hu ha')
  have hO₁ := Record.slHead_oldOccs (Cat := Cat) hI₀ h hCat hNew hK htr hI.1.covered
    (Record.slGrow_growInv hK hI₀ hon d') hPG hRp hRe hI'.backward hfl (N := r.program.length) le_rfl
  obtain ⟨hch, -, -⟩ := Record.slHead_links (Cat := Cat) hI₀ h hCat hNew hK htr (Record.slGrow_growInv hK hI₀ hon d')
    hPG hFCG hRp hRe hI'.backward hfl
  have hhead := plusRunInvW_of_links (rs := [r.slR (r.slCupR ops r' d'), r.slRr (r.slCupR ops r' d') d',
    r.slRrE (r.slCupR ops r' d') d']) hPG.runs hch
  simp only [List.getLastD_cons, List.getLastD_nil] at hhead
  obtain ⟨rs, hrs, hlast⟩ := hRow hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov'
  have hpre := plusRunInvW_of_links hhead hrs
  rw [hlast] at hpre
  have hO₂ := hPreO hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov' r.program.length le_rfl
  -- the step
  have hprefix : r.program <+: r'.program := shadedLeafOp_prefix hI₀ hop
  obtain ⟨msl, hmsl⟩ := Record.slProgram_sLL hI₀ d'
  have hsLL : (r.sbParts d').sLL.2 <+: r'.program := by
    exact ⟨msl ++ more, by rw [← List.append_assoc, ← hmsl, ← hmore]⟩
  have hOL : Record.OccLetters Cat K (r.slPreBox ops r' d') :=
    Record.occLetters_of (Record.slPreBox_keys_nodup ops r' hI₀ h) (Record.slPreBox_treesBelow ops hI₀ d' hsLL)
  exact ⟨hpre, Record.RunRow.of_step ⟨hprefix, Record.RunSeriesBelow.of_occ hF hI₀.backward hI'.backward le_rfl
    hprefix hI.1.runs hpre (Record.occLetters_of hI₀.keysNodup hI₀.treesBelow) hOL (hO₁.trans hO₂)⟩⟩

end Move

end SymPlGH.Paper.Section14Record
