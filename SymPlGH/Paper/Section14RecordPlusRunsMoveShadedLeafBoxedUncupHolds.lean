module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupStrings
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupTree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds

/-!
# The runs of the shaded doubled leaf: the facts for absorbing the cups of `W`, at a record of the run (proof of
Lemma 14.23, Lemma 14.39(d))

At a record of the run where the shaded doubled leaf applies, with the record `r'` after the move, the record before
the box has the facts for absorbing the cups of `W` into the box (`slUncupFacts_holds`), given the facts that the box
step shares with the closed tree put into the box (the tree at its place, the darts of the stretches, the two edges of
the bigon, distinct keys and items read as sides of crossings and readout leaves before the box, the nodes of the tree
on the program, and the box a map of the tree). So the cups of `W` absorbed keep the runs (`slUncups_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts for absorbing the cups of `W`, at a record of the run** (see the head of the file). -/
theorem slUncupFacts_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r')
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slPreBox ops r' d).trees.flatMap RTree.keys).Nodup)
    (hitems : ∀ f, f < (r.slPreBox ops r' d).faces.length →
      ∀ it ∈ Record.faceReading ((r.slPreBox ops r' d).faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops r' d)) ∨
        (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops r' d)))
    (hslot : SlotOK (r.slTreeRec ops r' d) (r.slTu₀ d))
    (htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d)) :
    Record.SLUncupFacts Cat K ops scale r r' d N := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hde
  have hdc : d < r.graph.count := hA.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hWE.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hWE.RF]; exact hA.2.1
  obtain ⟨hsF, hsT⟩ := Record.sl_stretch_sides (r := r) (d := d) hRL hFF
  have hIB : (if r.graph.slSide d then r.slA d else r.slBs d) = stretchItemsOf (r.sbParts d).I := by
    cases hs : r.graph.slSide d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hsF hs).1
    · simp only [↓reduceIte]; exact (hsT hs).2
  -- the items of the closed tree of the leaf
  have hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true := by
    cases hf : r.graph.slFinal d
    · exact .inl rfl
    · exact .inr (hfs hf)
  obtain ⟨nm', Dt', _, _, e', st', ds', c', y', k', hSl, -⟩ := slAt_of_holds D hH hA hcase
  have hseg := SlAt.slSegU_leaf laws hcp hSl hfs
  have htu := Record.slTu_items hI h hseg
  -- the record after the move
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  obtain ⟨⟨mh, hmh⟩, ⟨mp, hmp⟩⟩ := Record.slHubS_prog r d
  obtain ⟨-, -, -, ⟨mLL, hmLL⟩⟩ := Record.sb_sLL_spec hI d
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRpL : ∃ more, r'.program = (r.sbParts d).sL.2 ++ more :=
    ⟨mLL ++ mh ++ mp ++ m₂, by
      rw [hm₂]; show (r.slProgram d) ++ m₂ = _; rw [hmp, hmh, hmLL]; simp⟩
  obtain ⟨⟨mI, hmI⟩, -, -⟩ := Record.sb_sL_spec hI d
  have hRpI : ∃ more, r'.program = (r.sbParts d).sI.2 ++ more := by
    obtain ⟨m, hm⟩ := hRpL; exact ⟨mI ++ m, by rw [hm, hmI]; simp⟩
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  -- the cuts
  obtain ⟨T₁', T₂', hlT', -, -, -⟩ := Record.slRf₂_cut ops hK hI hWE hI'.typed hI'.wordsNonempty hR₂
  have hR₂' : (r.slRf₂ ops d).1.Extends (r.slPreBox ops r' d) := by
    obtain ⟨n₂, hn₂⟩ := hR₂.exprs
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, (r.slCupExprs ops r' d).1 = r'.exprs ++ n₃ :=
      ⟨_, by simp only [Record.slCupExprs, slCupWrite, List.append_assoc]; rfl⟩
    exact ⟨hR₂.program, ⟨n₂ ++ n₃, by show (r.slCupExprs ops r' d).1 = _; rw [hn₃, hn₂, List.append_assoc]⟩⟩
  obtain ⟨T₁, T₂, hlT, hT₁, hT₂, -⟩ :=
    Record.slRf₂_cut ops hK hI hWE hWF.typed hI'.wordsNonempty hR₂'
  -- the pieces
  have hpcs : ∀ q ∈ r.sbIPieces d, q < (r.sbParts d).sI.2.length := by
    intro q hq
    have hlb : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
    have hF2 := pushAllPieces_forall₂ hI.backward _ hlb (ws' := (r.sbParts d).sI.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbIPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  have hpcsL : ∀ q ∈ r.sbLeftPieces d, q < (r.sbParts d).sL.2.length := by
    intro q hq
    obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
    have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
        x.1 < (r.sbParts d).sI.2.length := by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
      rw [e₁, List.length_append]; omega
    have hF2 := leftPieces_forall₂ _ hB₁ hbL (ws' := (r.sbParts d).sL.2) ⟨[], by rw [List.append_nil]; rfl⟩
    rw [Record.sbLeftPieces_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (List.forall₂_iff_get.mp hF2).2 i hi (by rw [← (List.forall₂_iff_get.mp hF2).1]; exact hi) |>.1
  have hsIsL : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [hmI]; simp
  have hsLR : (r.sbParts d).sL.2.length ≤ r'.program.length := by
    obtain ⟨m, hm⟩ := hRpL; rw [hm]; simp
  -- the strings
  have hside : sbItemsLen r'.program (r.sbSide2b d false) = sbItemsLen r'.program (stretchItemsOf (r.sbParts d).I) := by
    unfold Record.sbSide2b
    cases hsI : (r.sbParts d).sI.1 with
    | none =>
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      rw [List.length_eq_zero_iff.mp this]
    | some p =>
      simp only [sbItemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Record.sI_word_letters hI hRpI hsI
  obtain ⟨sFb, sFc, sFe, sRL, sRI⟩ := Record.slUncup_strings (d := d) hI hRpL
  exact
    { hW := hWE.W_lt
      hidx := hidx
      hdarts := hdarts
      hE := hE
      hkeys := hkeys
      hitems := hitems
      htu := htu
      hnV := Record.slV_length hseg htu
      hWF := hWF
      hl := hWL _
      hold := hOW _
      hWN := hI'.wordsNonempty
      hback := hI'.backward
      hslot := hslot
      htgt := htgt
      hc0 := Record.exprLegs_lt hlT'
      cut := ⟨T₁, T₂, hlT, hT₁, hT₂⟩
      hpn := fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := hpcs y hy; omega
        · have := hpcsL y hy; omega
      hFa := by rw [hIB]; exact hside
      hFb := sFb
      hFc := sFc
      hFe := by rw [hIB]; exact sFe
      hFf := by rw [hIB]; exact Record.sbIPieces_letters hI hRpI
      hreachL := sRL
      hreachI := sRI }

/-- **The cups of `W` absorbed keep the runs, at a record of the run**: the row from the record with the closed tree
of the leaf in the box to the record with the cups absorbed. -/
theorem slUncups_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (x : Input D) (r r' : Record) (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hfs : r.graph.slFinal d = true → r.graph.slSide d = true)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r')
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d)
    (hkeys : ((r.slPreBox ops r' d).trees.flatMap RTree.keys).Nodup)
    (hitems : ∀ f, f < (r.slPreBox ops r' d).faces.length →
      ∀ it ∈ Record.faceReading ((r.slPreBox ops r' d).faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops r' d)) ∨
        (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops r' d)))
    (hslot : SlotOK (r.slTreeRec ops r' d) (r.slTu₀ d))
    (htgt : (runTgt (Cat.plusProgram r'.program)
      (Record.nodeTagged Cat K (r.slPreBox ops r' d) (r.slCoarse ops scale d N).2.node) 0).length =
      mapTreeLen Cat r'.program (r.slTu₀ d)) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slTreeBoxed ops scale r' d N :: rs) ∧
      rs.getLastD (r.slTreeBoxed ops scale r' d N) = r.slUncupped ops scale r' d N :=
  Record.slUncups_links ops scale r r' d N (slUncupFacts_holds D Cat K Kt letters decs PM ops test scale hCat hNew
    hK htr hF hWL hOW laws hcp x r r' d N hH hA hfs hPG hFCG hop hH' hcov' hidx hdarts hE hkeys hitems hslot htgt)

end Holds

end SymPlGH.Paper.Section14Record
