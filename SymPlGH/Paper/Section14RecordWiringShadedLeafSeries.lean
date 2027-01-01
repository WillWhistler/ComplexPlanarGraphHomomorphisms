module

public import SymPlGH.Paper.Section14RecordWiringSeries
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordWiringShadedLeafHead
public import SymPlGH.Paper.Section14RecordWiringShadedLeafMerge

/-!
# The shaded doubled leaf acts on the runs in series (Lemma 14.39 (b), (d), proof of Lemma 14.23)

At a record of the run where the shaded doubled leaf applies, the record after the move is reached by one step of the
wiring record (`shadedLeafOp_moveSpecSeries_of`): the move writes its program after that of the record, keeps the
runs of the diagram at both ends (Lemma 14.23), and the old nodes occur after it only where they occurred before it
(the statement `SLOldOccs`); so it acts on the runs in series below the length of the program of the record
(`Record.RunSeriesBelow.of_occ`). The occurrences go back along the row of the move (`slOldOccs_of`): the head of the
row (`Record.slHead_oldOccs`), the row up to the record before the box (`SLPreBoxOccs`), the box (`SLBoxOccs`), and away
from the final digon the merge and the normal form of the hub (`slBoxPost_oldOccs`), in the final digon the box of the
leaf, the retirements and the box of the hub (`SLBoxFinalOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The old nodes occur after the shaded doubled leaf only where they occurred before it**: at a record of the run
where the move applies, every occurrence of a node of its program in the record after the move has an occurrence of
the same letter in the record. -/
def SLOldOccs : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape → ExprsTgtShape r.exprs →
      r.RotSides → ∀ r', shadedLeafOp ops test scale r d = some r' →
        Record.OldOccs Cat K r.program.length r r'

/-- **The old occurrences along the row up to the record before the box**, at a record of the run where the shaded
doubled leaf applies at the dart where it is read. -/
def SLPreBoxOccs : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r →
    Applies r .shadedLeaf d → (r.graph.slFinal d = true → r.graph.slSide d = true) →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' → ∀ n ≤ r.program.length,
      Record.OldOccs Cat K n (r.slRrE (r.slCupR ops r' d) d) (r.slPreBox ops r' d)

/-- **The old occurrences through the box of the closed tree of the leaf**, from the record before the box to the
record after it. -/
def SLBoxOccs : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    (r.graph.slFinal d = true → r.graph.slSide d = true) →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    PlusRunInvW Cat K (r.slPreBox ops r' d) → ∀ n ≤ r.program.length,
      Record.OldOccs Cat K n (r.slPreBox ops r' d) (r.slBoxRec ops scale r' d N)

/-- **The old occurrences in the final digon**, from the record before the box to the record after the move. -/
def SLBoxFinalOccs : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true → r.graph.slSide d = true → PlusRunInvW Cat K (r.slPreBox ops r' d) →
    ∀ n ≤ r.program.length, Record.OldOccs Cat K n (r.slPreBox ops r' d) r'

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The shaded doubled leaf writes its program after that of the record.** -/
theorem shadedLeafOp_prefix {r r' : Record} {d : ℕ} (hI : RunInv K r)
    (hop : shadedLeafOp ops test scale r d = some r') : r.program <+: r'.program := by
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  obtain ⟨m, hm⟩ := Record.slProgram_extends hI (r.graph.slDart d)
  exact ⟨m ++ more, by rw [hmore, hm, List.append_assoc]⟩

/-- **The old nodes occur after the shaded doubled leaf only where they occurred before it** (proof of Lemma 14.23),
from the stages of the row (see the head of the file). -/
theorem slOldOccs_of (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hP : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hF : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRow : SLPreBoxRow D Cat K Kt letters decs PM ops test scale)
    (hPreO : SLPreBoxOccs D Cat K Kt letters decs PM ops test scale)
    (hBoxO : SLBoxOccs D Cat K Kt letters decs PM ops test scale)
    (hBox : SLBoxStage D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLBoxedMergeFactsNonfinal D Cat K Kt letters decs PM ops test scale)
    (hSteps : SLPostSteps D Cat K Kt letters decs PM ops test scale)
    (hFinO : SLBoxFinalOccs D Cat K Kt letters decs PM ops test scale) :
    SLOldOccs D Cat K Kt letters decs PM ops test scale := by
  intro x r d hH hA hI hT hRS r' hop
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
  -- the row up to the record before the box
  obtain ⟨rs, hrs, hlast⟩ := hRow hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov'
  have hpre := plusRunInvW_of_links hhead hrs
  rw [hlast] at hpre
  have hO₂ := hPreO hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov' r.program.length le_rfl
  have hO₁₂ := hO₁.trans hO₂
  cases hfin : r.graph.slFinal d' with
  | true =>
    exact hO₁₂.trans (hFinO x r r' d' hH ha' hPG hI.2.2.1 hI.2.2.2 hFCG hop' hH' hcov' hfin (hfs hfin) hpre
      r.program.length le_rfl)
  | false =>
    obtain ⟨N, hN, -, -, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hfin
    have hO₃ := hBoxO x r r' d' N hH ha' hfs hPG hI.2.2.1 hI.2.2.2 hFCG hop' hH' hcov' hN hpre r.program.length le_rfl
    have hO₄ := slBoxPost_oldOccs hCat hNew hK htr hF hFR hWL hOW hBox hFacts hSteps x r r' d' N hH ha' hPG
      hI.2.2.1 hI.2.2.2 hFCG hop' hH' hcov' hfin hN hpre r.program.length le_rfl
    exact (hO₁₂.trans hO₃).trans hO₄

/-- **The shaded doubled leaf is one step of the wiring record** (Lemma 14.39 (b), (d)), for a move of the run keeping
the invariant of the expansion, from the occurrences of the old nodes. -/
theorem shadedLeafOp_moveSpecSeries_of (hFC : Cat.FlatCat)
    (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hP : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hO : SLOldOccs D Cat K Kt letters decs PM ops test scale) :
    MoveSpecSeries Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH hA hI hT hR r' hop
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hI₀ := hH.1
  have hI' := hM'.1.1
  have hP' := hP x r d hH hA hI hT hR r' hop
  have hpre := shadedLeafOp_prefix hI₀ hop
  exact Record.RunRow.of_step ⟨hpre, Record.RunSeriesBelow.of_occ hFC hI₀.backward hI'.backward le_rfl hpre
    hI.1.runs hP'.1.runs (Record.occLetters_of hI₀.keysNodup hI₀.treesBelow)
    (Record.occLetters_of hI'.keysNodup hI'.treesBelow) (hO x r d hH hA hI hT hR r' hop)⟩

end Move

end SymPlGH.Paper.Section14Record
