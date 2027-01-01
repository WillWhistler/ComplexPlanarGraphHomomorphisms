module

public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBox
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubCount
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart

/-!
# The runs of the shaded doubled leaf, assembled (Lemma 14.9(b), Lemma 14.40)

The record after the shaded doubled leaf keeps the runs of the diagram (`SLRunsPlus`) along one row of records, read
at the dart `slDart d`, with the program and the expressions of the record `r'` after the move:

* the head of the row, from the record with the program of the normal forms to the record re-rooted with the
  expressions of `r'` and of the cups of the record before the box (`Record.slHead_links`);
* the rotations, cups and flip up to the record before the box (`Record.slPreBox`, the statement `SLPreBoxRow`);
* away from the final digon, the box of the closed tree of the leaf and the merge of `W` with it, up to the record
  after the merge (`Record.slPostMerge`, the statement `SLBoxMergeStage`), and the normal form of the hub up to `r'`
  (`Record.slPost_plusRunInvW`), from the facts of the steps of the normal form at the record after the merge (the
  statement `SLPostSteps`) and the keys of the trees after the merge;
* in the final digon, the box of the closed tree of the leaf, the two retirements and the box of the closed tree of
  the hub, up to `r'` (the statement `SLBoxFinalStage`).

Each statement is quantified over the records of the run where the move applies (`slRunsPlus_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Stages

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The row up to the record before the box**: at a record of the run where the shaded doubled leaf applies at the
dart `d` where it is read, from the record re-rooted with the expressions of the record `r'` after the move and of the
cups, the rotations, cups and flip lead to the record before the box (`Record.slPreBox`), each step keeping the runs
of the diagram. -/
def SLPreBoxRow : Prop :=
  Cat.FlatRename → Cat.FlatNew → K.DetachedLocal → Cat.TransColour → Cat.FlatCat → (∀ ws, Cat.WordsListed ws) →
  (∀ ws, Cat.OldWords ws) → ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    (r.graph.slFinal d = true → r.graph.slSide d = true) →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
      ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slRrE (r.slCupR ops r' d) d :: rs) ∧
        rs.getLastD (r.slRrE (r.slCupR ops r' d) d) = r.slPreBox ops r' d

/-- **The box of the closed tree of the leaf and the merge of `W` with it**, away from the final digon: from the
runs of the diagram at the record before the box to those at the record after the merge (`Record.slPostMerge`). -/
def SLBoxMergeStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = false →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    PlusRunInvW Cat K (r.slPreBox ops r' d) → PlusRunInvW Cat K (r.slPostMerge d ops scale N)

/-- **The steps of the normal form of the hub at the record after the merge**, away from the final digon: the steps
of the normal forms act on the entries of the faces other than `W` and on the entries of the merged face as the
steps of the hub alone, the nodes of the normal form of the hub occur nowhere above the program at its start
(`Record.AbsentAbove`), and the readings of the faces after the merge are made of pieces of the trees after the merge
(`PiecesOK`). -/
def SLPostSteps : Prop :=
  Cat.FlatCat → Cat.FlatReach → (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) → Cat.FlatRename →
  Cat.FlatNew → K.DetachedLocal →
  ∀ (x : Input D) (r r' : Record) (d N : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' → r.graph.slFinal d = false →
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
      (∀ i < r.faces.length, i ≠ Section14Record.faceOf r (r.graph.L d) →
        ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
          NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) =
            NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d))) ∧
      (∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
        (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
            (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
          NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
            (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)))) ∧
      Record.AbsentAbove (Cat := Cat) (K := K) (r.slPostX d ops scale N) (r.slPostFaces d ops scale N)
        (r.slHubS d).1.length ((r.slHubPre d).norm (r.slHubS d)).2.1.1.length ∧
      PiecesOK ((treesState (r.slPostTrees d) (r.slHubS d)).dropKeys (r.slHubStubKeys d)).cits
        (r.slPostFaces d ops scale N)

/-- **The final digon**: from the runs of the diagram at the record before the box to those at the record after the
move, through the box of the closed tree of the leaf, its retirement into `W`, the box of the closed tree of the hub
and its retirement. -/
def SLBoxFinalStage : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → PlusRunInvW Cat K (r.slPreBox ops r' d) → PlusRunInvW Cat K r'

end Stages

section Assembly

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The record after the shaded doubled leaf keeps the runs of the diagram** (Lemma 14.9(b), Lemma 14.23), for a
move of the run, a catalogue with flat renamings, transported colours, and listed old words, from the row up to the record before the
box, the box and the merge away from the final digon with the steps of the normal form of the hub, and the final
digon. -/
theorem slRunsPlus_of (hM : MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hF : Cat.FlatCat) (hFR : Cat.FlatReach) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hRow : SLPreBoxRow D Cat K Kt letters decs PM ops test scale)
    (hBM : SLBoxMergeStage D Cat K Kt letters decs PM ops test scale)
    (hSteps : SLPostSteps D Cat K Kt letters decs PM ops test scale)
    (hFin : SLBoxFinalStage D Cat K Kt letters decs PM ops test scale) :
    SLRunsPlus D Cat K Kt letters decs PM ops test scale := by
  intro x r d hH hA hPG hR hNS hFCG r' hop hcov'
  have hM' := hM x r d hH hA
  rw [hop] at hM'
  have hH' := hM'.1
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨ha', hfeq, -, hfs⟩ := sl_applies_slDart hde hu hA
  set d' := r.graph.slDart d with hd'
  have hop' : shadedLeafOpAt ops test scale r d' = some r' := hop
  have h : SLShape r d' := slShape_of_denotes hde hu hI ha'
  have hcnt := sl_hub_counts hde hu ha'
  -- the head of the row
  obtain ⟨⟨more, hmore, -⟩, ⟨new, hnew, -⟩⟩ := shadedLeafOp_grows ops test scale hop'
  have hRp : ∃ more, (r.slCupR ops r' d').program = r.slProgram d' ++ more := ⟨more, hmore⟩
  have hRe : ∃ new, (r.slCupR ops r' d').exprs = r.exprs ++ new := by
    show ∃ new', (r.slCupExprs ops r' d').1 = r.exprs ++ new'
    simp only [Record.slCupExprs, slCupWrite, hnew, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨hch, -, -⟩ := Record.slHead_links (Cat := Cat) hI h hCat hNew hK htr (Record.slGrow_growInv hK hI hon d')
    hPG hFCG hRp hRe hI'.backward (lt_of_le_of_lt (Nat.zero_le _) (sl_W_lt hde hu ha'))
  have hhead := plusRunInvW_of_links (rs := [r.slR (r.slCupR ops r' d'), r.slRr (r.slCupR ops r' d') d',
    r.slRrE (r.slCupR ops r' d') d']) hPG.runs hch
  simp only [List.getLastD_cons, List.getLastD_nil] at hhead
  -- the row up to the record before the box
  obtain ⟨rs, hrs, hlast⟩ := hRow hCat hNew hK htr hF hWL hOW x r r' d' hH ha' hfs hPG hFCG hop' hH' hcov'
  have hpre := plusRunInvW_of_links hhead hrs
  rw [hlast] at hpre
  cases hfin : r.graph.slFinal d' with
  | true => exact hFin x r r' d' hH ha' hPG hR hNS hFCG hop' hH' hcov' hfin (hfs hfin) hpre
  | false =>
    obtain ⟨N, hN, hprog, -, -, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop' hfin
    have hpost := hBM x r r' d' N hH ha' hPG hR hNS hFCG hop' hH' hcov' hfin hN hpre
    obtain ⟨hstepO, hstepM, hab, hpc⟩ := hSteps hF hFR hWL hOW hCat hNew hK x r r' d' N hH ha' hPG hFCG hop' hH' hcov' hfin hN
    have hFS := slFaceShape_of_denotes hde hu hI ha' hfin
    obtain ⟨hnd, hlt⟩ := Record.slPostTrees_keys hI h hcnt
    have hi : r.slIh d' < r.vertexTrees.length := by
      unfold Record.slIh; split
      · exact h.ix_lt
      · exact h.iy_lt
    have hk : r.slIl d' < r.vertexTrees.length := by
      unfold Record.slIl; split
      · exact h.iy_lt
      · exact h.ix_lt
    have hne : r.slIh d' ≠ r.slIl d' := by
      unfold Record.slIh Record.slIl; split
      · exact h.ix_ne
      · exact h.ix_ne.symm
    have hnd' : ((r'.trees.flatMap RTree.crossT).map Prod.fst).Nodup :=
      (List.nodup_append.mp ((keys_perm_flat _).nodup_iff.mp hI'.keysNodup)).1
    have hRB : Backward (r.slCl ops scale d' N).1.program := hprog ▸ hI'.backward
    have hIB := Record.slPost_stepInvB ops scale hI h hcnt hRB hab (Record.slReading₀_keys hI h hFS)
    exact Record.slPost_plusRunInvW ops test scale hop' hfin hN hstepO hstepM hi hk hne hnd hlt
      (Record.slHub_stub_lt hI h hcnt) hnd' hF (slCl_prog_hub ops scale r d' N) le_rfl hab hIB le_rfl hpc
      hpost

end Assembly

end SymPlGH.Paper.Section14Record
