module

public import SymPlGH.Paper.Section14RecordWiringNodesItems
public import SymPlGH.Paper.Section14RecordWiringSeriesContractionMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShapeView
public import SymPlGH.Paper.Section14RecordMoveM2SubdivCrossings
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormStepInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormSegs
public import SymPlGH.Paper.Section14RecordMoveM2FacesY
public import SymPlGH.Paper.Section14RecordMoveM2FacesStCases

/-!
# The contraction writes every node for consecutive items (Lemma 14.39 (b) for Lemma 14.8)

The contraction at a record `r` of the run writes, in order:
* the dual of the string of the items read first in the white face around `z`, one concatenation per item
  (`m2RotStage`): an interval of the reading of that face in `r`, read as its dual;
* the string `Y` of the pieces of the moved interval (`writePieces`): an interval of the reading of the white face of
  the view of the rotated record `V`, where the moved items stand together;
* in the normal form, the merging of the crossing by `Y` with the crossing at the root of the tree of `x`, or its
  absorption into the readout leaf there: the near sides of the two crossings, or the near side of `Y`, the readout
  leaf and the far side of `Y`, which stand together in the record `rs` of the subdivision;
* for the closing, the dual of `Y`, written for the near side of `Y` in `rs`.
The records `V` and `rs` keep the runs of the diagram and are reached from `r` by a row of steps of the wiring record
(`m2Op_nodes_of_state`). At the matrix of the datum this holds for the contraction of the run (`concrete_m2Nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Record SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The program of the normal form -/

theorem m2Raw_norm_program {tx tx' : RTree} (hx : tx.VertexNormal) (hx' : tx'.VertexNormal) (K₀ Y : ℕ)
    (s : WordProgram × ℕ) : ((m2Raw K₀ Y tx tx').norm s).2.1 = (RTree.crossOn K₀ Y false tx s).2.1 := by
  simp [m2Raw, RTree.norm, RForest.norm, RTree.norm_of_vertexNormal hx, RTree.norm_of_vertexNormal hx']

theorem m2Pair_norm_program {tx tx' : RTree} (hx : tx.VertexNormal) (hx' : tx'.VertexNormal)
    (s : WordProgram × ℕ) : ((RTree.equality (.cons tx (.cons tx' .nil))).norm s).2.1 = s := by
  simp [RTree.norm, RForest.norm, RTree.norm_of_vertexNormal hx, RTree.norm_of_vertexNormal hx']

mutual
theorem RTree.nodesBelow_of (b : ℕ) : ∀ t : RTree, (∀ c ∈ t.crossT, c.2.1 < b) →
    (∀ c ∈ t.readoutsKND, c.2.1 < b) → t.NodesBelow b
  | .equality cs, h₁, h₂ => RForest.nodesBelow_of b cs h₁ h₂
  | .crossing k p i c, h₁, h₂ => ⟨h₁ (k, p, i) (by simp [RTree.crossT]),
      RTree.nodesBelow_of b c (fun x hx => h₁ x (by simp [RTree.crossT, hx])) h₂⟩
  | .readout k k' p e, _, h₂ => h₂ (k, p, e) (by simp [RTree.readoutsKND])
  | .corner _, _, _ => trivial

theorem RForest.nodesBelow_of (b : ℕ) : ∀ cs : RForest, (∀ c ∈ cs.crossT, c.2.1 < b) →
    (∀ c ∈ cs.readoutsKND, c.2.1 < b) → cs.NodesBelow b
  | .nil, _, _ => trivial
  | .cons t rest, h₁, h₂ =>
    ⟨RTree.nodesBelow_of b t (fun x hx => h₁ x (by simp [RForest.crossT, hx]))
        (fun x hx => h₂ x (by simp [RForest.readoutsKND, hx])),
      RForest.nodesBelow_of b rest (fun x hx => h₁ x (by simp [RForest.crossT, hx]))
        (fun x hx => h₂ x (by simp [RForest.readoutsKND, hx]))⟩
end

/-! ## The items of the rotation -/

theorem m2RotStage_program {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) :
    (m2RotStage ops r d).program =
      if r.m2Wrap d then (pushAll r.program (wlpDualPairs (r.m2RotItems d))).2 else r.program := by
  unfold m2RotStage
  split_ifs
  · rw [rotFace_program]; rfl
  · rfl

/-- **The items read first in the white face are an interval of its reading**, the face being one of the record. -/
theorem m2RotItems_consecutive (r : Record) (d : ℕ) (hw : r.m2RotItems d ≠ []) {L : List (ℕ × Bool)}
    (hL : L <:+: wlpDualPairs (r.m2RotItems d)) : r.ItemsConsecutive L := by
  have hdual := infix_wlpDualPairs hL
  set f := r.m2White d with hf
  set k := (r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))
  have hpre : ((f.2.1.drop k).reverse.flatten) <+: Record.faceReading f := by
    unfold Record.faceReading
    conv_rhs => rw [← List.take_append_drop k f.2.1]
    rw [List.reverse_append, List.flatten_append]
    exact List.prefix_append _ _
  have hmem : f ∈ r.faces := by
    by_cases hi : r.m2WhiteIdx d < r.faces.length
    · rw [hf]; unfold Record.m2White; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    · exfalso; apply hw
      unfold Record.m2RotItems Record.m2White
      rw [List.getD_eq_default _ _ (by omega)]
      simp
  exact Record.itemsConsecutive_of_infix hmem hpre.isInfix (.inr hdual)

/-- The items of `z` and the first items of `rc` stand together in a reading `… Lb, z, rc …` read backwards. -/
theorem infix_reading_moved {α : Type} (Fn : ℕ → List α) (A B : List ℕ) (rc z Lb n : ℕ) :
    Fn z ++ (Fn rc).take n <:+: (A ++ rc :: z :: Lb :: B).reverse.flatMap Fn := by
  rw [show (A ++ rc :: z :: Lb :: B).reverse = B.reverse ++ (Lb :: z :: rc :: A.reverse) by simp]
  rw [List.flatMap_append]
  simp only [List.flatMap_cons]
  refine ⟨B.reverse.flatMap Fn ++ Fn Lb, (Fn rc).drop n ++ A.reverse.flatMap Fn, ?_⟩
  conv_rhs => rw [← List.take_append_drop n (Fn rc)]
  simp only [List.append_assoc]

/-! ## The contraction -/

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction writes every node for consecutive items** (Lemma 14.39 (b) for Lemma 14.8) at a record of a
clean state of the run where it applies, through the view of the rotated record and the record of the
subdivision. -/
theorem m2Op_nodes_of_state
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops) (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hrun : RunInv K r) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hfs : r.FormsSound K Kt)
    (hA : Applies r .contraction d) (hP : PlusInv Cat K r) (hcv : FaceCover Cat K r) (hT : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (r' : Record) (hop : m2Op ops r d = some r') :
    Record.NodesConsecutive Cat K r r' := by
  -- the records of the contraction, as for `m2Op_oldOccBack_of_state`
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, -, -, -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  set V := r.m2RotView ops d with hV
  obtain ⟨-, hVv, hVs, -, ⟨moreV, hVm⟩, hVst, -, -, hwy, hdd, -, -⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htxv, htx'v, -⟩ := m2RotView_parts ops facts
  obtain ⟨hfsf, -, hp₁, -⟩ := m2Subdiv_fields hs hcore
  have hNV : r.program.length ≤ V.program.length := by rw [hVm, List.length_append]; omega
  have hNs : r.program.length ≤ rs.program.length := by
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
    rw [hm, List.length_append]; omega
  -- the old occurrences, as for `m2Op_oldOccBack_of_state`
  have hA₁ := m2RotView_oldOccBack Cat Kt K letters decs PM ops hrot hdim PL MC hbank facts hCat hNew hK hWL hOW hcv hP
  have hB : Record.OldOccBack Cat K r.program.length V rs := by
    by_cases hps : intervalPieces (V.m2Fz d) = []
    · exact m2RotView_oldOccBack_bare ops facts hC₀ hK hCat hNew hVc.1 hP₁ hs hps hNV
    · exact m2RotView_oldOccBack_pieces ops facts hC₀ hK hF hCat hNew (hWL _) (hOW _) hcore hC₂ hP₁.covered hVc.1
        hVc.2 hcv₁ hs hps hNV
  -- the trees and keys of `V` and `rs`
  have hVrt : V.rtrees = r.rtrees := by unfold Record.rtrees; rw [hVv, hVs]
  have hndV : (V.rtrees.flatMap RTree.keys).Nodup := by rw [hVrt]; exact hrun.keysNodup
  have hAg := m2RotStage_agree ops r d
  have hVtr : V.trees = (m2RotStage ops r d).trees := by
    unfold Record.trees; rw [hVv, hVs, hAg.vertexTrees, hAg.stretches]
  have hBV : Backward V.program := by rw [hVst]; exact hC₀.backward
  have hOLr : Record.OccLetters Cat K r := Record.occLetters_of hrun.keysNodup hrun.treesBelow
  have hOLV : Record.OccLetters Cat K V := Record.occLetters_of hndV fun t ht => by
    rw [hVst]; exact hC₀.treesBelow t (hVtr ▸ ht)
  have hI := m2Norm_stepInv ops facts hF hCat hNew hK hs hcore hPs hC₂
  have hndS : (rs.rtrees.flatMap RTree.keys).Nodup := m2Subdiv_keysNodup ops facts hs
  obtain ⟨moreW, hWm⟩ := hI.pre
  have hwsS : (V.m2Wy d).1.length ≤ rs.program.length := by
    rw [hWm]; show (V.m2Wy d).1.length ≤ ((V.m2Wy d).1 ++ moreW).length; simp
  have hOLs : Record.OccLetters Cat K rs := Record.occLetters_of hndS fun t ht =>
    RTree.nodesBelow_of _ t
      (fun c hc => lt_of_lt_of_le (hI.crossLt c (List.mem_flatMap.2 ⟨t, ht, hc⟩)).2 hwsS)
      (fun c hc => lt_of_lt_of_le (hI.readLt c (List.mem_flatMap.2 ⟨t, ht, hc⟩)).2 hwsS)
  have hBs : Backward rs.program := by rw [← hp₁]; exact hC₂.backward
  have hpreV : r.program <+: V.program := ⟨moreV, hVm.symm⟩
  have hpreS : r.program <+: rs.program := by
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs; exact hpreV.trans ⟨more, hm.symm⟩
  have hrowV : Record.RunRow Cat K r V := Record.RunRow.of_step ⟨hpreV,
    Record.RunSeriesBelow.of_occ hF hrun.backward hBV le_rfl hpreV hP.runs hP₁.runs hOLr hOLV
      (hA₁.oldOccs hP₁.runs hNV)⟩
  have hrowS : Record.RunRow Cat K r rs := Record.RunRow.of_step ⟨hpreS,
    Record.RunSeriesBelow.of_occ hF hrun.backward hBs le_rfl hpreS hP.runs hPs.runs hOLr hOLs
      ((hA₁.trans hB).oldOccs hPs.runs hNs)⟩
  -- the program of `r'`
  set Y := (V.m2Wy d).2 with hY
  set dead := (m2RotStage ops r d).m2Dead d with hdead
  have hYeq : ((m2RotStage ops r d).m2Wy d).2 = Y := by rw [← hwy]
  have hr'p : r'.program = if dead then rs.program ++ [.dual Y] else rs.program := by
    rw [← hop', hYeq]; unfold m2CloseStage; split_ifs <;> simp [hp₁]
  have hpreS' : rs.program <+: r'.program := by
    rw [hr'p]; split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  have hpreV' : V.program <+: r'.program := by
    obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
    exact (show V.program <+: rs.program from ⟨more, hm.symm⟩).trans hpreS'
  -- the property of the nodes
  set Pr : List (ℕ × Bool) → Prop := fun L => ∃ s ∈ r :: ([V, rs] ++ [r']), s.ItemsConsecutive L with hPr
  have hPr_r : ∀ L, r.ItemsConsecutive L → Pr L := fun L h => ⟨r, by simp, h⟩
  have hPr_V : ∀ L, V.ItemsConsecutive L → Pr L := fun L h => ⟨V, by simp, h⟩
  have hPr_s : ∀ L, rs.ItemsConsecutive L → Pr L := fun L h => ⟨rs, by simp, h⟩
  -- (1) the rotation
  have h₁ : NodesFrom V.program r.program.length r.program.length V.program.length Pr := by
    rw [hVst, m2RotStage_program]
    split_ifs with hw
    · have hne : r.m2RotItems d ≠ [] := by
        unfold Record.m2Wrap at hw; simp only [decide_eq_true_eq] at hw; exact hw.2.2.2
      exact (pushAll_nodes r.program le_rfl _).2.mono fun L hL => hPr_r L (m2RotItems_consecutive r d hne hL)
    · exact NodesFrom.empty le_rfl
  -- the white face of `V` and the moved items
  obtain ⟨fa, fW, A, B, F⟩ := m2RotView_slotFacts ops facts hC₀ hK
  have hmovedV : intervalItems (V.m2Fz d) <:+: Record.faceReading (V.faces[fW]'F.hfW) := by
    rw [F.readW, ← F.movedW]; exact infix_reading_moved _ A B _ _ _ _
  have hpsV : (intervalItems (V.m2Fz d)).map V.wlpItemPair = intervalPieces (V.m2Fz d) :=
    Record.intervalPieces_wlpItemPair hndV fun g hg => m2Fz_mem_rtrees hg
  -- (2) the string of the pieces
  have hW₀ : V.program <+: (V.m2Wy d).1 := by
    obtain ⟨more, hm⟩ := m2Write_grow V.program (intervalPieces (V.m2Fz d)); exact ⟨more, hm.symm⟩
  have h₂ : NodesFrom (V.m2Wy d).1 r.program.length V.program.length (V.m2Wy d).1.length Pr :=
    ((m2Write_nodes V.program hNV (intervalPieces (V.m2Fz d))).of_le le_rfl).mono fun L hL =>
      hPr_V L (Record.itemsConsecutive_of_infix (List.getElem_mem F.hfW) hmovedV (.inl (by rw [hpsV]; exact hL)))
  -- the near side of `Y` in the record of the subdivision
  have hface : ∀ (hps : intervalPieces (V.m2Fz d) ≠ []), ∃ f ∈ rs.faces, ∃ its ∈ f.2.1,
      (⟨2 * V.keyBound, some false, Y⟩ : RItem) ∈ its ∧ its <:+: Record.faceReading f := by
    intro hps
    refine ⟨V.m2SubFace d (V.faces[fa]'F.hfa), by rw [hfsf]; exact List.mem_map_of_mem (List.getElem_mem F.hfa),
      V.m2SubE d (V.faces[fa]'F.hfa) (V.m2Ra d), ?_, ?_, ?_⟩
    · unfold Record.m2SubFace
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨F.raIn, F.raKeep⟩)
    · unfold Record.m2SubE Record.m2RawE
      rw [if_neg hps]
      unfold m2Entry
      simp [hY]
    · exact infix_faceReading_of_mem (by
        unfold Record.m2SubFace
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨F.raIn, F.raKeep⟩))
  have htreeS : ∀ (hps : intervalPieces (V.m2Fz d) ≠ []),
      m2Raw (2 * V.keyBound) Y (V.m2Tx d) (V.m2Tx' d) ∈ rs.rtrees := by
    intro hps
    have e := (m2Subdiv_trees_core hs hcore).1
    rw [show rs.rtrees = rs.trees from rfl, e]
    unfold m2Merge; rw [if_neg hps]; exact List.mem_cons_self
  have hK₀head : ∀ (hps : intervalPieces (V.m2Fz d) ≠ []),
      ((rs.rtrees.map (RTree.invOf (2 * V.keyBound))).reduceOption).headD false = false := fun hps =>
    Record.passHead_of_mem hndS (htreeS hps) (by simp [m2Raw, RTree.crossingsKI, RForest.crossingsKI])
  have hvx : (V.m2Tx d).VertexNormal := by rw [htxv]; exact R₀.m2Tx_vnormal hu hrun.toCore
  have hvx' : (V.m2Tx' d).VertexNormal := by rw [htx'v]; exact R₀.m2Tx'_vnormal hu hrun.toCore
  have hrsp : rs.program = (V.m2Nf d).2.1.1 := m2Subdiv_program hs
  -- (3) the normal form
  have h₃ : NodesFrom rs.program r.program.length (V.m2Wy d).1.length rs.program.length Pr := by
    by_cases hps : intervalPieces (V.m2Fz d) = []
    · have e : rs.program = (V.m2Wy d).1 := by
        rw [hrsp]; unfold Record.m2Nf m2Merge; rw [if_pos hps, m2Pair_norm_program hvx hvx']
      rw [e]; exact NodesFrom.empty le_rfl
    · have e : rs.program = (RTree.crossOn (2 * V.keyBound) Y false (V.m2Tx d)
          ((V.m2Wy d).1, 2 * V.keyBound + 1)).2.1.1 := by
        rw [hrsp]; unfold Record.m2Nf m2Merge; rw [if_neg hps, m2Raw_norm_program hvx hvx']
      have hNW : r.program.length ≤ (V.m2Wy d).1.length := le_trans hNV hW₀.length_le
      obtain ⟨f, hf, its, hits, hY₀, hinf⟩ := hface hps
      rw [e]
      rcases htx : r.m2Tx d with ⟨_ | ⟨t, rest⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, dd⟩ | c
      · rw [htxv, htx]; exact NodesFrom.empty le_rfl
      · rw [htxv, htx]; exact NodesFrom.empty le_rfl
      · rw [htxv, htx]
        simp only [RTree.crossOn]
        have hseg := m2_mergeSegs ops facts hs hps htx f hf its hits
        have hg := mergeSegs_near hseg hY₀
        have hk₂ : ((rs.rtrees.map (RTree.invOf k₂)).reduceOption).headD false = inv₂ :=
          Record.passHead_of_mem hndS (htreeS hps) (by
            rw [htxv, htx]; simp [m2Raw, RTree.crossingsKI, RForest.crossingsKI])
        have e₁ : rs.wlpItemPair ⟨2 * V.keyBound, some false, Y⟩ = (Y, true) := Record.wlpItemPair_near (hK₀head hps)
        refine (mergeNodes_nodes _ hNW Y p₂ inv₂).mono fun L hL => hPr_s L
          (Record.itemsConsecutive_of_infix hf (hg.trans hinf) (.inr ?_))
        show wlpDualPairs L <:+: List.map rs.wlpItemPair [⟨2 * V.keyBound, some false, Y⟩, ⟨k₂, some false, p₂⟩]
        rw [List.map_cons, List.map_cons, List.map_nil, e₁, Record.wlpItemPair_near hk₂]
        exact hL
      · rw [htxv, htx]
        simp only [RTree.crossOn]
        have hseg := m2_absorbSegs ops facts hs hps htx f hf its hits
        have hg := absorbSegs_near hseg hY₀
        have e₁ : rs.wlpItemPair ⟨2 * V.keyBound, some false, Y⟩ = (Y, true) := Record.wlpItemPair_near (hK₀head hps)
        have e₂ : rs.wlpItemPair ⟨2 * V.keyBound, some true, Y⟩ = (Y, false) := Record.wlpItemPair_far (hK₀head hps)
        refine (absorbNodes_nodes _ hNW Y z).mono fun L hL => hPr_s L
          (Record.itemsConsecutive_of_infix hf (hg.trans hinf) (.inl ?_))
        show L <:+: List.map rs.wlpItemPair [⟨2 * V.keyBound, some false, Y⟩, ⟨kr, none, z⟩, ⟨2 * V.keyBound, some true, Y⟩]
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, e₁, e₂, Record.wlpItemPair_read]
        exact hL
      · rw [htxv, htx]; exact NodesFrom.empty le_rfl
  -- (4) the closing
  have h₄ : NodesFrom r'.program r.program.length rs.program.length r'.program.length Pr := by
    rw [hr'p]
    split_ifs with hd
    · have hps : intervalPieces (V.m2Fz d) ≠ [] := by
        intro hps
        have : V.m2Dead d = true := by rw [hdd]; exact hd
        unfold Record.m2Dead Record.m2Pn at this
        rw [hps] at this
        simp [pieceNodes] at this
      obtain ⟨f, hf, its, hits, hY₀, hinf⟩ := hface hps
      intro q h₁ h₂ _
      have hq : q = rs.program.length := by simp at h₂; omega
      subst hq
      refine ⟨[(Y, true)], .inr ⟨Y, [(Y, false)], wGetD_append _ [] _, .atom Y, by simp [wlpDualPairs]⟩,
        hPr_s _ (Record.itemsConsecutive_of_infix hf (((List.singleton_infix_iff _ _).2 hY₀).trans hinf) (.inl ?_))⟩
      have e₁ : rs.wlpItemPair ⟨2 * V.keyBound, some false, Y⟩ = (Y, true) := Record.wlpItemPair_near (hK₀head hps)
      show [(Y, true)] <:+: List.map rs.wlpItemPair [⟨2 * V.keyBound, some false, Y⟩]
      rw [List.map_cons, List.map_nil, e₁]
    · exact NodesFrom.empty le_rfl
  -- all together
  have hall : NodesFrom r'.program r.program.length r.program.length r'.program.length Pr :=
    ((((h₁.of_prefix hpreV' le_rfl).append (h₂.of_prefix ((show (V.m2Wy d).1 <+: rs.program from ⟨moreW, hWm.symm⟩).trans
      hpreS') le_rfl)).append (h₃.of_prefix hpreS' le_rfl)).append h₄)
  refine ⟨hpreS.trans hpreS', [V, rs], ?_, fun q hq hq' hcd => ?_⟩
  swap
  · obtain ⟨L, hU, s, hs, hc⟩ := hall q hq hq' hcd
    exact .inl ⟨L, hU, .inl ⟨s, hs, .inl hc⟩⟩
  intro s hs'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl
  · exact ⟨hP₁.runs, hrowV, hpreV'⟩
  · exact ⟨hPs.runs, hrowS, hpreS'⟩

/-- **The contraction writes every node for consecutive items** (Lemma 14.39 (b)), for a move of the run. -/
theorem m2Op_moveSpecNodes_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops) (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) :
    MoveSpecNodes Cat K D Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA hI hT hrs r' hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  exact m2Op_nodes_of_state Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL hOW
    hView hRot hRotC hSub st r nm d hrun hden hu hcl hon hfs hA hI.1 hI.2.1 hT hrs r' hop

end Move

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The contraction at the matrix of the datum writes every node for consecutive items** (Lemma 14.39 (b) for
Lemma 14.8). -/
theorem concrete_m2Nodes (W : RouteWireSystem X) :
    MoveSpecNodes (concreteCat X) (recordKit X r) D (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) .contraction (m2Op (concreteFormOps X r)) :=
  m2Op_moveSpecNodes_of D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) (concreteFormOps X r) (concreteFormOps_rotInv X r)
    (kitLaws W (routeBlocks X)) (recordKit_dim X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    (recordKit_bank_letters X r) (concreteCat_rotCovered' X r)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r)
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (m2ViewAgree _ _ _ _ _ _)
    (m2RotPlus_of _ _ _ _ _ _ _ (m2RotRuns_holds _ _ _ _ _ _ _) (concrete_m2RotForms (X := X) (r := r)))
    (m2RotCover_holds _ _ _ _ _ _ _) (m2SubdivPlus_holds _ _ _ _ _ _ _)

end Route

end SymPlGH.Paper.Section14Record
