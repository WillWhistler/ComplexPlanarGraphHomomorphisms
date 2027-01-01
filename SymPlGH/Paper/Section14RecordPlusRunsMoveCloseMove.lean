module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormView
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseCover

/-!
# The closing against the crossing `K₀` keeps the invariant of the expansion (Lemma 14.8)

At a record of the run where the contraction applies with a leg that ends nowhere, the record after the closing keeps
the invariant of the expansion (`PlusInv`): the runs by the transfer of the runs (`Record.CloseHyp.plusRunInvW`),
the nodes covered (`m2CloseStage_covered`) and the runs of the stored forms (`Record.CloseHyp.formsRun_of_map`), the
old content having the shape of the closing (`Record.CloseHyp.shape_of_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The string of the nodes of the pieces** after the contraction is the string of the pieces, for a record with a
backward program and pieces on it. -/
theorem m2Pn_word_of {v r' : Record} {d : ℕ} (hB : Backward v.program)
    (hb : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length) (h : m2Core v d = some r') :
    (v.m2Pn d).flatMap r'.program.word = piecesWord v.program (intervalPieces (v.m2Fz d)) := by
  have hw := pieceNodes_word hB (intervalPieces (v.m2Fz d)) hb
  obtain ⟨more, hm⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
    ((v.m2Wy d).1, 2 * v.keyBound + 1)
  have hprog : r'.program = (v.m2Wy d).1 ++ more := by rw [m2Core_program_eq h]; exact hm
  have hlen := length_pieceNodes v.program (intervalPieces (v.m2Fz d))
  unfold piecesWord Record.m2Pn
  have key : ∀ (ns : List ℕ) (ps : List (ℕ × Bool)), ns.length = ps.length →
      (∀ y ∈ ns.zip ps, y.1 < (v.m2Wy d).1.length ∧ (v.m2Wy d).1.word y.1 = pieceWord v.program y.2) →
      ns.flatMap r'.program.word = ps.flatMap (pieceWord v.program) := by
    intro ns
    induction ns with
    | nil => intro ps hl _; cases ps with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons n ns ih =>
      intro ps hl hy
      cases ps with
      | nil => simp at hl
      | cons x ps =>
        simp only [List.flatMap_cons]
        have h₀ := hy (n, x) List.mem_cons_self
        rw [hprog, WordProgram.word_append _ _ h₀.1, h₀.2,
          ← hprog, ih ps (by simpa using hl) fun y hy' => hy y (List.mem_cons_of_mem _ hy')]
  by_cases hps : intervalPieces (v.m2Fz d) = []
  · rw [hps]; rfl
  · have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
      unfold Record.m2Wy m2Write; simp [hps]
    exact key _ _ hlen (by rw [hwy]; exact hw)

theorem covered_of_stub {r₀ r₁ : Record} {K₀ y : ℕ} (h : Record.StubAt r₀ r₁ K₀ y)
    (hc : Record.Covered Cat K r₀) : Record.Covered Cat K r₁ := by
  intro e he
  rw [h.exprs] at he
  rw [h.program]
  exact hc e he

theorem dual_lt_of_backward {ws : WordProgram} {y : ℕ} (h : Backward (ws ++ [.dual y])) : y < ws.length := by
  have := h ws.length (by simp)
  simpa using this

theorem plusProgram_getD_empty (ws : WordProgram) :
    (Cat.plusProgram ws).getD (Cat.emptyAddr ws) .empty = .empty := by
  unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0 PlusCatalogue.emptyAddr PlusCatalogue.n0
  simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right]

theorem portOccs_emptyAddr (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws i) (Cat.emptyAddr ws, false) = [] := by
  have hlt := Cat.flatAddr_lt ws i hi
  have hne : Cat.emptyAddr ws ≠ Cat.flatAddr ws i := by
    unfold PlusCatalogue.emptyAddr PlusCatalogue.n0; omega
  unfold portOccs
  simp only
  unfold subOcc
  rw [if_neg hne, plusProgram_getD_empty]
  rfl

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include H C

/-- **The map of the form of the closed content has an expansion** when the content has the shape of a closing on
the cup of a node `q`: otherwise the occurrence of `q` in that cup, at the letters of the target, would have an
occurrence in the default expansion of the map. -/
theorem expansion_map_of_cup (hfr : Record.FormsRun Cat K r₀)
    (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
    {ee : List Item × List Item} {x' : CExpr P.R.signature} {A' M : List (ℕ × Bool)} {q a n : ℕ}
    (hq : q < r₁.program.length) (hpc : r₁.exprs[top]? = some (.placeCup q a n))
    (hX : H.Xr = .comp x' (Cat.cupStepM H.r'.program A' (Cat.flatAddr H.r'.program q, false) (M ++ H.pB ee))) :
    ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD
      ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map none = some x := by
  cases hfind : r₁.forms.find? fun fm => fm.node == top with
  | none => exact hsome
  | some g₀ =>
    have hg₀ : g₀ ∈ r₀.forms := by rw [← H.stub.forms]; exact List.mem_of_find?_eq_some hfind
    have hn : g₀.node = top := by have := List.find?_some hfind; simpa using this
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ := hfr g₀ hg₀ f₀ C.ok (by rw [C.isTop, hn])
    by_contra hne
    have hnone : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD g₀.map none =
        none := by
      cases h : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD g₀.map none with
      | none => rfl
      | some x => exact absurd ⟨x, by simpa using h⟩ hne
    have hmap := H.tagged_none C hnone
    have hq₀ : q < r₀.program.length := by rw [← H.len0]; exact hq
    -- the node of the cup is no shared leaf
    have hsh : ¬ Record.SharedLeaf K r₀ q := by
      rintro ⟨⟨-, -, -, -, hpf⟩, -⟩
      apply hpf q _ (ProgReach.refl q)
      rw [← H.stub.exprs]
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hpc
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, by rw [he]; simp [ENode.portRoots]⟩
    -- the occurrence of `q` in its cup
    set ws := H.r'.program
    have hX' : H.Xr = shX Cat ws x' A' M (H.pB ee) (Cat.flatAddr ws q) := hX
    have hw := H.word_ren hq₀
    have hB : OccAt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ g₀.node) (Cat.flatAddr r₀.program q)
        ⟨leafCount x' + leafCount (Cat.idPorts ws A'), 0, 0, false⟩ := by
      rw [hn, ← H.occAt_Xr hq₀, hX']
      refine ⟨(leafCount x' + leafCount (Cat.idPorts ws A'), .cup (Cat.flatAddr ws q, false)), ?_, rfl,
        (0, (Cat.flatAddr ws q, false)), by simp [leafPorts], rfl, ?_⟩
      · rw [leaves_shX]; simp
      · refine List.mem_map.mpr ⟨(0, false), ?_, rfl⟩
        unfold subOcc
        exact List.mem_append_left _ (by simp; rfl)
    obtain ⟨D, hD, -, -⟩ := Hf.tgtBlock q hq₀ hsh _ (fun p => Cat.pLen ws A' + p) hB
      (fun p hp => by
        have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [hw]; exact hp
        have ht : (tgtL (Cat.plusProgram ws) H.Xr 0)[Cat.pLen ws A' + p]? =
            some (leafCount x' + leafCount (Cat.idPorts ws A'), p) := by
          rw [hX', tgtL_shX, List.append_assoc, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega),
            length_tgtL_idPorts'', Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [lts, PlusCatalogue.plen, portWordAt_length]; omega),
            List.getElem?_append_left (by simp [lts, PlusCatalogue.plen, portWordAt_length]; omega)]
          simp [lts, PlusCatalogue.plen, portWordAt_length, hp']
        rw [H.tgtL_Xr] at ht
        unfold tgtL at ht
        obtain ⟨β, hβ⟩ := tgt_some ht
        exact ⟨β, by rw [hn, hβ]; simp [blockLetter]⟩)
    rw [hmap] at hD
    obtain ⟨e, he, -, bp, hbp, -, hkd⟩ := hD
    simp only [leavesFrom, List.mem_singleton] at he
    rw [he] at hbp
    simp only [leafPorts, List.mem_singleton] at hbp
    rw [hbp, portOccs_emptyAddr r₀.program hq₀] at hkd
    exact List.not_mem_nil hkd

end Record.CloseHyp

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The closing keeps the invariant of the expansion** (the words of the catalogue listed and old). -/
theorem m2CloseStage_plus {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (d : ℕ) (facts : M2Facts Kt K letters decs PM r nm d st) (hF : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdead : (m2RotStage ops r d).m2Dead d = true)
    (r₁ r₀ : Record) (hcore : m2Core (r.m2RotView ops d) d = some r₁)
    (hst : Record.StubAt r₀ r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2)
    (hsd : Record.StubSides r₀ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
      ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)) (hP₀ : PlusInv Cat K r₀)
    (hC : RunInvCore K r₁)
    (hclose : ∀ T, r₁.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
      splitItems r₁.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
      splitItems r₁.program (2 * (r₁.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
      itemsWord r₁.program e.1 = WordNode.dualWord (r₁.program.word ((m2RotStage ops r d).m2Wy d).2) ++
        r₁.program.word ((m2RotStage ops r d).m2Wy d).2)
    (hRI : RunInv K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁))
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    PlusInv Cat K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d)
      ((m2RotStage ops r d).m2Wy d).2 r₁) ∧
    (FaceCover Cat K r₀ → FaceCover Cat K (m2CloseStage true ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁)) := by
  set v := r.m2RotView ops d with hv
  obtain ⟨-, -, -, -, -, hprogv, -, -, hwyv, hdeadv, htopv, hcav⟩ := m2RotView_data ops facts
  have hcov₁ := covered_of_stub hst hP₀.covered
  have hy : ((m2RotStage ops r d).m2Wy d).2 < r₁.program.length := dual_lt_of_backward hRI.backward
  have H : Record.CloseHyp Cat K r₀ r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
      ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d) :=
    ⟨hst, hsd, hC, hCat, hK, hcov₁, hy⟩
  obtain ⟨f₀, I₁, I₂, C⟩ := hsd.closeAt
  -- the cut of the closing
  have hf₁ : f₀ < r₁.faces.length := H.lt₁ C
  obtain ⟨T, hT⟩ := hC.contentLegs (r₁.faces.getD f₀ ([], [], 0))
    (by rw [List.getD_eq_getElem _ _ hf₁]; exact List.getElem_mem hf₁)
  have hT' : r₁.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) := by
    have e : (r₁.faces.getD f₀ ([], [], 0)).2.2 = (m2RotStage ops r d).m2CupTop d := by
      have := H.stub.content f₀; rw [C.isTop] at this; exact this
    rw [e] at hT; exact hT
  obtain ⟨cc, ee, h1, h2, h3⟩ := hclose T hT'
  have hsome := Record.plusFrom_some (hWL r₁.program) (hOW r₁.program) hC.typed hcov₁ hT'
  have U : Record.CloseCut K r₁ ((m2RotStage ops r d).m2Wy d).2 ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) T cc ee := ⟨hT', h1, h2, h3⟩
  -- the pieces
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  have hCr := hI.toCore
  have hS : M2SameShape r v := m2RotView_sameShape ops r d
  have hpnv : v.m2Pn d ≠ [] := by
    rw [← hdeadv] at hdead
    simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead
    exact hdead.2
  have hps : intervalPieces (v.m2Fz d) ≠ [] := by
    intro e; apply hpnv; simp [Record.m2Pn, e, pieceNodes]
  have hBv : Backward v.program := m2RotView_backward ops (d := d) hI
  obtain ⟨more, hmore⟩ := hS.program
  have hltv : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length := fun x hx => by
    rw [hS.m2Fz d] at hx
    have := m2Pieces_below (d := d) hCr x hx
    rw [hmore, List.length_append]; omega
  have hYn : nodesLetters r₁.program (v.m2Pn d) = (r₁.program.word ((m2RotStage ops r d).m2Wy d).2).length := by
    have h1 := m2Pn_word_of hBv hltv hcore
    have h2 := m2Nf_word_pieces' hBv hps hltv
    have h1' : (v.m2Pn d).flatMap r₁.program.word = r₁.program.word (v.m2Wy d).2 := by
      rw [h1, m2Core_program_eq hcore, h2]
    rw [← hwyv, ← h1']
    simp [nodesLetters, List.length_flatMap]
  obtain ⟨x', A', M, q, hq, ⟨a, n, hpc⟩, hX, hA, hM⟩ :=
    H.shape_of_core_node U hsome hcore hpnv htopv.symm hcav.symm (by rw [hwyv]) hYn
  have hSh : H.Shape cc ee := ⟨x', A', M, _, hX, hA, hM⟩
  have hmap := H.expansion_map_of_cup C hP₀.forms hsome hq hpc hX
  refine ⟨⟨H.plusRunInvW C U hsome hRI hSh hF hNew hP₀.runs,
    m2CloseStage_covered hCat hK hC.backward hC.exprsBelow hcov₁ true _ _ _,
    H.formsRun_of_map C U hsome hRI hSh hF hNew hP₀.runs hP₀.forms hmap⟩,
    fun hc => H.face_cover C U hsome hRI hX hA hM hF hNew hc⟩

/-- **The removal of the crossing `K₀` with the closing keeps the invariant of the expansion** (Lemma 14.8), for a
catalogue whose words are listed and old. -/
theorem m2ClosePlus_of (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    M2ClosePlus Cat Kt K letters decs PM ops :=
  fun st r nm d facts hF hCat hNew hK hdead r₁ r₀ hcore hst hsd hP₀ hC hclose hRI =>
    (m2CloseStage_plus Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK hdead r₁ r₀ hcore hst hsd hP₀ hC
      hclose hRI hWL hOW).1

end Stages

end SymPlGH.Paper.Section14Record
