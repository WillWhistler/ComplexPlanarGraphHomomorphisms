module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeAbsSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFinal
public import SymPlGH.Paper.Section14RecordMoveShadedCupsPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareCover

/-!
# The duals of the closings occur nowhere before the merge (Lemma 14.9(a), proof of Lemma 14.23)

The closings of the merged content of the shaded bigon write the duals of their nodes at the end of the program of
the move, past the program of the pipeline before the closings. On the record before the juxtaposition, these nodes
occur nowhere in the contents of the faces, nor in the ports of the target items of the two faces across the bigon
(`Record.sbMerge_absent`):

* a content away from the bigon is a content of the record before the move, whose expansion on the program of the
  move is renamed from the old one (`nodeTagged_extend`), and a new node is not a renamed address;
* the contents of the two faces across the bigon come from those of the record before the move by rotations and by
  cups at the pieces of the strings, all on the program after the strings (`Record.sbPr₄_lo`), and these steps keep
  the leaves and the target items on addresses where the new nodes do not occur (`SbStepsLo.leavesIn`).

So the merge keeps the runs of the diagram with no premise on the new nodes (`Record.sbMerge_plusRunInvW''`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem LeavesIn.map_sb {ws : WordProgram} {σ₁ σ₂ : ℕ → ℕ} {c : CExpr P.R.signature} (h : LeavesIn ws σ₁ c)
    (hm : ∀ a, ∃ a', σ₁ a = σ₂ a') : LeavesIn ws σ₂ c := by
  intro o e he bp hbp
  obtain ⟨a, ha⟩ := h o e he bp hbp
  obtain ⟨a', ha'⟩ := hm a
  exact ⟨a', ha.trans ha'⟩

/-- **A node occurs nowhere in an expression whose leaves read ports where it does not occur.** -/
theorem not_occAt_of_leaves {W : WordProgram} {σ : ℕ → ℕ} {c : CExpr P.R.signature} {Q : ℕ} (h : LeavesIn W σ c)
    (hg : ∀ a b, portOccs W Q (σ a, b) = []) : ∀ X, ¬ OccAt W c Q X := by
  rintro X ⟨e, he, -, bp, hbp, -, hkd⟩
  obtain ⟨a, ha⟩ := h 0 e he bp hbp
  rw [show bp.2 = (σ a, bp.2.2) by rw [← ha]] at hkd
  rw [hg a] at hkd
  exact absurd hkd List.not_mem_nil

theorem forall₂_lt_sb {β : Type} {Rel : ℕ → β → Prop} {n : ℕ} (hR : ∀ p b, Rel p b → p < n) :
    ∀ {l : List ℕ} {l' : List β}, List.Forall₂ Rel l l' → ∀ p ∈ l, p < n
  | [], [], .nil, p, hp => by simp at hp
  | _ :: _, _ :: _, .cons h₁ h₂, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hR _ _ h₁
    · exact forall₂_lt_sb hR h₂ p hp

namespace Record

/-- **The contents of the two faces across the bigon go over by rotations and by cups at nodes of the program after
the strings.** -/
theorem sbPr₄_lo {r : Record} {d : ℕ} (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r)
    (hfs : r.FormsSound K Kt) :
    Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) 0 (r.sb d).program.length ∧
      Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) 1 (r.sb d).program.length := by
  set n := (r.sb d).program.length
  have hn₀ : ∀ h ∈ (r.sbScratch d).forms, h.node < (r.sbScratch d).exprs.length := fun h hh => (hfs.1 h hh).1
  have A₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀
  have A₂ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d) (r.sbParts d).sI.1
  obtain ⟨hpL, hpI⟩ := Record.sb_pieceHyps hI d (ws' := (r.sb d).program) ⟨[], by simp⟩
  have hL := forall₂_lt_sb (n := n) (fun p b (h : p < n ∧ _) => h.1) hpL
  have hI' := forall₂_lt_sb (n := n) (fun p b (h : p < n ∧ _) => h.1) hpI
  have L₁ : Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₁ d ops) 0 n := Record.FaceLo.rotItems ops 0 n _ hn₀
  have L₂ : Record.FaceLo Cat K (r.sbPr₁ d ops) (r.sbPr₂ d ops) 0 n := Record.FaceLo.of_other A₂ (by decide)
  have L₃ : Record.FaceLo Cat K (r.sbPr₂ d ops) (r.sbPr₃ d ops) 0 n :=
    Record.FaceLo.sbWrapF ops A₂.nodes 0 n _ _ hL
  have L₄ : Record.FaceLo Cat K (r.sbPr₃ d ops) (r.sbPr₄ d ops) 0 n := Record.FaceLo.of_other A₄ (by decide)
  have M₁ : Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₁ d ops) 1 n := Record.FaceLo.of_other A₁ (by decide)
  have M₂ : Record.FaceLo Cat K (r.sbPr₁ d ops) (r.sbPr₂ d ops) 1 n := Record.FaceLo.rotItems ops 1 n _ A₁.nodes
  have M₃ : Record.FaceLo Cat K (r.sbPr₂ d ops) (r.sbPr₃ d ops) 1 n := Record.FaceLo.of_other A₃ (by decide)
  have M₄ : Record.FaceLo Cat K (r.sbPr₃ d ops) (r.sbPr₄ d ops) 1 n :=
    Record.FaceLo.sbWrapF ops A₃.nodes 1 n _ _ hI'
  exact ⟨((L₁.andThen A₂.ext L₂).andThen A₃.ext L₃).andThen A₄.ext L₄,
    ((M₁.andThen A₂.ext M₂).andThen A₃.ext M₃).andThen A₄.ext M₄⟩

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

set_option maxHeartbeats 400000 in
/-- **The duals of the closings occur nowhere before the merge** (see the head of the file). -/
theorem sbMerge_absent (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    {tB tD : List Item} (htB : (XS).exprLegs K (Record.faceContent (XS) (r.sbI₂ d)) = some ([], tB))
    (htD : (XS).exprLegs K (Record.faceContent (XS) (r.sbI₁ d)) = some ([], tD)) :
    (∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length → ∀ f < (XS).faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram (XS).program) (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f))
        (Cat.flatAddr (XS).program q) X) ∧
    (∀ q, (r.sbPipe₆ d ops).program.length ≤ q → q < (XS).program.length →
      ∀ w ∈ Cat.ports (XS).program tB ++ Cat.ports (XS).program tD,
        portOccs (Cat.plusProgram (XS).program) (Cat.flatAddr (XS).program q) w = []) := by
  classical
  set N := (XS).program with hN
  set n₀ := (r.sbPipe₆ d ops).program.length with hn₀
  -- the programs
  obtain ⟨m₁, hm₁⟩ := Record.sbPr₄_grows r d ops
  have h6 : ∃ more, (r.sbPipe₆ d ops).program = (r.sbPr₄ d ops).program ++ more := by
    have step : ∀ (a b c : WordProgram), (∃ m, b = a ++ m) → (∃ m, c = b ++ m) → ∃ m, c = a ++ m := by
      rintro a b c ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m ++ m', by simp⟩
    have hj : ∃ more, ((r.sbPr₄ d ops).sbJuxt ops 1 0).program = (r.sbPr₄ d ops).program ++ more := by
      unfold Record.sbJuxt
      split
      · exact ⟨_, by simp [Record.pushExprs_program]; rfl⟩
      · exact ⟨[], by simp⟩
    rw [sbPipe₆_eq_pr]
    exact step _ (((r.sbPr₄ d ops).sbJuxt ops 1 0).dropFace 0).program _ hj (Record.rotItems_grows ops 0 _ _)
  obtain ⟨m₂, hm₂⟩ := h6
  have hsb : (r.sb d).program.length ≤ n₀ := by rw [hn₀, hm₂, hm₁]; simp [List.length_append]
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hrl : r.program.length ≤ (r.sb d).program.length := by rw [hmore, List.length_append]; omega
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hextX : r.Extends (XS) := ⟨hext.program, hext.exprs⟩
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hcovr, hgrow⟩
  have hPE : Cat.ProgExt r.program N := progExt_of_extends Cat hCat hI.backward hextX
  have hon := itemsOn_of_wellTyped hI.typed
  -- the addresses where the new nodes do not occur
  let good : ℕ → Prop := fun a => ∀ q, n₀ ≤ q → q < N.length → ∀ b,
    portOccs (Cat.plusProgram N) (Cat.flatAddr N q) (a, b) = []
  have g₀ : ∀ a, good (extRen Cat r (r.sbR d ops) a) := fun a q h₁ h₂ b =>
    portOccs_outside E.ren (E.newAddr (q := q) (by omega) h₂) a b
  have gLo : ∀ p < (r.sb d).program.length, good (Cat.flatAddr N p) := by
    intro p hp q h₁ h₂ b
    exact portOccs_of_lt _ ((hF N hB p (by omega) q h₂).2.2 (by omega))
  have gE : good (Cat.emptyAddr N) := by
    have e : Cat.emptyAddr N = extRen Cat r (r.sbR d ops) (Cat.emptyAddr r.program) :=
      (PlusCatalogue.plusRen_emptyAddr Cat hPE.flat).symm
    rw [e]; exact g₀ _
  let σ : ℕ → ℕ := fun a => if good a then a else Cat.emptyAddr N
  have σg : ∀ a, good (σ a) := fun a => by
    show good (if good a then a else Cat.emptyAddr N)
    split
    · assumption
    · exact gE
  have σid : ∀ a, good a → σ a = a := fun a h => if_pos h
  have toσ : ∀ a, good a → ∃ a', a = σ a' := fun a h => ⟨a, (σid a h).symm⟩
  have σ₀ : ∀ a, ∃ a', extRen Cat r (r.sbR d ops) a = σ a' := fun a => toσ _ (g₀ a)
  -- an old content
  have old : ∀ c, c < r.exprs.length → LeavesIn (Cat.plusProgram N) (extRen Cat r (r.sbR d ops))
      (Record.nodeTagged Cat K (XS) c) := by
    intro c hc
    rw [show Record.nodeTagged Cat K (XS) c = Record.nodeTagged Cat K (r.sbF d ops) c from
        congrFun (nodeTagged_congr (Cat := Cat) (K := K) (sbPreMerge_program r d ops) (sbPreMerge_exprs r d ops)) c,
      nodeTagged_extend hCat hK hI hcovr hext hc]
    have eσ : extRen Cat r (r.sbF d ops) = extRen Cat r (r.sbR d ops) := by
      unfold extRen; rw [sbR_program_eq]
    have hpN : Cat.plusProgram (r.sbR d ops).program = Cat.plusProgram N := by
      rw [hN, sbR_program_eq, sbPreMerge_program]
    rw [eσ]
    have := leavesIn_renameP E.ren (Record.nodeTagged Cat K r c)
    rw [hpN] at this
    exact this
  -- the two faces across the bigon
  obtain ⟨Lo₀, Lo₁⟩ := Record.sbPr₄_lo (Cat := Cat) (K := K) (r := r) (d := d) ops hI hfs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, E₄⟩ :=
    Record.sbPipe_stages (Cat := Cat) (K := K) ops hI hfs hFS
  have E₄X : (r.sbPr₄ d ops).Extends (XS) :=
    ⟨by rw [sbPreMerge_program]; exact E₄.program, by rw [sbPreMerge_exprs]; exact E₄.exprs⟩
  have across : ∀ (fi : ℕ) (f : List ℕ × List (List RItem) × ℕ), f ∈ r.faces →
      (r.sbScratch d).contentOf fi = f.2.2 →
      Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) fi (r.sb d).program.length →
      ∃ x' t', Record.ExpAt Cat K (XS) ((r.sbPr₄ d ops).contentOf fi) x' t' ∧
        LeavesIn N σ x' ∧ wordPortsIn σ (Cat.ports N t') := by
    intro fi f hf hc Lo
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hf
    have hlt : f.2.2 < r.exprs.length := by rw [← hgn]; exact (hfs.1 g hg).1
    obtain ⟨its, hits⟩ := hI.contentItems f hf
    have hlX : (XS).exprLegs K f.2.2 = some ([], its.flatten) := by
      rw [exprLegs_extend hK hextX hI.backward hI.exprsBelow hon _ hlt]; exact hits.1
    obtain ⟨x₀, hx₀⟩ := Record.plusAt_some hWL hOW hwt hcov hlX
    have X₀ : Record.ExpAt Cat K (XS) ((r.sbScratch d).contentOf fi) x₀ its.flatten := by
      rw [hc]; exact ⟨hx₀, hlX⟩
    obtain ⟨x', t', st, X'⟩ := Lo (XS) E₄X hwt x₀ its.flatten X₀
    have hx : LeavesIn N σ x₀ := by
      rw [← nodeTagged_of_expAt (Cat := Cat) (K := K) (show Record.ExpAt Cat K (XS) f.2.2 x₀ its.flatten from ⟨hx₀, hlX⟩)]
      exact ((old _ hlt).congr_ws).map_sb σ₀
    have hin : ∀ it ∈ its.flatten, it.InProgram r.program := fun it hit =>
      Record.exprLegs_inProgram K r hI.typed _ ([], its.flatten) hits.1 it (List.mem_append_right _ hit)
    have ht : wordPortsIn σ (Cat.ports N its.flatten) := by
      intro p hp
      rw [PlusCatalogue.ports_ren hPE _ hin] at hp
      obtain ⟨p₀, -, rfl⟩ := List.mem_map.mp hp
      have eR : Cat.plusRen r.program N = extRen Cat r (r.sbR d ops) := by
        unfold extRen; rw [hN, sbPreMerge_program, sbR_program_eq]
      show ∃ a, Cat.plusRen r.program N p₀.1 = σ a
      rw [eR]; exact σ₀ p₀.1
    have res := SbStepsLo.leavesIn (ws := N) ⟨Cat.emptyAddr N, (σid _ gE).symm⟩
      (fun p hp => toσ _ (gLo p hp)) st hx ht
    exact ⟨x', t', X', res⟩
  have hm₁' := sbF₁_mem hFS
  have hm₂' := sbF₂_mem hFS
  obtain ⟨x₁, t₁, X₁, l₁, w₁⟩ := across 0 _ hm₁' rfl Lo₀
  obtain ⟨x₂, t₂, X₂, l₂, w₂⟩ := across 1 _ hm₂' rfl Lo₁
  have hne : r.sbI₁ d ≠ r.sbI₂ d := hFS.ne
  obtain ⟨c₂, c₁, -, -⟩ := Record.sbPreMerge_content r d ops hFS.i₁_lt hFS.i₂_lt hne hlen
  have e₂ : t₂ = tB := by
    have := X₂.2; rw [← c₂, htB] at this; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact this.2.symm
  have e₁ : t₁ = tD := by
    have := X₁.2; rw [← c₁, htD] at this; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact this.2.symm
  have gσ : ∀ q, n₀ ≤ q → q < N.length → ∀ a b, portOccs (Cat.plusProgram N) (Cat.flatAddr N q) (σ a, b) = [] :=
    fun q h₁ h₂ a b => σg a q h₁ h₂ b
  refine ⟨fun q h₁ h₂ f hf X => ?_, fun q h₁ h₂ w hw => ?_⟩
  · by_cases hf₂ : f = r.sbI₂ d
    · subst hf₂
      rw [c₂, nodeTagged_of_expAt X₂]
      exact not_occAt_of_leaves l₂.congr_ws (gσ q h₁ h₂) X
    by_cases hf₁ : f = r.sbI₁ d
    · subst hf₁
      rw [c₁, nodeTagged_of_expAt X₁]
      exact not_occAt_of_leaves l₁.congr_ws (gσ q h₁ h₂) X
    have hc : Record.faceContent (XS) f = Record.faceContent r f := by
      rw [← Record.sbRrE_content (r := r) (d := d) ops f]
      unfold Record.faceContent
      show ((((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD f _).2.2 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf₂), List.getElem?_set_ne (Ne.symm hf₁),
        ← List.getD_eq_getElem?_getD]
    have hfr : f < r.faces.length := by
      have : (XS).faces.length = r.faces.length := by
        show (((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).length = _
        rw [List.length_set, List.length_set, hlen]
      omega
    have hmem : r.faces.getD f ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hfr]; exact List.getElem_mem hfr
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hmem
    have hlt : Record.faceContent r f < r.exprs.length := by
      show (r.faces.getD f ([], [], 0)).2.2 < _; rw [← hgn]; exact (hfs.1 g hg).1
    rw [hc]
    exact not_occAt_of_leaves (old _ hlt) (fun a b => g₀ a q h₁ h₂ b) X
  · rcases List.mem_append.mp hw with hw | hw
    · rw [← e₂] at hw
      obtain ⟨a, ha⟩ := w₂ w hw
      rw [show w = (σ a, w.2) by rw [← ha]]
      exact gσ q h₁ h₂ a w.2
    · rw [← e₁] at hw
      obtain ⟨a, ha⟩ := w₁ w hw
      rw [show w = (σ a, w.2) by rw [← ha]]
      exact gσ q h₁ h₂ a w.2

end Record

section Merge

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

/-- **The merge of the shaded bigon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.sbMerge_plusRunInvW'' (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r) (htr : Cat.TransColour)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {tB tD : List Item} (htB : Record.FaceTrack K (XS) (r.sbI₂ d) (r.sbRead₂ d) tB)
    (htD : Record.FaceTrack K (XS) (r.sbI₁ d) (r.sbRead₁ d) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (XS) → (κ, p') ∈ Record.crossingItems (XS) → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → ∃ v, (Record.crossingInvs (XS)).lookup κ = some v)
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (XS) → p < (XS).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (XS) → (κ, p', d') ∈ Record.readoutItems (XS) → False)
    (hinvs : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (XS)).lookup e.1 = some e.2.2)
    (hnd : ((r.sbRead₂ d ++ r.sbRead₁ d).map RItem.vacPair).Nodup) (hfc : FaceCover Cat K (XS))
    (keyed : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (XS) fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → ∀ q < (XS).program.length,
      TgtCover Cat (XS).program (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx))
        (if fx = r.sbI₂ d then Cat.ports (XS).program tB else Cat.ports (XS).program tD)
        (Cat.flatAddr (XS).program q))
    {R : Record} {mF : ℕ} {φ : ℕ → ℕ} (hRp : R.program = (XS).program) (hRe : R.exprs = (XS).exprs)
    (hmF : mF < R.faces.length) (hRc : Record.faceContent R mF = (r.sbPipe d ops).contentOf 0)
    (hRread : Record.faceReading (R.faces.getD mF ([], [], 0)) =
      stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbMergedRot d))
    (kept : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst → Record.SideAgree (XS) R κ)
    (face_lt : ∀ f < R.faces.length, φ f < (XS).faces.length) (face_mF : φ mF = r.sbI₂ d)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ r.sbI₁ d)
    (face_onto : ∀ g < (XS).faces.length, g ≠ r.sbI₁ d → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat (XS) (φ f))
    (goneNew : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst,
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d', (κ, p, d') ∉ Record.readoutItems R)
    (goneRead : ∀ κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst, ∀ p d', (κ, p, d') ∉ Record.readoutItems (XS))
    (goneFace : ∀ f < (XS).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (XS) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d)
    (hcodes : ∀ fx fx', (fx = r.sbI₂ d ∨ fx = r.sbI₁ d) → (fx' = r.sbI₂ d ∨ fx' = r.sbI₁ d) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < (XS).faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat (XS) e ∧
      Record.markerAux Cat K R e = Record.markerAux Cat K (XS) e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K (XS) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, (XS).program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K (XS) q))
    (hr : PlusRunInvW Cat K (XS)) : PlusRunInvW Cat K R := by
  obtain ⟨habs, hW⟩ := Record.sbMerge_absent r d ops hI hfs hFS hCat hNew hK hcovr hWL hOW hwt hcov hF hB hlen
    htB.legs htD.legs
  exact Record.sbMerge_plusRunInvW' r d ops hI hfs hFS h htr hWL hOW hwt hcov hF hB hlen hblk htB htD hcu hinv hcrl hdisj hinvs hnd hfc keyed tgtCov hRp hRe hmF hRc hRread kept face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace hcodes legs shared habs hW hr

end Merge

end SymPlGH.Paper.Section14Record
