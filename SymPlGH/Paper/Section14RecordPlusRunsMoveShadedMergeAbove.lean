module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeShared

/-!
# The nodes of the normal forms occur nowhere after the merge (proof of Lemma 14.23)

The nodes written for the normal forms, past the program after the strings and before the program of the move, occur
nowhere in the records with the faces after the merge (`Record.sbMerge_absentAbove`): the contents away from the
bigon are renamed old contents, and the leaves of the merged content read the old ports, the ports of the pieces of
the strings, the nodes of the removed crossings, and the duals written past the program of the move for the closings
(`MgItemsRun.leavesIn`); none of these reaches a node of the normal forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The row on the expansions keeps the leaves and the target items on the image of `σ`**, when the nodes of its
closings lie in the image. -/
theorem MgItemsRun.leavesIn {s : Record} {σ : ℕ → ℕ} (hE : ∃ a, Cat.emptyAddr s.program = σ a)
    {x x' : CExpr P.R.signature} {t t' : List Item} {X X' : List RItem} {ss : List MgStep}
    (h : MgItemsRun Cat s x t X ss x' t' X') :
    (∀ st ∈ ss, ∀ tt, st.close = some tt → ∃ a, tt.2.1.1 = σ a) → LeavesIn s.program σ x →
      wordPortsIn σ (Cat.ports s.program t) → LeavesIn s.program σ x' ∧ wordPortsIn σ (Cat.ports s.program t') := by
  induction h with
  | nil x t X => exact fun _ hx ht => ⟨hx, ht⟩
  | rot hr _ ih =>
    intro hcl hx ht
    obtain ⟨cY, cC, hs, e₁, e₂, rfl⟩ := hr
    have e := splitItems_append (ws := s.program) _ _ _ _ hs
    rw [e, ports_append_lo] at ht
    have hY : wordPortsIn σ (Cat.ports s.program cY) := fun p hp => ht p (List.mem_append_left _ hp)
    have hC : wordPortsIn σ (Cat.ports s.program cC) := fun p hp => ht p (List.mem_append_right _ hp)
    refine ih (fun st hst => hcl st (List.mem_cons_of_mem _ hst)) ?_ ?_
    · rw [e₁, e₂]; exact leavesIn_rotE hE hx hY hC
    · rw [ports_append_lo]; exact hC.append hY
  | close _ hc _ _ ih =>
    intro hcl hx ht
    obtain ⟨p, c₁, c₂, d₁, d₂, -, hs₁, hs₂, -, e₁, e₂, e₃, rfl⟩ := hc
    have f₁ := splitItems_append (ws := s.program) _ _ _ _ hs₁
    have f₂ := splitItems_append (ws := s.program) _ _ _ _ hs₂
    rw [f₁, f₂, ports_append_lo, ports_append_lo] at ht
    have h₁ : wordPortsIn σ (Cat.ports s.program c₁) := fun p hp => ht p (List.mem_append_left _ hp)
    have h₂ : wordPortsIn σ (Cat.ports s.program d₂) := fun p hp =>
      ht p (List.mem_append_right _ (List.mem_append_right _ hp))
    obtain ⟨a, ha⟩ := hcl _ List.mem_cons_self _ rfl
    refine ih (fun st hst => hcl st (List.mem_cons_of_mem _ hst)) ?_ ?_
    · refine LeavesIn.comp hx (LeavesIn.tensor (leavesIn_idPorts hE _ (by rw [e₁]; exact h₁))
        (LeavesIn.tensor (leavesIn_cap ⟨a, ha⟩) (leavesIn_idPorts hE _ (by rw [e₃]; exact h₂))))
    · rw [ports_append_lo]; exact h₁.append h₂

/-- **A node occurs nowhere** when it occurs in no port of a leaf of a content and lies above the nodes of the
crossings and readout leaves. -/
theorem Record.absent_of_leafPorts {W : Record} {q : ℕ}
    (hport : ∀ f < W.faces.length, ∀ e ∈ leavesFrom (Record.nodeTagged Cat K W (Record.faceContent W f)) 0,
      ∀ bp ∈ leafPorts (Cat.plusProgram W.program) e.2,
        portOccs (Cat.plusProgram W.program) (Cat.flatAddr W.program q) bp.2 = [])
    (hcross : ∀ x ∈ Record.crossingItems W, Cat.flatAddr W.program x.2 < Cat.flatAddr W.program q)
    (hread : ∀ x ∈ Record.readoutItems W, Cat.flatAddr W.program x.2.1 < Cat.flatAddr W.program q) :
    (∀ p x, ¬ Record.WOcc Cat K W q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K W q B := by
  have hnode : ∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems W) ∨ ∃ κ d, (κ, p', d) ∈ Record.readoutItems W) →
      ∀ b, portOccs (Cat.plusProgram W.program) (Cat.flatAddr W.program q) (Cat.flatAddr W.program p', b) = [] := by
    rintro p' (⟨κ, hκ⟩ | ⟨κ, d, hκ⟩) b
    · exact portOccs_of_lt _ (hcross _ hκ)
    · exact portOccs_of_lt _ (hread _ hκ)
  refine ⟨fun p x hx => ?_, fun B hB => ?_⟩
  · cases x with
    | content f y =>
      obtain ⟨hf, -, e, he, bp, hbp, kd, hkd, -⟩ := hx
      rw [hport f hf e he bp hbp] at hkd; simp at hkd
    | side κ c k =>
      obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hx
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd
  · cases B with
    | content f X =>
      obtain ⟨hf, e, he, -, bp, hbp, -, hkd⟩ := hB
      rw [hport f hf e he bp hbp] at hkd; simp at hkd
    | side κ c off rev =>
      obtain ⟨-, p', hp', hkd⟩ := hB
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd

namespace Record

variable {r : Record} {d : ℕ}

/-- **The pieces of the two strings lie on the program after the strings.** -/
theorem sb_pieces_lt (hI : RunInv K r) :
    (∀ p ∈ r.sbLeftPieces d, p < (r.sbParts d).sLL.2.length) ∧
    (∀ p ∈ r.sbIPieces d, p < (r.sbParts d).sLL.2.length) := by
  obtain ⟨-, -, ⟨mI, hmI⟩, ⟨mL', hmL'⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, hB₁, -⟩ := Record.sb_sI_spec hI d
  have hbL : ∀ x ∈ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1),
      x.1 < (r.sbParts d).sI.2.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_filter.mp hf).1).1 x hx
    rw [e₁, List.length_append]; omega
  have hbI : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.sb_JI_fine hI d f (List.mem_append_right _ hf)).1 x hx
  have hL := leftPieces_forall₂ ((r.sbParts d).J ++ (r.sbParts d).I) hB₁ hbL
    (ws' := (r.sbParts d).sLL.2) ⟨mL', by rw [hmL']; rfl⟩
  have hI' := pushAllPieces_forall₂ hI.backward _ hbI (ws' := (r.sbParts d).sLL.2) ⟨mI, by rw [hmI]; rfl⟩
  exact ⟨forall₂_lt_sb (fun p b (h : p < _ ∧ _) => h.1) hL, forall₂_lt_sb (fun p b (h : p < _ ∧ _) => h.1) hI'⟩

/-- **The contents of the two faces across the bigon go over by rotations and by cups at nodes of the program
after the strings.** -/
theorem sbPr₄_lo' (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) (hfs : r.FormsSound K Kt) :
    Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) 0 (r.sbParts d).sLL.2.length ∧
      Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) 1 (r.sbParts d).sLL.2.length := by
  set n := (r.sbParts d).sLL.2.length
  have hn₀ : ∀ h ∈ (r.sbScratch d).forms, h.node < (r.sbScratch d).exprs.length := fun h hh => (hfs.1 h hh).1
  have A₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀
  have A₂ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d) (r.sbParts d).sI.1
  obtain ⟨hL, hI'⟩ := sb_pieces_lt (d := d) hI
  have L₁ : Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₁ d ops) 0 n := Record.FaceLo.rotItems ops 0 n _ hn₀
  have L₂ : Record.FaceLo Cat K (r.sbPr₁ d ops) (r.sbPr₂ d ops) 0 n := Record.FaceLo.of_other A₂ (by decide)
  have L₃ : Record.FaceLo Cat K (r.sbPr₂ d ops) (r.sbPr₃ d ops) 0 n := Record.FaceLo.sbWrapF ops A₂.nodes 0 n _ _ hL
  have L₄ : Record.FaceLo Cat K (r.sbPr₃ d ops) (r.sbPr₄ d ops) 0 n := Record.FaceLo.of_other A₄ (by decide)
  have M₁ : Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₁ d ops) 1 n := Record.FaceLo.of_other A₁ (by decide)
  have M₂ : Record.FaceLo Cat K (r.sbPr₁ d ops) (r.sbPr₂ d ops) 1 n := Record.FaceLo.rotItems ops 1 n _ A₁.nodes
  have M₃ : Record.FaceLo Cat K (r.sbPr₂ d ops) (r.sbPr₃ d ops) 1 n := Record.FaceLo.of_other A₃ (by decide)
  have M₄ : Record.FaceLo Cat K (r.sbPr₃ d ops) (r.sbPr₄ d ops) 1 n := Record.FaceLo.sbWrapF ops A₃.nodes 1 n _ _ hI'
  exact ⟨((L₁.andThen A₂.ext L₂).andThen A₃.ext L₃).andThen A₄.ext L₄,
    ((M₁.andThen A₂.ext M₂).andThen A₃.ext M₃).andThen A₄.ext M₄⟩

set_option hygiene false in
local notation "XS" => Record.sbPreMerge r d ops

set_option maxHeartbeats 800000 in
/-- **The nodes of the normal forms occur nowhere after the merge** (see the head of the file). -/
theorem sbMerge_absentAbove (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (h : SBShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovr : Record.Covered Cat K r)
    (hWL : Cat.WordsListed (XS).program) (hOW : Cat.OldWords (XS).program)
    (hwt : (XS).WellTyped K) (hcov : (XS).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (XS).program)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops) (r.sbParts d).sLL.2.length
      (r.sb d).program.length := by
  classical
  intro σs hc hr hle q h₁ h₂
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
  obtain ⟨more, hmore, -⟩ := Record.sbCloses_duals (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) (r.sbPipe₆ d ops)
  have hNl : n₀ ≤ N.length := by
    rw [hN, show (XS).program = (r.sbPipe₆ d ops).program ++ more from hmore, List.length_append]; omega
  obtain ⟨-, -, -, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨mr, hmr⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hrl : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmr, List.length_append]; omega
  have hqN : q < N.length := by omega
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hextX : r.Extends (XS) := ⟨hext.program, hext.exprs⟩
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hcovr, hgrow⟩
  have hPE : Cat.ProgExt r.program N := progExt_of_extends Cat hCat hI.backward hextX
  have hon := itemsOn_of_wellTyped hI.typed
  have hpN : Cat.plusProgram (r.sbR d ops).program = Cat.plusProgram N := by
    rw [hN, sbR_program_eq, sbPreMerge_program]
  have hfN : Cat.flatAddr (r.sbR d ops).program q = Cat.flatAddr N q := by rw [hN, sbR_program_eq, sbPreMerge_program]
  -- the addresses where `q` does not occur
  let good : ℕ → Prop := fun a => ∀ b, portOccs (Cat.plusProgram N) (Cat.flatAddr N q) (a, b) = []
  have g₀ : ∀ a, good (extRen Cat r (r.sbR d ops) a) := fun a b => by
    have := portOccs_outside E.ren (E.newAddr (q := q) (by omega) (by rw [sbR_program_eq]; exact hqN)) a b
    rwa [hpN, hfN] at this
  have gLo : ∀ p < (r.sbParts d).sLL.2.length, good (Cat.flatAddr N p) := by
    intro p hp b
    exact portOccs_of_lt _ ((hF N hB p (by omega) q hqN).2.2 (by omega))
  have gD : ∀ p₀ e, n₀ ≤ p₀ → p₀ < N.length → N[p₀]? = some (.dual e) → e < (r.sbParts d).sLL.2.length →
      good (Cat.flatAddr N p₀) := by
    intro p₀ e hp₀ hp₀N hd he
    have ht : portOccs (Cat.plusProgram N) (Cat.flatAddr N q) (Cat.flatAddr N p₀, true) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro kd hkd
      have := (portOccs_dual_node hF hB hp₀N hqN (by omega) hd kd).mp hkd
      rw [gLo e he false] at this; exact List.not_mem_nil this
    intro b
    cases b
    · rw [portOccs_true_eq] at ht; exact List.map_eq_nil_iff.mp ht
    · exact ht
  have gE : good (Cat.emptyAddr N) := by
    have eR : Cat.plusRen r.program N = extRen Cat r (r.sbR d ops) := by
      unfold extRen; rw [hN, sbPreMerge_program, sbR_program_eq]
    have e : Cat.emptyAddr N = extRen Cat r (r.sbR d ops) (Cat.emptyAddr r.program) := by
      rw [← eR]; exact (PlusCatalogue.plusRen_emptyAddr Cat hPE.flat).symm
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
  have eσ : extRen Cat r (r.sbF d ops) = extRen Cat r (r.sbR d ops) := by unfold extRen; rw [sbR_program_eq]
  -- an old content
  have old : ∀ c, c < r.exprs.length → LeavesIn (Cat.plusProgram N) (extRen Cat r (r.sbR d ops))
      (Record.nodeTagged Cat K (XS) c) := by
    intro c hc
    rw [show Record.nodeTagged Cat K (XS) c = Record.nodeTagged Cat K (r.sbF d ops) c from
        congrFun (nodeTagged_congr (Cat := Cat) (K := K) (sbPreMerge_program r d ops) (sbPreMerge_exprs r d ops)) c,
      nodeTagged_extend hCat hK hI hcovr hext hc, eσ]
    have := leavesIn_renameP E.ren (Record.nodeTagged Cat K r c)
    rw [hpN] at this
    exact this
  -- the two faces across the bigon
  obtain ⟨Lo₀, Lo₁⟩ := Record.sbPr₄_lo' (Cat := Cat) (K := K) (r := r) (d := d) ops hI hfs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, E₄⟩ :=
    Record.sbPipe_stages (Cat := Cat) (K := K) ops hI hfs hFS
  have E₄X : (r.sbPr₄ d ops).Extends (XS) :=
    ⟨by rw [sbPreMerge_program]; exact E₄.program, by rw [sbPreMerge_exprs]; exact E₄.exprs⟩
  have across : ∀ (fi : ℕ) (f : List ℕ × List (List RItem) × ℕ), f ∈ r.faces →
      (r.sbScratch d).contentOf fi = f.2.2 →
      Record.FaceLo Cat K (r.sbScratch d) (r.sbPr₄ d ops) fi (r.sbParts d).sLL.2.length →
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
  obtain ⟨x₁, t₁, X₁, l₁, w₁⟩ := across 0 _ (sbF₁_mem hFS) rfl Lo₀
  obtain ⟨x₂, t₂, X₂, l₂, w₂⟩ := across 1 _ (sbF₂_mem hFS) rfl Lo₁
  obtain ⟨c₂, c₁, -, -⟩ := Record.sbPreMerge_content r d ops hFS.i₁_lt hFS.i₂_lt hFS.ne hlen
  -- the row of the merge
  have hrot := Record.sbMergedRot_eq hI d h hFS
  have hits := Record.sbReading₀_node_lt hI d hFS
  have hkeys := Record.sb_stub_keys_nodup hI d h
  obtain ⟨ss₁, ss₂, v, hrun, -, hnone, -, hinfo, -⟩ := Record.sbMerge_row r d ops hI hfs hFS hWL hOW hwt hcov hF hB
    hlen (fun a ha => hits a (by rw [← hrot]; unfold Record.sbMergedRot; exact List.mem_append_right _ ha)) hits
    (by rw [hrot]; exact sbMergeCloses_of_blocks _ _ _ hkeys (Record.sb_stub_cross h ops) hblk)
    (by rw [hrot]; exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
    (tB := t₂) (tD := t₁) (by rw [c₂]; exact X₂.2) (by rw [c₁]; exact X₁.2)
  have hstubLo : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, e.2.1 < (r.sbParts d).sLL.2.length := by
    intro e he
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp (sb_stub_pre hI h e he)
    have hkn : (e.1, e.2.1) ∈ t.crossingsKN := by
      rw [RTree.crossingsKN_eq, RTree.crossData_eq_crossT]; exact List.mem_map.mpr ⟨e, hct, rfl⟩
    exact RTree.crossKN_below t (sbPre_below hI d t ht) _ hkn
  have hcl : ∀ st ∈ ss₁ ++ ss₂, ∀ tt, st.close = some tt → ∃ a, tt.2.1.1 = σ a := by
    intro st hst tt htt
    rcases List.mem_append.mp hst with hst | hst
    · rw [hnone st hst] at htt; cases htt
    · obtain ⟨e, he, -, -, tt', htt', p₀, hy, hp₀, hcase⟩ := hinfo st hst
      rw [htt] at htt'; cases htt'
      rw [hy]
      rcases hcase with ⟨rfl, -⟩ | ⟨-, hd, hle'⟩
      · exact toσ _ (gLo _ (hstubLo e he))
      · exact toσ _ (gD p₀ e.2.1 hle' hp₀ hd (hstubLo e he))
  have hx₀ : LeavesIn N σ (.tensor (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (r.sbI₂ d)))
      (Record.nodeTagged Cat K (XS) (Record.faceContent (XS) (r.sbI₁ d)))) := by
    rw [c₂, c₁, nodeTagged_of_expAt X₂, nodeTagged_of_expAt X₁]
    exact LeavesIn.tensor l₂ l₁
  have ht₀ : wordPortsIn σ (Cat.ports N (t₂ ++ t₁)) := by rw [ports_append_lo]; exact w₂.append w₁
  have merged := (MgItemsRun.leavesIn ⟨Cat.emptyAddr N, (σid _ gE).symm⟩ hrun hcl hx₀ ht₀).1
  -- the record with the state
  have hWp : ((r.sbRX d ops).withState σs (r.sbPostMergeFaces d ops)).program = N := by
    rw [hN, sbPreMerge_program]; rfl
  have hWT : Record.nodeTagged Cat K ((r.sbRX d ops).withState σs (r.sbPostMergeFaces d ops)) =
      Record.nodeTagged Cat K (XS) := nodeTagged_congr (Cat := Cat) (K := K) (hWp.trans hN) rfl
  have hgood : ∀ c x, Record.nodeTagged Cat K (XS) c = x → LeavesIn N σ x →
      ∀ e ∈ leavesFrom x 0, ∀ bp ∈ leafPorts (Cat.plusProgram N) e.2,
        portOccs (Cat.plusProgram N) (Cat.flatAddr N q) bp.2 = [] := by
    intro c x _ hl e he bp hbp
    obtain ⟨a, ha⟩ := (hl.congr_ws (ws' := Cat.plusProgram N)) 0 e he bp hbp
    rw [show bp.2 = (σ a, bp.2.2) by rw [← ha]]
    exact σg a bp.2.2
  refine Record.absent_of_leafPorts (fun f hf e he bp hbp => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [hWp] at hbp ⊢
    rw [hWT] at he
    have hf' : f < (r.sbPostMergeFaces d ops).length := hf
    by_cases hfm : f = r.sbMF d
    · subst hfm
      have hcm : Record.faceContent ((r.sbRX d ops).withState σs (r.sbPostMergeFaces d ops)) (r.sbMF d) =
          (r.sbPipe d ops).contentOf 0 := by
        unfold Record.faceContent
        show ((r.sbPostMergeFaces d ops).getD (r.sbMF d) ([], [], 0)).2.2 = _
        rw [sbPostFaces_mF]; simp only [sbPostFace]
      rw [hcm] at he
      exact hgood ((r.sbPipe d ops).contentOf 0) _ rfl merged e he bp hbp
    · obtain ⟨j, hj, ef, -⟩ := sbPost_other r d ops hf' hfm
      obtain ⟨hi, -, -⟩ := (sbOtherIdx_mem r d).mp (List.getElem_mem hj)
      have hco : Record.faceContent ((r.sbRX d ops).withState σs (r.sbPostMergeFaces d ops)) f =
          (r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0)).2.2 := by
        unfold Record.faceContent
        show ((r.sbPostMergeFaces d ops).getD f ([], [], 0)).2.2 = _
        rw [ef]
      rw [hco] at he
      have hmem : r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0) ∈ r.faces := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨g, hg, hgn⟩ := hfs.2 _ hmem
      have hlt : (r.faces.getD (r.sbOtherIdx d)[j] ([], [], 0)).2.2 < r.exprs.length := by
        rw [← hgn]; exact (hfs.1 g hg).1
      exact hgood _ _ rfl (((old _ hlt).congr_ws).map_sb σ₀) e he bp hbp
  · rw [hWp]
    rw [Record.withState_cross] at hx
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    have := hc c hc'
    exact (hF N hB c.2.1 (by omega) q hqN).2.2 (by omega)
  · rw [hWp]
    rw [Record.withState_reads] at hx
    have := hr x hx
    exact (hF N hB x.2.1 (by omega) q hqN).2.2 (by omega)

end Record

end SymPlGH.Paper.Section14Record
