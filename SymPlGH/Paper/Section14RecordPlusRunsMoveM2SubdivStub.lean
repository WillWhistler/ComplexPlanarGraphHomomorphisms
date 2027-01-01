module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivView
public import SymPlGH.Paper.Section14RecordMoveM2FacesWRa
public import SymPlGH.Paper.Section14RecordMoveM2FacesStCases
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped
public import SymPlGH.Paper.Section14RecordMoveM2FacesRot

/-!
# The two sides of `K₀` after the subdivision, on the view of the rotated record (proof of Lemma 14.8)

On the view of the rotated record (`Record.m2RotView`), when the tree of `x` is a leg that ends nowhere and the
moved interval has a piece, the subdivision of the contraction reads the near side and then the far side of `K₀` in
the face of `ra`, after items of `m2CloseAt` letters (`m2Subdiv_stubSides`). The facts come from the run of the
contraction at the record: the faces of the view have the darts and the items of the faces of the record
(`m2RotView_faces_at`), the normal form removes the crossing `K₀` only (`m2St_dead`), and the moved items spell the
string of the pieces (`itemLetters_intervalItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The letters of the moved items -/

mutual
theorem RTree.nodes_ritems_pieces : ∀ t : RTree, t.ritems.map RItem.node = t.pieces.map Prod.fst
  | .equality cs => by simpa [RTree.ritems, RTree.pieces] using RForest.nodes_ritems_pieces cs
  | .crossing key p inv c => by
    simp [RTree.ritems, RTree.pieces, RTree.nodes_ritems_pieces c]
  | .readout _ _ p _ => by simp [RTree.ritems, RTree.pieces]
  | .corner _ => by simp [RTree.ritems, RTree.pieces]
theorem RForest.nodes_ritems_pieces : ∀ cs : RForest, cs.ritems.map RItem.node = cs.pieces.map Prod.fst
  | .nil => by simp [RForest.ritems, RForest.pieces]
  | .cons t rest => by
    simp [RForest.ritems, RForest.pieces, RTree.nodes_ritems_pieces t, RForest.nodes_ritems_pieces rest]
end

theorem itemLetters_eq_nodes (ws : WordProgram) (l : List RItem) :
    itemLetters ws l = ((l.map RItem.node).map fun p => (ws.word p).length).sum := by
  simp [itemLetters, Function.comp_def]

theorem length_piecesWord (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (piecesWord ws ps).length = ((ps.map Prod.fst).map fun p => (ws.word p).length).sum := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [piecesWord, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [pieceWord, crossWord]
    split_ifs <;> simp [SymPlGH.Record.Direct.length_dualWord]

/-- **The moved items spell as many letters as the string of the pieces.** -/
theorem itemLetters_intervalItems (ws : WordProgram) (fs : List (Bool × RTree)) :
    itemLetters ws (intervalItems fs) = (piecesWord ws (intervalPieces fs)).length := by
  have h : (intervalItems fs).map RItem.node = (intervalPieces fs).map Prod.fst := by
    simp only [intervalItems, intervalPieces, List.map_flatMap]
    exact List.flatMap_congr fun (f : Bool × RTree) _ => RTree.nodes_ritems_pieces f.2
  rw [itemLetters_eq_nodes, length_piecesWord, h]

theorem itemLetters_congr {ws ws' : WordProgram} {l : List RItem} (h : ∀ it ∈ l, ws'.word it.node = ws.word it.node) :
    itemLetters ws' l = itemLetters ws l := by
  unfold itemLetters
  congr 1
  exact List.map_congr_left fun it hit => by rw [h it hit]

theorem piecesWord_congr {ws ws' : WordProgram} {ps : List (ℕ × Bool)}
    (h : ∀ x ∈ ps, ws'.word x.1 = ws.word x.1) : piecesWord ws' ps = piecesWord ws ps := by
  unfold piecesWord
  exact List.flatMap_congr fun x hx => by simp [pieceWord, crossWord, h x hx]

/-- **The node of the string of the pieces after the normal form**, on a record whose program refers backwards. -/
theorem m2Nf_word_pieces' {v : Record} {d : ℕ} (hB : Backward v.program) (hps : intervalPieces (v.m2Fz d) ≠ [])
    (hlt : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length) :
    (v.m2Nf d).2.1.1.word (v.m2Wy d).2 = piecesWord v.program (intervalPieces (v.m2Fz d)) := by
  have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨-, -, hl, hw, -⟩ := writePieces_spec hB _ hps hlt
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
    ((v.m2Wy d).1, 2 * v.keyBound + 1)
  unfold Record.m2Nf
  rw [h₂, WordProgram.word_append _ _ (by rw [hwy]; exact hl), hwy, hw]

/-! ## The steps of the normal form at a leg that ends nowhere -/

/-- **At a leg that ends nowhere the normal form removes the crossing `K₀` only.** -/
theorem m2St_dead {s : Record} {d : ℕ} (hvx' : (s.m2Tx' d).VertexNormal) (hps : intervalPieces (s.m2Fz d) ≠ [])
    (htx : s.m2Tx d = .equality .nil) :
    s.m2St d = [.stub (2 * s.keyBound) (s.m2Wy d).2 false] := by
  have hvx : (s.m2Tx d).VertexNormal := Or.inr htx
  have hst : s.m2St d = (RTree.crossOn (2 * s.keyBound) (s.m2Wy d).2 false (s.m2Tx d)
      ((s.m2Wy d).1, 2 * s.keyBound + 1)).2.2 := by
    simp only [Record.m2St, Record.m2Nf, m2Steps, m2Merge, hps, if_false, m2Raw, RTree.norm, RForest.norm,
      RTree.norm_of_vertexNormal hvx, RTree.norm_of_vertexNormal hvx', List.append_nil, List.nil_append]
  rw [hst, htx]
  rfl

/-! ## The faces and the program of the view -/

section View

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_faces_contents (s : Record) (fi p k : ℕ) (h : ∀ f ∈ s.faces, f.2.2 < s.exprs.length) :
    ∀ f ∈ (s.rotFace ops fi p k).faces, f.2.2 < (s.rotFace ops fi p k).exprs.length := by
  unfold Record.rotFace
  split
  · exact h
  · rename_i fm _
    obtain ⟨-, -, -, h₄, -, -⟩ := pushExprs_fields_m2r s (rotateNodes ops s fm p k)
    have hl := Record.pushExprs_length s (rotateNodes ops s fm p k)
    have h5 : (rotateNodes ops s fm p k).length = 5 := rfl
    intro f hf
    simp only [Record.setForm, Record.setContent, h₄] at hf ⊢
    rw [hl, h5]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_modify]
    split
    · simp
    · have := h _ (List.getElem_mem (l := s.faces) (by simpa using hi)); omega

/-- **The program of the view refers backwards.** -/
theorem m2RotView_backward {r : Record} {d : ℕ} (hI : RunInv K r) : Backward (r.m2RotView ops d).program := by
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]; exact hI.backward
  · rw [m2RotView_of_wrap ops hw]
    have hp : ((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
        ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).program = (r.m2RotDual d).2 := by
      show (m2RotStage ops r d).program = _
      unfold m2RotStage; rw [if_pos hw, rotFace_program]
    rw [hp]
    have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
      intro x hx
      rw [m2RotItems_eq, List.mem_map] at hx
      obtain ⟨it, hit, rfl⟩ := hx
      have hm := m2White_mem hw
      have hit' : it ∈ r.allItems := by
        have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
        unfold Record.faceReading at this
        exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset this⟩
      obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
      exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
    exact (m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt).1

/-- **The contents of the faces of the view are nodes of its expressions.** -/
theorem m2RotView_contents {r : Record} {d : ℕ} (hI : RunInv K r) :
    ∀ f ∈ (r.m2RotView ops d).faces, f.2.2 < (r.m2RotView ops d).exprs.length := by
  have h₀ : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := by
    intro f hf
    obtain ⟨tgt, ht⟩ := hI.toCore.contentLegs f hf
    exact lt_of_exprLegs_some ht
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]; exact h₀
  · rw [m2RotView_of_wrap ops hw]
    have h₁ : ∀ f ∈ (m2RotStage ops r d).faces, f.2.2 < (m2RotStage ops r d).exprs.length := by
      unfold m2RotStage; rw [if_pos hw]
      exact rotFace_faces_contents ops _ _ _ _ h₀
    intro f hf
    simp only [Record.rotDarts] at hf ⊢
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have hi' : i < (m2RotStage ops r d).faces.length := by simpa using hi
    rw [List.getElem_modify]
    split
    · exact h₁ ((m2RotStage ops r d).faces[i]) (List.getElem_mem hi')
    · exact h₁ ((m2RotStage ops r d).faces[i]) (List.getElem_mem hi')

/-- **The faces of the view have the darts and the items at the darts of the faces of the record.** -/
theorem m2RotView_faces_at {r : Record} {d : ℕ} (hI : RunInv K r) :
    (r.m2RotView ops d).faces.length = r.faces.length ∧
    (∀ i (hi : i < r.faces.length) (hv : i < (r.m2RotView ops d).faces.length),
      (∀ j, j ∈ ((r.m2RotView ops d).faces[i]).1 ↔ j ∈ (r.faces[i]).1) ∧
      faceItems ((r.m2RotView ops d).faces[i]) = faceItems (r.faces[i])) ∧
    ((r.m2RotView ops d).faces.flatMap Prod.fst).Perm (r.faces.flatMap Prod.fst) := by
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]
    exact ⟨rfl, fun i hi hv => ⟨fun j => Iff.rfl, rfl⟩, List.Perm.refl _⟩
  · rw [m2RotView_of_wrap ops hw]
    have hA := m2RotStage_agree ops r d
    have hlen₁ : (m2RotStage ops r d).faces.length = r.faces.length := by
      have := congrArg List.length hA.faces; simpa using this
    have hcomp : ∀ i (h₁ : i < (m2RotStage ops r d).faces.length) (h : i < r.faces.length),
        ((m2RotStage ops r d).faces[i]).1 = (r.faces[i]).1 ∧ ((m2RotStage ops r d).faces[i]).2.1 = (r.faces[i]).2.1 := by
      intro i h₁ h
      have := congrArg (fun l => l[i]?) hA.faces
      try simp only at this
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h] at this
      simpa using this
    set W := r.m2WhiteIdx d
    set k := (r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))
    have hfaces : ((m2RotStage ops r d).rotDarts W k).faces = (m2RotStage ops r d).faces.modify W fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2) := rfl
    refine ⟨by rw [hfaces, List.length_modify, hlen₁], fun i hi hv => ?_, ?_⟩
    · have hi₁ : i < (m2RotStage ops r d).faces.length := by rw [hlen₁]; exact hi
      obtain ⟨c₁, c₂⟩ := hcomp i hi₁ hi
      have hnd : (r.faces[i]).1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 _ (List.getElem_mem hi)
      have hln : (r.faces[i]).2.1.length = (r.faces[i]).1.length := hI.facesNodup.2.2 _ (List.getElem_mem hi)
      simp only [hfaces, List.getElem_modify]
      split
      · refine ⟨fun j => by rw [List.mem_rotate, c₁], ?_⟩
        funext j
        rw [faceItems_rotate _ (by rw [c₁]; exact hnd) (by rw [c₁, c₂]; exact hln)]
        exact congrFun (faceItems_congr c₁ c₂) j
      · exact ⟨fun j => by rw [c₁], faceItems_congr c₁ c₂⟩
    · have e₁ : (m2RotStage ops r d).faces.flatMap Prod.fst = r.faces.flatMap Prod.fst := by
        rw [List.flatMap_def, List.flatMap_def, hA.faces_darts]
      rw [← e₁, hfaces]
      by_cases hW : W < (m2RotStage ops r d).faces.length
      · rw [List.modify_eq_take_cons_drop hW]
        conv_rhs => rw [← List.take_append_drop W (m2RotStage ops r d).faces, ← List.getElem_cons_drop hW]
        simp only [List.flatMap_append, List.flatMap_cons]
        exact List.Perm.append_left _ (List.Perm.append_right _ (List.rotate_perm _ _))
      · rw [List.modify_eq_self (by omega)]

end View

/-! ## The two sides of `K₀` on the view -/

section Main

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The two sides of `K₀` after the subdivision of the view**, at a leg that ends nowhere with a piece in the moved
interval: in the face of `ra`, the only face with the top of the cups as its content, the near side and then the far
side, after items of `m2CloseAt` letters. -/
theorem m2Subdiv_stubSides {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r rs : Record} {nm : Naming}
    {d : ℕ} (facts : M2Facts Kt K letters decs PM r nm d st) (hdead : (r.m2RotView ops d).m2Dead d = true)
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) :
    Record.StubSides rs (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2
      ((r.m2RotView ops d).m2CupTop d) ((r.m2RotView ops d).m2CloseAt d) := by
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  have hC := hI.toCore
  set v := r.m2RotView ops d with hv
  have hS : M2SameShape r v := m2RotView_sameShape ops r d
  obtain ⟨hlenF, hfaces, hperm⟩ := m2RotView_faces_at ops (d := d) hI
  simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead
  obtain ⟨hempty, hpn⟩ := hdead
  have htxv : v.m2Tx d = .equality .nil := by
    revert hempty; cases v.m2Tx d with
    | equality cs => cases cs with
      | nil => intro _; rfl
      | cons _ _ => intro h; simp [RTree.isEmptyEquality] at h
    | crossing _ _ _ _ => intro h; simp [RTree.isEmptyEquality] at h
    | readout _ _ _ _ => intro h; simp [RTree.isEmptyEquality] at h
    | corner _ => intro h; simp [RTree.isEmptyEquality] at h
  have htx : r.m2Tx d = .equality .nil := by rw [← hS.m2Tx d]; exact htxv
  have hps : intervalPieces (v.m2Fz d) ≠ [] := by
    intro e; apply hpn; simp [Record.m2Pn, e, pieceNodes]
  have hFz : v.m2Fz d = r.m2Fz d := hS.m2Fz d
  have hRa : v.m2Ra d = r.m2Ra d := hS.m2Ra d
  have hz : v.m2z d = r.m2z d := hS.m2z d
  have hB : v.keyBound = r.keyBound := hS.keyBound
  obtain ⟨more, hmore⟩ := hS.program
  -- the face of `ra`
  obtain ⟨f, hf, hraf⟩ := R.face_of_ra hu
  obtain ⟨f₀, hf₀, rfl⟩ := List.getElem_of_mem hf
  have hf₀v : f₀ < v.faces.length := by rw [hlenF]; exact hf₀
  obtain ⟨hdarts, hitems⟩ := hfaces f₀ hf₀ hf₀v
  have hnd : (v.faces.flatMap Prod.fst).Nodup := hperm.nodup_iff.mpr hC.facesNodup.1
  have hpre := (R.ra_prefix hu hC hD hf hraf).1
  have hdrop := R.dead_drop hu hC hD htx hf hraf
  refine m2Subdiv_stubSides_of hs hnd (m2RotView_contents ops hI) hf₀v ?_ ?_ ?_ ?_ ?_ hpn ?_ ?_ ?_
  · rw [hdarts, hRa]; exact hraf
  · rw [hS.graph, hz, hRa]; exact R.ra_keep hu
  · rw [hRa, hS.graph, hz]; exact (R.x_deg2 hu (by rw [htx]; rfl)).2
  · rw [hitems, hRa, hS.stretchItems, hS.graph]
    have := List.drop_eq_nil_iff.mp hdrop
    omega
  · exact m2St_dead (by rw [hS.m2Tx' d]; exact R.m2Tx'_vnormal hu hC) hps htxv
  · intro g hg j it hit
    have hg' : g < r.faces.length := by rw [← hlenF]; exact hg
    unfold Record.m2Old at hit
    rw [(hfaces g hg' hg).2] at hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    have hlt : it₀.key < r.keyBound := by
      unfold faceItems at hit₀
      rw [List.getD_eq_getElem?_getD] at hit₀
      cases hget : (r.faces[g]).2.1[(r.faces[g]).1.idxOf j]? with
      | none => rw [hget] at hit₀; simp at hit₀
      | some l =>
        rw [hget] at hit₀
        exact itemKey_lt_keyBound (List.getElem_mem hg') (List.mem_of_getElem? hget) hit₀
    rw [hB]
    unfold relabel
    split_ifs <;> simp <;> omega
  · intro it hit
    rw [hFz] at hit
    have := (R.moved_keys hu it hit).2
    rw [hB]; omega
  · have hBv := m2RotView_backward ops (d := d) hI
    have hlt : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < r.program.length := by
      rw [hFz]; exact m2Pieces_below hC
    have hltv : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length := fun x hx => by
      rw [hmore, List.length_append]; have := hlt x hx; omega
    rw [m2Nf_word_pieces' hBv hps hltv, piecesWord_congr (ws := r.program) fun x hx => by
      rw [hmore]; exact WordProgram.word_append _ _ (hlt x hx)]
    obtain ⟨m₁, h₁⟩ : ∃ m, (v.m2Nf d).2.1.1 = r.program ++ m := by
      have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
        unfold Record.m2Wy m2Write; rw [if_neg hps]
      obtain ⟨⟨m₀, h₀⟩, -⟩ := writePieces_spec hBv _ hps hltv
      obtain ⟨m₂, h₂⟩ := RTree.norm_grow
        (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
        ((v.m2Wy d).1, 2 * v.keyBound + 1)
      refine ⟨more ++ m₀ ++ m₂, ?_⟩
      unfold Record.m2Nf
      rw [h₂, hwy, h₀, hmore]; simp
    rw [itemLetters_congr (ws := r.program) fun it hit => by
      rw [h₁]
      rw [hFz] at hit
      obtain ⟨g, hg, hit'⟩ := List.mem_flatMap.mp hit
      rcases m2Fz_trees g hg with ht | ht
      · exact WordProgram.word_append _ _ (RTree.node_lt_of_ritems_m2r g.2 (hC.treesBelow _ ht) it hit')
      · rw [ht] at hit'; simp [RTree.ritems, RForest.ritems] at hit']
    rw [itemLetters_intervalItems, hFz]

end Main

end SymPlGH.Paper.Section14Record
