module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersContent
public import SymPlGH.Paper.Section14RecordMoveShadedRunInvForms
public import SymPlGH.Paper.Section14RecordMoveShadedSpot

/-!
# The corners of the shaded bigon in its three cases (Lemma 14.9(a), proof of Lemma 14.23)

In each valid case of the shaded bigon (`SBCase.Valid`: both faces across the bigon inner, the first outer, the second
outer) the corners of the bigon have what the runs of the grafts use (`SbCorners.of_inner`, `SbCorners.of_out₁`,
`SbCorners.of_out₂`, `SbAt.bigonCorners`): a face across the bigon that is outer in the state is the outer face of the
record, listed from another dart. So in every case the removed crossings stand in blocks of the merged reading
(`SbAt.blocks`); a face after the move is the merged face or another face (`Record.sbF_faces_cases`), and the record
after the move with its forms keeps the invariants of the run (`SbAt.runInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A face after the move** is the merged face with the merged content, or another face. -/
theorem sbF_faces_cases (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ (r.sbF d ops).faces) :
    f = ((r.sbMerged d).1, (r.sbMerged d).2.1, (r.sbPipe d ops).contentOf 0) ∨ f ∈ r.sbOthers d := by
  have e : (r.sbF d ops).faces = (r.sb d).faces.modify
      (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
      (fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)) := rfl
  rw [e, sb_faces] at hf
  by_cases h : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · simp only [h, ↓reduceIte, modify_zero_content, List.mem_cons] at hf
    exact hf
  · simp only [h, ↓reduceIte] at hf
    have e' := modify_last_content (r.sbOthers d) (r.sbMerged d) ((r.sbPipe d ops).contentOf 0)
    rw [Nat.pred_eq_sub_one] at e'
    rw [e', List.mem_append, List.mem_singleton] at hf
    exact hf.symm

end Record

section Cases

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D} {e₀ : D} {pl : BBPlan D}

/-- A list with its two parts exchanged is a rotation of it. -/
theorem drop_append_take_rotate {α : Type} (l : List α) (k : ℕ) : ∃ j, l.drop k ++ l.take k = l.rotate j := by
  by_cases hk : k ≤ l.length
  · exact ⟨k, (List.rotate_eq_drop_append_take hk).symm⟩
  · refine ⟨0, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]
    simp

/-- **The outer face of the state through the outer face of the record**: a face piece of the normal form of the
lifted state is the outer face listed from another dart. -/
theorem sbFace_outer (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (k : List D → ℕ) {L : List D} (hL : Piece.face L ∈ st.pieces.map (Piece.rotateBy k)) :
    SbFace K r nm e st L := by
  rw [hp] at hL
  simp only [List.map_cons, List.map_nil, Piece.rotateBy, List.mem_singleton, Piece.face.injEq] at hL
  obtain ⟨j, hj⟩ := drop_append_take_rotate ds (k ds)
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hm⟩, -⟩, -⟩ := hd
  rw [hp] at hp₀
  simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀
  subst hp₀
  have hwhite : ∀ w ∈ ds, st.C.faceColour w = false :=
    uinv_face_white hu (L := ds) (List.mem_append_right _ (by rw [hp]; simp [facePieces]))
  refine ⟨ds, ⟨j, by rw [hL, hj]⟩, ⟨outer, by rw [hfaces]; exact List.mem_cons_self, _, _, hm⟩, hwhite, ?_⟩
  rw [hL, hj]
  exact (uinv_outer_cycle hu hp).rotate j

/-- **The corners of the bigon with both faces across it inner.** -/
theorem SbCorners.of_inner (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀)) (he : pl.e₁ = e₀) :
    SbCorners K r nm e st c e₀ pl := by
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, -⟩, ⟨w₂, hw₂, j₂, hW₂, -⟩⟩ := bbW_link hu hp spot e₀ dat
  obtain ⟨f₁, hf₁, hm₁⟩ := face_of_white hd hw₁
  obtain ⟨f₂, hf₂, hm₂⟩ := face_of_white hd hw₂
  exact
    { he := he
      cycX := inv₁.records.vertCycle (((st.liftAt c).bbNorm e₀).bbRx pl,
        pl.dsX ++ [pl.e₁, ((st.liftAt c).bbNorm e₀).bbRe₂ pl, ((st.liftAt c).bbNorm e₀).bbH₂ pl])
          (by rw [dat.verts]; exact List.mem_cons_self)
      cycY := inv₁.records.vertCycle (((st.liftAt c).bbNorm e₀).bbRy pl,
        pl.dsY ++ [((st.liftAt c).bbNorm e₀).bbE₂ pl, ((st.liftAt c).bbNorm e₀).bbRe₁ pl,
          ((st.liftAt c).bbNorm e₀).bbH₁ pl])
          (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRx := inv₁.root_black (v := ⟨((st.liftAt c).bbNorm e₀).bbRx pl, _, pl.Tx⟩)
        (by rw [dat.verts]; exact List.mem_cons_self)
      blackRy := inv₁.root_black (v := ⟨((st.liftAt c).bbNorm e₀).bbRy pl, _, pl.Ty⟩)
        (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRe₁ := dat.toBBCore.black_re₁ inv₁
      blackRe₂ := dat.toBBCore.black_re₂ inv₁
      face₁ := ⟨w₁.ds, ⟨j₁, hW₁⟩, ⟨f₁, hf₁, _, _, hm₁⟩,
        uinv_face_white hu (L := w₁.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₁)),
        (inv₁.records.whiteCycle _ dat.memW₁).1⟩
      face₂ := ⟨w₂.ds, ⟨j₂, hW₂⟩, ⟨f₂, hf₂, _, _, hm₂⟩,
        uinv_face_white hu (L := w₂.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₂)),
        (inv₁.records.whiteCycle _ dat.memW₂).1⟩ }

/-- A face record of the normal form of the lifted state that is not the default record is a white face of the
state listed from another dart. -/
theorem sbFace_white (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {w₀ : WRec D} (hw : w₀ ∈ (st.liftAt c).bbWs e₀)
    (hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) w₀.ds) : SbFace K r nm e st w₀.ds := by
  obtain ⟨w, hw', j, hj, -⟩ := bbWs_link st c e₀ hw
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw'
  exact ⟨w.ds, ⟨j, hj⟩, ⟨f, hf, _, _, hm⟩,
    uinv_face_white hu (L := w.ds) (List.mem_append_left _ (List.mem_map_of_mem hw')), hcyc⟩

/-- **The corners of the bigon with the first face across it outer.** -/
theorem SbCorners.of_out₁ (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (dat : BBOut₁ ((st.liftAt c).bbNormO₁ e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNormO₁ e₀)) (he : pl.e₁ = e₀) :
    SbCorners K r nm e st c e₀ pl := by
  have hW : ((st.liftAt c).bbNormO₁ e₀).whites = (st.liftAt c).bbW₂ e₀ :: (st.liftAt c).bbWRest₂ e₀ := rfl
  rw [dat.whites] at hW
  simp only [List.cons.injEq] at hW
  obtain ⟨h₂, -⟩ := hW
  have hm : (st.liftAt c).bbW₂ e₀ ∈ (st.liftAt c).bbWRest₁ e₀ := pick_mem_of_ne (by
    show (st.liftAt c).bbW₂ e₀ ≠ _
    rw [← h₂]; exact ne_bbWDflt (by simp))
  rw [← h₂] at hm
  have F₂ := sbFace_white hd hu (List.mem_filter.mp hm).1 (BBOut₁.cyc₂ inv₁ dat).1
  have F₁ : SbFace K r nm e st (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl]) :=
    sbFace_outer hd hu hp (bbTurn (st.liftAt c).S e₀) dat.piece
  exact
    { he := he
      cycX := inv₁.records.vertCycle (((st.liftAt c).bbNormO₁ e₀).bbRx pl,
        pl.dsX ++ [pl.e₁, ((st.liftAt c).bbNormO₁ e₀).bbRe₂ pl, ((st.liftAt c).bbNormO₁ e₀).bbH₂ pl])
          (by rw [dat.verts]; exact List.mem_cons_self)
      cycY := inv₁.records.vertCycle (((st.liftAt c).bbNormO₁ e₀).bbRy pl,
        pl.dsY ++ [((st.liftAt c).bbNormO₁ e₀).bbE₂ pl, ((st.liftAt c).bbNormO₁ e₀).bbRe₁ pl,
          ((st.liftAt c).bbNormO₁ e₀).bbH₁ pl])
          (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRx := inv₁.root_black (v := ⟨((st.liftAt c).bbNormO₁ e₀).bbRx pl, _, pl.Tx⟩)
        (by rw [dat.verts]; exact List.mem_cons_self)
      blackRy := inv₁.root_black (v := ⟨((st.liftAt c).bbNormO₁ e₀).bbRy pl, _, pl.Ty⟩)
        (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRe₁ := dat.toBBCore.black_re₁ inv₁
      blackRe₂ := dat.toBBCore.black_re₂ inv₁
      face₁ := F₁
      face₂ := F₂ }

/-- **The corners of the bigon with the second face across it outer.** -/
theorem SbCorners.of_out₂ (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (dat : BBOut₂ ((st.liftAt c).bbNormO₂ e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNormO₂ e₀)) (he : pl.e₁ = e₀) :
    SbCorners K r nm e st c e₀ pl := by
  have hW : ((st.liftAt c).bbNormO₂ e₀).whites = (st.liftAt c).bbW₁ e₀ :: (st.liftAt c).bbWRest₁ e₀ := rfl
  rw [dat.whites] at hW
  simp only [List.cons.injEq] at hW
  obtain ⟨h₁, -⟩ := hW
  have hm : (st.liftAt c).bbW₁ e₀ ∈ (st.liftAt c).bbWs e₀ := pick_mem_of_ne (by
    show (st.liftAt c).bbW₁ e₀ ≠ _
    rw [← h₁]; exact ne_bbWDflt (by simp))
  rw [← h₁] at hm
  have F₁ := sbFace_white hd hu hm (BBOut₂.cyc₁ inv₁ dat).1
  have F₂ : SbFace K r nm e st (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl]) :=
    sbFace_outer hd hu hp (bbTurn (st.liftAt c).S e₀) dat.piece
  exact
    { he := he
      cycX := inv₁.records.vertCycle (((st.liftAt c).bbNormO₂ e₀).bbRx pl,
        pl.dsX ++ [pl.e₁, ((st.liftAt c).bbNormO₂ e₀).bbRe₂ pl, ((st.liftAt c).bbNormO₂ e₀).bbH₂ pl])
          (by rw [dat.verts]; exact List.mem_cons_self)
      cycY := inv₁.records.vertCycle (((st.liftAt c).bbNormO₂ e₀).bbRy pl,
        pl.dsY ++ [((st.liftAt c).bbNormO₂ e₀).bbE₂ pl, ((st.liftAt c).bbNormO₂ e₀).bbRe₁ pl,
          ((st.liftAt c).bbNormO₂ e₀).bbH₁ pl])
          (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRx := inv₁.root_black (v := ⟨((st.liftAt c).bbNormO₂ e₀).bbRx pl, _, pl.Tx⟩)
        (by rw [dat.verts]; exact List.mem_cons_self)
      blackRy := inv₁.root_black (v := ⟨((st.liftAt c).bbNormO₂ e₀).bbRy pl, _, pl.Ty⟩)
        (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      blackRe₁ := dat.toBBCore.black_re₁ inv₁
      blackRe₂ := dat.toBBCore.black_re₂ inv₁
      face₁ := F₁
      face₂ := F₂ }

end Cases

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The corners of the bigon in its valid case.** -/
theorem bigonCorners (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) : SbCorners K r nm e st c e₀ k.pl := by
  have hst := OState.openInv_liftAt h.uinv h.pieces h.spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e₀ := h.bigon
  cases hv with
  | inner pl _ h₁ h₂ dat _ he =>
    exact SbCorners.of_inner h.den h.uinv h.pieces h.spot dat (hst.inv.bbNorm mv h.black h₁ h₂) he
  | out₁ pl _ h₁ h₂ dat _ _ _ _ _ he =>
    exact SbCorners.of_out₁ h.den h.uinv h.pieces dat (hst.inv.bbNormO₁ h.black h₁ h₂) he
  | out₂ pl _ h₁ h₂ dat _ _ _ _ _ he =>
    exact SbCorners.of_out₂ h.den h.uinv h.pieces dat (hst.inv.bbNormO₂ h.black h₁) he

/-- **The removed crossings stand in blocks of the merged reading before the normal forms**, in every case. -/
theorem blocks (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d) := by
  obtain ⟨k, hv⟩ := h.valid
  have C := h.bigonCorners hv
  exact C.closeBlocks_of h.den h.uinv h.run h.stage h.dart h.shape
    (Record.sb_reading₀_keySide_nodup h.run h.shape h.faceShape h.lt h.F_lt h.RR)
    (C.reading₀_stub_sides h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR)

/-- **The shaded bigon with its forms keeps the invariants of the run, with sound forms** (Lemma 14.9(a), proof of
Lemma 14.23), whichever face across the bigon is the outer face; the pipeline of the merged content keeps the
invariants through the contents. -/
theorem runInv (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) :
    RunInv K (r.sbF d ops) ∧ (r.sbF d ops).FormsSound K Kt ∧
      (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K) := by
  obtain ⟨k, hv⟩ := h.valid
  have C := h.bigonCorners hv
  have hblk := h.blocks
  have hG := (sbPipe_words_blocks hK hdim PL ops hrot M hbl h.run h.forms h.on h.faceShape h.shape h.R₁ h.R₂
    hblk).1
  refine ⟨Record.sbF_runInv_of h.run h.shape h.faceShape h.lt h.F_lt h.RR ops hG ?_, Record.sbF_formsSound ops hG,
    hG⟩
  intro f hf
  rcases Record.sbF_faces_cases r d ops hf with rfl | hf
  · exact C.F_merged_content h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR hK hdim PL ops
      hrot M hbl h.forms h.on h.R₁ h.R₂ hblk
  · unfold Record.sbOthers at hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    obtain ⟨hi, hi₁, hi₂⟩ := hi
    simp only [List.getD_eq_getElem _ _ hi]
    exact C.F_other_content h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR hblk hK ops hi
      hi₁ hi₂

end SbAt

end SymPlGH.Paper.Section14Record
