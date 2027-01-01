module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafHoldsAt
public import SymPlGH.Paper.Section14RecordMoveShadedFacesInnerW

/-!
# The darts of the merged face after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, the face `W` across the leaf is, in the normal form of the lifted state, listed as
`right y, left y, w, L` from the mate of the tip, inner or outer as `W` is an inner or the outer face of the record;
the record's face listed to end at `L d` has the darts `w, L, right y, left y` and reads, dart by dart, the entries
of the state (`SlAt.W_listing`, `SlAt.W_endAt`). The darts `w, L` survive the move, and the merged face of the
record after the move lists them (`SlAt.merged_dartsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem dartsOf_map_e_sl {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ L : List Dt, dartsOf e (L.map fun x => (e x).val) = L
  | [] => rfl
  | x :: L => by
    have ih := dartsOf_map_e_sl e L
    simp only [List.map_cons, dartsOf, List.filterMap_cons, (e x).isLt, ↓reduceDIte] at ih ⊢
    rw [ih]
    simp

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- The mate of the tip and the corner of the leaf in the normal form of the lift. -/
theorem corners_eq (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {w : D} {L : List D}
    (cyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S) (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L)) :
    k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y ∧ k.S₀.blR k.pl k.s = st.S.left y := by
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h.valid
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hrU : k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y := by rw [hS, hU]
  refine ⟨hrU, ?_⟩
  have hstep : SymPlGH.Decision.Even.Open.facePerm k.S₀.S (k.S₀.S.right (k.S₀.blU k.pl k.s)) = k.S₀.blR k.pl k.s := by
    have := cyc.2.2 0 (by simp)
    simpa using this
  rw [← hstep, hrU, hS]
  show st.S.left (st.S.right (st.S.right y)) = _
  rw [hpair]

/-- The mate of the tip lies in the outer face of the record exactly when `W` is the outer face. -/
theorem W_outer_iff (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    {outer : List ℕ × List (List RItem) × ℕ} {inner : List (List ℕ × List (List RItem) × ℕ)}
    (hfaces : r.faces = outer :: inner) (hmO : FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds st.outerMap
      st.frame.outerReading) :
    st.S.right y ∈ ds → faceOf r (r.graph.L d) = 0 := by
  intro hy
  have hFS := slFaceShape_of_denotes h.den h.uinv h.run h.applies hf
  have hR := h.den.2.1.2.1
  have hRW : r.graph.R d ∈ (r.slW d).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    exact List.mem_rotate.mp (show r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 by rw [hM]; simp)
  obtain ⟨-, j₀, -, hds₀, -⟩ := hmO
  have h₁ : (e (st.S.right y)).val ∈ outer.1 := by
    rw [hds₀, List.mem_rotate] at hy
    exact mem_face_of_dartsOf e hy
  rw [hR, h.dart] at h₁
  have h0 : 0 < r.faces.length := by rw [hfaces]; simp
  exact (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h0 hFS.W_lt
    (by rw [hfaces]; exact h₁) hRW).symm

/-- A white face of the state holding the mate of the tip is matched by an inner face of the record of index
`faceOf r (L d)`, which is not `0`. -/
theorem inner_ne (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    {wl : WRec D} (hwl : wl ∈ st.whites) (hy : st.S.right y ∈ wl.ds) : faceOf r (r.graph.L d) ≠ 0 := by
  have hd0 := h.dart
  subst hd0
  obtain ⟨outer, inner, hfaces, -, wo, hperm, hF⟩ := h.den.2.1.2.2.2.2.2.2.2
  have hidx := sl_white_index h.den h.uinv h.run h.applies hf hfaces hF
  obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hwl)
  have := (hidx i hi).mp (by rw [hwi]; simpa [listHas] using hy)
  omega

/-- **The face `W` in the normal form of the lift**, away from the final digon: listed from the mate of the tip as
`right y, left y, w, L`, a face of the state matched by a face of the record; inner (then `W` is not the outer face
of the record) or the outer piece (then it is). -/
theorem W_listing (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) :
    ∃ (w : D) (L : List D) (f : List ℕ × List (List RItem) × ℕ) (ds₀ : List D) (R₀ : List ℕ → ℂ)
      (rd₀ : List SymPlGH.Decision.Even.Open.Item),
      f ∈ r.faces ∧ FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀ ∧
      (∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j) ∧
      IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S) (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∧
      k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y ∧ k.S₀.blR k.pl k.s = st.S.left y ∧
      ((faceOf r (r.graph.L d) ≠ 0 ∧ ∃ (R : List ℕ → ℂ) (restW : List (WRec D)),
          k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) ∨
        (faceOf r (r.graph.L d) = 0 ∧
          Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces)) := by
  have inv₁ := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hk0 := SLCase.Valid.S₀_eq h.valid
  have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
  have hdeg := sl_deg_of_final h.den hf'
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv₁ hdeg
  -- the inner case
  have inner : ∀ {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)},
      k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW →
      ∃ (f : List ℕ × List (List RItem) × ℕ) (ds₀ : List D) (R₀ : List ℕ → ℂ)
        (rd₀ : List SymPlGH.Decision.Even.Open.Item),
        f ∈ r.faces ∧ FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀ ∧
        (∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j) ∧
        IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S) (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∧
        k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y ∧ k.S₀.blR k.pl k.s = st.S.left y ∧
        faceOf r (r.graph.L d) ≠ 0 := by
    intro w L R restW hW
    have hmem : (⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ : WRec D) ∈ k.S₀.whites := by
      rw [hW]; exact List.mem_cons_self
    have cyc := (inv₁.records.whiteCycle _ (List.mem_map_of_mem (f := fun w : WRec D => w.ds) hmem)).1
    obtain ⟨hrU, hrR⟩ := h.corners_eq cyc
    have hmem' := hk0 ▸ hmem
    obtain ⟨wl, hwl, j, hj, -⟩ := blWhites_link (st.liftAt c) y k.s hmem'
    have hwl' : wl ∈ st.whites := hwl
    obtain ⟨f, hf₀, hm⟩ := face_of_white h.den hwl'
    have hj' : st.S.right y :: st.S.left y :: w :: L = wl.ds.rotate j := by
      rw [← hrU, ← hrR]
      have : k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L =
          ((st.liftAt c).blNorm y k.s).S.right (((st.liftAt c).blNorm y k.s).blU k.pl k.s) ::
            ((st.liftAt c).blNorm y k.s).blR k.pl k.s :: w :: L := by rw [hk0]
      rw [this]; exact hj
    have hy : st.S.right y ∈ wl.ds := List.mem_rotate.mp (by rw [← hj']; exact List.mem_cons_self)
    exact ⟨f, wl.ds, wl.R, _, hf₀, hm, ⟨j, hj'⟩, cyc, hrU, hrR, h.inner_ne hf hwl' hy⟩
  -- the outer case
  have outer : ∀ {w : D} {L : List D},
      Piece.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∈ k.S₀.pieces →
      ∃ (f : List ℕ × List (List RItem) × ℕ) (ds₀ : List D) (R₀ : List ℕ → ℂ)
        (rd₀ : List SymPlGH.Decision.Even.Open.Item),
        f ∈ r.faces ∧ FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀ ∧
        (∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j) ∧
        IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S) (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L) ∧
        k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y ∧ k.S₀.blR k.pl k.s = st.S.left y ∧
        faceOf r (r.graph.L d) = 0 := by
    intro w L hWo
    have hW := BLBase.memW_outer hWo
    obtain ⟨cyc, -⟩ := inv₁.white_face hW
    obtain ⟨hrU, hrR⟩ := h.corners_eq cyc
    obtain ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩ := h.den.2.1.2.2.2.2.2.2.2
    have hds : ds = ds₀ := by
      rw [h.pieces] at hp₀; simpa using hp₀
    subst hds
    have hfO : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
    have hpS : k.S₀.pieces = [Piece.face (ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds))] := by
      rw [hk0, blNorm_pieces_lift, h.pieces, pieces_rotateBy_face]
    have hW₀ : k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L =
        ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
      rw [hpS] at hWo; simpa using hWo
    have hrot : ∃ j, st.S.right y :: st.S.left y :: w :: L = ds.rotate j := by
      refine ⟨blTurn (st.S.right y) ds, ?_⟩
      have e₁ : st.S.right y :: st.S.left y :: w :: L =
          ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
        rw [← hW₀, hrU, hrR]
      rw [e₁, List.rotate_eq_drop_append_take]
      unfold blTurn; split
      · exact (List.idxOf_lt_length_of_mem ‹_›).le
      · omega
    have hy : st.S.right y ∈ ds := by
      obtain ⟨j, hj⟩ := hrot
      exact List.mem_rotate.mp (by rw [← hj]; exact List.mem_cons_self)
    exact ⟨outer, ds, st.outerMap, _, hfO, hmO, hrot, cyc, hrU, hrR, h.W_outer_iff hf hfaces hmO hy⟩
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := inner dat.whites
    exact ⟨_, _, f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, .inl ⟨h₇, _, _, dat.whites⟩⟩
  | ly pl he fresh move₁ dat =>
    obtain ⟨f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := inner dat.whites
    exact ⟨_, _, f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, .inl ⟨h₇, _, _, dat.whites⟩⟩
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := outer hWo
    exact ⟨_, _, f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, .inr ⟨h₇, hWo⟩⟩
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := outer hWo
    exact ⟨_, _, f, ds₀, R₀, rd₀, h₁, h₂, h₃, h₄, h₅, h₆, .inr ⟨h₇, hWo⟩⟩
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

/-- **The face `W` read to end at `L d`**, from a listing `right y, left y, w, L` matched by a face `f` of the record:
`W` is `f`, `L d` is the corner of the leaf, the listing has the darts `w, L, right y, left y`, entry by entry the
entries of the state, and the merged darts before the move are those of `w, L`. -/
theorem W_endAt (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {w : D} {L : List D}
    {f : List ℕ × List (List RItem) × ℕ} {ds₀ : List D} {R₀ : List ℕ → ℂ}
    {rd₀ : List SymPlGH.Decision.Even.Open.Item} (hf : f ∈ r.faces)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀)
    (hrot : ∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j) :
    r.graph.L d = (e (st.S.left y)).val ∧ r.slW d = f ∧
      (endAt r.program (r.slW d) (r.graph.L d)).1 =
        (w :: L ++ [st.S.right y, st.S.left y]).map (fun x => (e x).val) ∧
      List.Forall₂ (fun (ww : D × D) (its : List RItem) =>
          st.frame.dc.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
        ((w :: L ++ [st.S.right y, st.S.left y]).zip
          ((w :: L ++ [st.S.right y, st.S.left y]).rotate ((w :: L ++ [st.S.right y, st.S.left y]).length - 1)))
        (endAt r.program (r.slW d) (r.graph.L d)).2.1 ∧
      r.slDarts d = (w :: L).map (fun x => (e x).val) ∧
      (w :: L ++ [st.S.right y, st.S.left y]).Nodup := by
  have hrun := h.run
  have hLd : r.graph.L d = (e (st.S.left y)).val := by rw [← h.dart]; exact (h.den.2.1.1 y).symm
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hrun.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hrun.facesNodup.1).1 f hf
  have hlen : f.2.1.length = f.1.length := hrun.facesNodup.2.2 f hf
  have hW' : ∃ j, w :: L ++ [st.S.right y, st.S.left y] = ds₀.rotate j := by
    obtain ⟨j, hj⟩ := hrot
    refine ⟨j + 2, ?_⟩
    rw [← List.rotate_rotate, ← hj]
    simp [List.rotate_cons_succ]
  have hmemL : st.S.left y ∈ ds₀ := by
    obtain ⟨j, hj⟩ := hrot
    exact List.mem_rotate.mp (by rw [← hj]; simp)
  have hbi : (e (st.S.left y)).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hmemL
    exact mem_face_of_dartsOf e hmemL
  obtain ⟨hget, -⟩ := faceOf_getD hrun.facesNodup.1 hf hbi
  have hW : r.slW d = f := by unfold Record.slW; rw [hLd]; exact hget
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program hW' (x := st.S.left y) (by
    rw [show w :: L ++ [st.S.right y, st.S.left y] = (w :: L ++ [st.S.right y]) ++ [st.S.left y] by simp,
      List.getLast?_concat])
  have hg1 : (endAt r.program f (e (st.S.left y)).val).1 =
      (w :: L ++ [st.S.right y, st.S.left y]).map fun x => (e x).val := by
    rw [← hD]
    exact (dartsOf_val_norm e _ (fun i hi => hlt i (List.mem_rotate.mp hi))).symm
  have hnd : (w :: L ++ [st.S.right y, st.S.left y]).Nodup := by
    have hndD : (dartsOf e (endAt r.program f (e (st.S.left y)).val).1).Nodup :=
      nodup_dartsOf e (fun i hi => hlt i (List.mem_rotate.mp hi)) (List.nodup_rotate.mpr hndf)
    rw [hD] at hndD; exact hndD
  refine ⟨hLd, hW, by rw [hW, hLd, hg1], by rw [hW, hLd]; exact hent, ?_, hnd⟩
  unfold Record.slDarts
  rw [hW, hLd, hg1, show w :: L ++ [st.S.right y, st.S.left y] = (w :: L ++ [st.S.right y]) ++ [st.S.left y] by simp,
    List.map_append, List.map_singleton, List.dropLast_concat, List.map_append, List.map_singleton,
    List.dropLast_concat]

/-- **The darts `w, L` of `W` survive the shaded doubled leaf.** -/
theorem W_surv (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {w : D}
    {L : List D} (hW : (endAt r.program (r.slW d) (r.graph.L d)).1 =
      (w :: L ++ [st.S.right y, st.S.left y]).map (fun x => (e x).val))
    (hnd : (w :: L ++ [st.S.right y, st.S.left y]).Nodup) :
    ∀ x ∈ w :: L, (∃ z, (k.move₁.cut k.S₀.C).flag z = x) ∧ ubKeep r.graph d (e x) = true := by
  have hFS := slFaceShape_of_denotes h.den h.uinv h.run h.applies hf
  have hkeep := SLCase.Valid.keep_iff h.valid h.den
  intro x hx
  have hxW : (e x).val ∈ (r.slW d).1 := by
    have : (e x).val ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 := by
      rw [hW]; exact List.mem_map_of_mem (List.mem_append_left _ hx)
    exact List.mem_rotate.mp this
  have hRy : r.graph.R d = (e (st.S.right y)).val := by rw [← h.dart]; exact (h.den.2.1.2.1 y).symm
  have hLy : r.graph.L d = (e (st.S.left y)).val := by rw [← h.dart]; exact (h.den.2.1.1 y).symm
  have hne : ∀ z, z ∈ [st.S.right y, st.S.left y] → (e x).val ≠ (e z).val := by
    intro z hz he
    have hxz : x = z := e.injective (Fin.ext he)
    subst hxz
    exact (List.nodup_append.mp hnd).2.2 x hx x hz rfl
  have hk : ubKeep r.graph d (e x) = true := by
    rw [ubKeep_iff, hFS.RF]
    refine ⟨fun e₁ => (hFS.bigon_out _ hFS.W_mem).1 (e₁ ▸ hxW), fun e₁ => (hFS.bigon_out _ hFS.W_mem).2 (e₁ ▸ hxW),
      fun e₁ => hne (st.S.right y) (by simp) (by rw [e₁, hRy]), fun e₁ => hne (st.S.left y) (by simp) (by rw [e₁, hLy])⟩
  have hk' : ubKeep r.graph (e y) (e x) = true := by
    have := h.dart; rw [← this] at hk; exact hk
  exact ⟨(hkeep x).2 hk', hk⟩

/-- **The merged face after the shaded doubled leaf lists the surviving darts `w, L` of `W`.** -/
theorem slMerged_dartsOf (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    {w : D} {L : List D} (hW : (endAt r.program (r.slW d) (r.graph.L d)).1 =
      (w :: L ++ [st.S.right y, st.S.left y]).map (fun x => (e x).val))
    (hnd : (w :: L ++ [st.S.right y, st.S.left y]).Nodup) (hD : r.slDarts d = (w :: L).map (fun x => (e x).val))
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)
    (N : ℕ) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    dartsOf e' (r.slMerged ops scale d N).1 = pullList (k.move₁.cut k.S₀.C).flag (w :: L) := by
  have hsv := h.W_surv hf hW hnd
  have hkeep := SLCase.Valid.keep_iff h.valid h.den
  have hd0 := h.dart
  have hkeep' : ∀ x : D, (∃ z, (k.move₁.cut k.S₀.C).flag z = x) ↔ ubKeep r.graph d (e x) = true := by
    rw [← hd0]; exact hkeep
  have hm1 : (r.slMerged ops scale d N).1 = (r.slDarts d).map (rankBelow (ubKeep r.graph d)) := rfl
  have hdarts : ∀ i ∈ r.slDarts d, i < r.graph.count ∧ ubKeep r.graph d i = true := by
    intro i hi
    rw [hD] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact ⟨(e x).isLt, (hsv x hx).2⟩
  have hLD := dartsOf_rank e e' (k.move₁.cut k.S₀.C).flag (rankBelow (ubKeep r.graph d)) he' (ubKeep r.graph d)
    hkeep' (r.slDarts d) hdarts
  have hval : dartsOf e (r.slDarts d) = w :: L := by rw [hD]; exact dartsOf_map_e_sl e _
  rw [hval, ← pullList_map_of_surv (k.move₁.cut k.S₀.C).flag (fun x hx => (hsv x hx).1)] at hLD
  rw [hm1]
  exact List.map_injective_iff.mpr (k.move₁.cut k.S₀.C).flag.injective hLD

end SlAt

end SymPlGH.Paper.Section14Record
