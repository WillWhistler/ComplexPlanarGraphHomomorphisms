module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedCases

/-!
# The merged face after the shaded bigon is matched (Lemma 14.9(a), proof of Lemma 14.23)

The merged face of the record after the shaded bigon with its forms is matched by the merged face of the state after
the move (`FaceMatch`): its darts list it, its entries read the legs of the record's entries (`SbAt.merged_entries`),
its reading is the record's reading, and its map at every valid index list is the merged content, which agrees with
the content of the closings (`SbAt.merged_agree`). When both faces across the bigon are inner the merged face is the
first inner white face of the state (`SbAt.merged_match_white`); otherwise it is the outer face
(`SbAt.merged_match_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem readingLegs_length_sb (r : Record) (nm : Naming) :
    ∀ its : List RItem, (readingLegs r.program nm its).length = (its.flatMap r.itemWord).length
  | [] => rfl
  | it :: its => by
    have ih := readingLegs_length_sb r nm its
    simp only [readingLegs, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    congr 1
    rw [itemWord_length]
    unfold RItem.legs
    rw [length_names]

theorem forall₂_diag_sb {α : Type} {R : α → α → Prop} {l : List α} (h : List.Forall₂ R l l) : ∀ x ∈ l, R x x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := (List.forall₂_iff_get.mp h).2 i hi hi
  simpa using this

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The merged face after the move, its parts**: its darts list the merged face of the state, its entries read the
record's entries, its reading is the record's reading, which reads the legs of the closings, every valid index list
is a labelling of these legs, and the merged content at it is the content of the closings. -/
theorem merged_match_core (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    (hLm : pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∈
      (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces)
    (hLmF : pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∈
      (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces) :
    dartsOf e' (r.sbMergedF d ops).1 =
        pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∧
      List.Forall₂ (fun (ww : k.Dart × k.Dart) (its : List RItem) =>
          (k.final Kt).frame.dc.entry ww.1 ww.2 =
            (readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) its).map Sum.inl)
        ((dartsOf e' (r.sbMergedF d ops).1).zip
          ((dartsOf e' (r.sbMergedF d ops).1).rotate ((dartsOf e' (r.sbMergedF d ops).1).length - 1)))
        (r.sbMergedF d ops).2.1 ∧
      (k.final Kt).frame.dc.reading (pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂)) =
        (readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (Record.faceReading (r.sbMergedF d ops))).map Sum.inl ∧
      readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (Record.faceReading (r.sbMergedF d ops)) =
        readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1 ∧
      (∀ l : List ℕ, Valid K.A.dim ((readingLegs (r.sbF d ops).program
          (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (Record.faceReading (r.sbMergedF d ops))).map
            (k.final Kt).ltr) l →
        ∃ ℓ : ℕ → ℕ, (readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (Record.faceReading (r.sbMergedF d ops))).map ℓ = l ∧
          ∀ n ∈ readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (Record.faceReading (r.sbMergedF d ops)), ℓ n < K.A.dim (st.ltr n).1) ∧
      ∀ l : List ℕ, l.length = (readingLegs (r.sbF d ops).program
          (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (Record.faceReading (r.sbMergedF d ops))).length →
        contentMap K (r.sbF d ops) (r.sbMergedF d ops).2.2 l = (nodeValue K (r.sb d) (r.sbCl d).2.2).f l [] := by
  set Lm := pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) with hLmdef
  set nm' := sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  set ls := readingLegs (r.sbF d ops).program nm' (Record.faceReading (r.sbMergedF d ops)) with hlsd
  have hD := h.merged_dartsOf hv ops e' he'
  obtain ⟨hFL, -, -⟩ := h.merged_cases laws hK hv
  have hent := h.merged_entries laws hv ops (h.graftIn hv) hLm hFL
  have hrd : (k.final Kt).frame.dc.reading Lm = ls.map Sum.inl := by
    rw [reading_of_entries _ _ _ hent]
    rfl
  have hl0 : ls = readingLegs (r.sb d).program nm' (r.sbCl d).2.1 := by
    have := congrArg itemLegs hrd
    rw [itemLegs_map_inl] at this
    rw [← this]
    exact hFL
  have hUf := (hv.final_spec laws h.uinv h.pieces h.spot h.bigon h.black).1
  have hnd : ls.Nodup := by
    have := uinv_reading_legs_nodup hUf hLmF
    have e₁ : itemLegs ((k.final Kt).deco.reading Lm) = ls := by
      show itemLegs ((k.final Kt).frame.dc.reading Lm) = _
      rw [hrd, itemLegs_map_inl]
    rw [e₁] at this
    exact this
  have hltr : (k.final Kt).ltr = st.ltr := SBCase.Valid.final_ltr hv
  refine ⟨hD, by rw [hD]; exact hent, hrd, hl0, fun l hl => ?_, fun l hl => ?_⟩
  · have hlen : l.length = ls.length := by have := hl.length_eq; simpa using this.symm
    obtain ⟨ℓ, hℓ⟩ := exists_map_eq_sb hnd hlen
    refine ⟨ℓ, hℓ, fun n hn => ?_⟩
    rw [← hℓ, hltr] at hl
    unfold Valid at hl
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hl
    exact forall₂_diag_sb hl n hn
  · have hag := h.merged_agree hK hdim PL ops hrot M hbl
    have C := h.bigonCorners hv
    obtain ⟨-, htgt⟩ := C.F_merged_content h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt h.RR
      hK hdim PL ops hrot M hbl h.forms h.on h.R₁ h.R₂ h.blocks
    have htl : l.length = (nodeValue K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0)).tgt.length := by
      rw [htgt, hl, hlsd, readingLegs_length_sb]
      rfl
    exact hag.2 l htl

/-- **The merged face after the shaded bigon, both faces across it inner**, is matched by the first inner white face
of the state after the move. -/
theorem merged_match_white (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    (hin : ¬ (st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)))) :
    ∃ w' rest', (k.final Kt).whites = w' :: rest' ∧
      FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
        (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.sbMergedF d ops) w'.ds w'.R
        ((k.final Kt).frame.dc.reading w'.ds) := by
  obtain ⟨-, -, hW⟩ := h.merged_cases laws hK hv
  obtain ⟨w', rest', hw, hds, hLm, hval⟩ := hW hin
  have hLmF : pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∈
      (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
    rw [hw, ← hds]; exact List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)
  obtain ⟨hD, hent, hrd, hl0, hvalid, hcont⟩ := h.merged_match_core laws hK hdim PL ops hrot M hbl hv e' he'
    (List.mem_append_left _ hLm) hLmF
  refine ⟨w', rest', hw, hent, 0, 0, by rw [hD, hds, List.rotate_zero], by rw [hds, hrd, List.rotate_zero],
    fun l hl => ?_⟩
  obtain ⟨ℓ, rfl, hb⟩ := hvalid l hl
  rw [List.rotate_zero, hcont _ (by simp), hl0]
  rw [hl0] at hb
  exact hval ℓ hb

/-- **The merged face after the shaded bigon, a face across it outer**, is matched by the outer face of the state
after the move. -/
theorem merged_match_outer (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z)))
    (hout : st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) :
    ∃ ds₀, (k.final Kt).pieces = [.face ds₀] ∧
      FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
        (k.final Kt).frame.dc.entry (k.final Kt).ltr (r.sbMergedF d ops) ds₀ (k.final Kt).outerMap
        (k.final Kt).frame.outerReading := by
  obtain ⟨-, hO, -⟩ := h.merged_cases laws hK hv
  obtain ⟨hpS, hval⟩ := hO hout
  set Lm := pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) with hLmdef
  have hpF : (k.final Kt).pieces = [.face Lm] := by
    rw [show k.final Kt = (k.next Kt).strip.clean₃ Kt from rfl, (clean₃_kept Kt _).2.2.1]; exact hpS
  have hLmF : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
    rw [hpF]; refine List.mem_append_right _ ?_; simp [facePieces, hLmdef]
  obtain ⟨hD, hent, hrd, hl0, hvalid, hcont⟩ := h.merged_match_core laws hK hdim PL ops hrot M hbl hv e' he'
    (List.mem_append_right _ (by rw [hpS]; simp [facePieces, hLmdef])) hLmF
  set ls := readingLegs (r.sbF d ops).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
    (Record.faceReading (r.sbMergedF d ops)) with hlsd
  set t := ((k.final Kt).deco.reading Lm).idxOf (Sum.inr markOne) + 1 with ht
  have hor : (k.final Kt).frame.outerReading = (ls.map Sum.inl).rotate t := by
    rw [OState.outerReading_face hpF]
    unfold afterMark
    have : (k.final Kt).deco.reading Lm = ls.map Sum.inl := hrd
    rw [← this]
  refine ⟨Lm, hpF, hent, 0, t, by rw [hD, List.rotate_zero], hor, fun l hl => ?_⟩
  obtain ⟨ℓ, rfl, hb⟩ := hvalid l hl
  rw [hcont _ (by simp)]
  have hil : itemLegs (k.final Kt).frame.outerReading = ls.rotate t := by
    rw [hor, ← List.map_rotate, itemLegs_map_inl]
  have hv' := hval ℓ (by rw [← hl0]; exact hb)
  rw [hil, List.map_rotate, ← hl0] at hv'
  exact hv'

end SbAt

end SymPlGH.Paper.Section14Record
