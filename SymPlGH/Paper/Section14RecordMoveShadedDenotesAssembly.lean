module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedMatch
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesOtherOuter
public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases

/-!
# The record after the shaded bigon describes the state after it (Lemma 14.9(a), proof of Lemma 14.23)

A face across the bigon is the outer face of the state exactly when it is the first face of the record
(`SbAt.outer_iff`). The faces of the record after the move with its forms are matched by the faces of the state after
the move: the merged face by the merged face, the faces away from the bigon by the faces they become, and the outer
face by the outer face (`SbAt.faces_field`). With the darts, trees, fringes, letters, readouts, legs and corners, the
record after the move describes the state after the move (`SbAt.denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **A face across the bigon is outer exactly when it is the first face of the record.** -/
theorem outer_iff (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    (st.OuterP (st.S.right e₀) ↔ r.graph.sbQ d ∈ (r.faces.getD 0 ([], [], 0)).1) ∧
    (st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) ↔
      r.graph.sbP d ∈ (r.faces.getD 0 ([], [], 0)).1) ∧
    (r.graph.sbQ d ∈ (r.faces.getD 0 ([], [], 0)).1 ↔ faceOf r (r.graph.sbQ d) = 0) ∧
    (r.graph.sbP d ∈ (r.faces.getD 0 ([], [], 0)).1 ↔ faceOf r (r.graph.sbP d) = 0) := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hm₀⟩, -⟩, -⟩ := h.den
  have hds : ds₀ = ds := by
    have := h.pieces
    rw [hp₀] at this
    simpa using this
  rw [hds] at hm₀
  obtain ⟨-, j, -, hdsj, -⟩ := hm₀
  have hg0 : r.faces.getD 0 ([], [], 0) = outer := by rw [hfaces]; rfl
  have h0 : 0 < r.faces.length := by rw [hfaces]; simp
  have hmemO : ∀ x : D, st.OuterP x ↔ (e x).val ∈ outer.1 := by
    intro x
    show OuterListed (facePieces st.pieces) x ↔ _
    rw [h.pieces]
    simp only [OuterListed, facePieces, List.mem_singleton, exists_eq_left]
    rw [hdsj, List.mem_rotate]
    exact ⟨mem_face_of_dartsOf e, mem_dartsOf_sb e⟩
  obtain ⟨hQv, hPv⟩ := h.corner_vals
  rw [hg0]
  refine ⟨by rw [hmemO, hQv], by rw [hmemO, hPv], ⟨fun hq => ?_, fun hq => ?_⟩, ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · exact (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h0 h.faceShape.i₁_lt
      (by rw [hg0]; exact hq) h.faceShape.q_mem).symm
  · have := h.faceShape.q_mem
    unfold Record.sbF₁ at this
    rw [hq, hg0] at this
    exact this
  · exact (sb_face_idx_unique (ds := Prod.fst) h.run.facesNodup.1 ([], [], 0) h0 h.faceShape.i₂_lt
      (by rw [hg0]; exact hq) h.faceShape.p_mem).symm
  · have := h.faceShape.p_mem
    unfold Record.sbF₂ at this
    rw [hq, hg0] at this
    exact this

/-- **The faces of the record after the shaded bigon with its forms are matched by the faces of the state after the
move**: the first by the outer face, the others, in some order, by the inner white faces. -/
theorem faces_field (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    ∃ outer inner, (r.sbF d ops).faces = outer :: inner ∧
      (∃ ds₀, (k.final Kt).pieces = [.face ds₀] ∧
        FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
          (k.final Kt).frame.dc.entry (k.final Kt).ltr outer ds₀ (k.final Kt).outerMap
          (k.final Kt).frame.outerReading) ∧
      ∃ ws : List (WRec k.Dart), ws.Perm (k.final Kt).whites ∧
        List.Forall₂ (fun f (w : WRec k.Dart) =>
          FaceMatch K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
            (k.final Kt).frame.dc.entry (k.final Kt).ltr f w.ds w.R ((k.final Kt).frame.dc.reading w.ds)) inner ws := by
  have hfit : ∀ t ∈ (r.sbF d ops).rtrees, t.ReadoutsFit (r.sbF d ops).program :=
    (h.runInv hK hdim PL ops hrot M hbl).1.fit
  have hden := h.den
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hm₀⟩, -⟩, -⟩ := hden
  have hds : ds₀ = ds := by
    have := h.pieces
    rw [hp₀] at this
    simpa using this
  rw [hds] at hm₀
  have hg0 : r.faces.getD 0 ([], [], 0) = outer := by rw [hfaces]; rfl
  obtain ⟨hQo, hPo, hQ0, hP0⟩ := h.outer_iff
  rw [hg0] at hQo hPo hQ0 hP0
  obtain ⟨ws₀, hws₀, hF⟩ := h.other_faces_match hK hv laws ops hfit e' he' hfaces
  by_cases hout : st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))
  · have hI0 : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 := hout.imp (fun h' => hQ0.mp (hQo.mp h')) (fun h' => hP0.mp (hPo.mp h'))
    have hpo : decide (r.graph.sbQ d ∉ outer.1 ∧ r.graph.sbP d ∉ outer.1) = false := by
      rcases hout with h' | h'
      · simp [hQo.mp h']
      · simp [hPo.mp h']
    rw [Record.sbF_faces_eq, if_pos hI0, Record.sbOthers_eq h.run h.faceShape, hfaces, List.filter_cons, hpo]
    rw [if_pos hout, List.drop_zero] at hws₀
    exact ⟨r.sbMergedF d ops, _, rfl, h.merged_match_outer laws hK hdim PL ops hrot M hbl hv e' he' hout,
      ws₀, hws₀, hF⟩
  · have h₁ : ¬ st.OuterP (st.S.right e₀) := fun h' => hout (.inl h')
    have h₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀)) := fun h' => hout (.inr h')
    have hI0 : ¬ (r.sbI₁ d = 0 ∨ r.sbI₂ d = 0) := by
      rintro (h' | h')
      · exact h₁ (hQo.mpr (hQ0.mpr h'))
      · exact h₂ (hPo.mpr (hP0.mpr h'))
    have hpo : decide (r.graph.sbQ d ∉ outer.1 ∧ r.graph.sbP d ∉ outer.1) = true := by
      simp only [decide_eq_true_eq]
      exact ⟨fun h' => h₁ (hQo.mpr h'), fun h' => h₂ (hPo.mpr h')⟩
    rw [Record.sbF_faces_eq, if_neg hI0, Record.sbOthers_eq h.run h.faceShape, hfaces, List.filter_cons, hpo]
    simp only [if_true, List.map_cons, List.cons_append]
    rw [if_neg hout] at hws₀
    have h0 : 0 < r.faces.length := by rw [hfaces]; simp
    have hf0 : r.faces[0] = outer := by simp [hfaces]
    have hm' : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.faces[0]) ds st.outerMap st.frame.outerReading := by
      rw [hf0]; exact hm₀
    obtain ⟨hpF, hFM⟩ := h.outer_match_inner hK hv laws ops hfit e' he' h₁ h₂ h0 hm'
    rw [hf0] at hFM
    obtain ⟨w', rest', hw, hFMm⟩ := h.merged_match_white laws hK hdim PL ops hrot M hbl hv e' he' hout
    rw [hw, List.drop_succ_cons, List.drop_zero] at hws₀
    refine ⟨r.sbFi d outer, _, rfl, ⟨_, hpF, hFM⟩, ws₀ ++ [w'], ?_, List.rel_append hF (.cons hFMm .nil)⟩
    rw [hw]
    exact (List.perm_append_singleton w' ws₀).trans (hws₀.cons w')

/-- **The record after the shaded bigon with its forms describes the state after the move** (proof of
Lemma 14.23). -/
theorem denotes (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) :
    Denotes Kt K (r.sbF d ops) (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (k.final Kt) := by
  obtain ⟨e', he', hL, hR, hsh, hcol, hcn⟩ := h.after_darts hv ops
  obtain ⟨hlet, hlegs, hcor⟩ := h.after_fields laws hv ops
  exact ⟨h.den.1, ⟨e', hL, hR, hsh, hcol, hcn, h.after_verts hv ops e' he', fun y => h.after_fringes hv ops e' he' y,
    Denotes.faces_of_piece (h.faces_field laws hK hdim PL ops hrot M hbl hv e' he')⟩, hlet, h.after_readouts laws hv ops, hlegs, hcor⟩

end SbAt

end SymPlGH.Paper.Section14Record
