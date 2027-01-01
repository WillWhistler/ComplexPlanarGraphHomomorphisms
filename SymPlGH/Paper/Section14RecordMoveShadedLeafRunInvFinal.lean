module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafHubBox
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWDigon
public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvAt

/-!
# The invariants of the run after the shaded doubled leaf in the final digon (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the case of the move is the final digon (`SlAt.digon_case`):
`W` is the outer face of two darts `right y`, `left y`. The face `W` of the record splits into its parts, the block
merges to the entries of `V` and the content left by the leaf to the entries of the hub's closed tree; with the boxes
of the closed trees of the leaf and of the hub, the record after the move keeps the invariants of the run with sound
forms (`SlAt.runInv_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **In the final digon with the tip on the shore `R`, the case is the final digon**: `u` on the shore `R`, a black
leaf petal, and `W` the outer face `right y, left y` of the normal form of the lift. -/
theorem digon_case (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    BLBase k.S₀ k.pl k.s ∧
      Piece.face [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] ∈ k.S₀.pieces := by
  have hd0 := h.dart
  subst hd0
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨-, hks⟩ := SLCase.Valid.hub_root h.valid h.den h.uinv h.applies
  rw [hside] at hks
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have he1y : k.pl.e₁ = SymPlGH.Decision.Even.Open.facePerm st.S y := by
    apply e.injective; apply Fin.ext
    rw [he1, hF]
    show (if r.graph.shore.getD (e y).val false then r.graph.F (e y).val else (e y).val) = _
    have : r.graph.shore.getD (e y).val false = true := hside
    rw [this]; rfl
  have hfy : st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    apply e.injective; apply Fin.ext
    rw [hL, hL, hR]
    unfold DartCode.slFinal at hfin
    exact of_decide_eq_true hfin
  have h2 : st.S.left (st.S.left k.pl.e₁) = k.pl.e₁ := by
    rw [he1y]; show st.S.left (st.S.left (st.S.left (st.S.right y))) = st.S.left (st.S.right y)
    rw [hfy]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat => exact absurd hks Bool.noConfusion
  | lxo pl he fresh move₁ dat w L hWo => exact absurd hks Bool.noConfusion
  | ly pl he fresh move₁ dat => exact (LYCore.not_two inv dat.toLYCore h2).elim
  | lyo pl he fresh move₁ dat w L hWo => exact (LYCore.not_two inv dat h2).elim
  | lyd pl he fresh move₁ dat => exact ⟨dat.toBL, dat.piece⟩

/-- **The record after the shaded doubled leaf in the final digon keeps the invariants of the run with sound forms
and a program on the listed letters**, the tip on the shore `R`. -/
theorem runInv_final (laws : KitLaws Kt letters decs)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    RunInv K r' ∧ r'.FormsSound K Kt ∧ ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p) := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  obtain ⟨ht, hbank, hsrc, hnat, hgen, hitems, htgt, hl, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨ht₀, hc₀, hc₀', hk, hmine⟩ := h.tu₀_facts
  obtain ⟨hth, hbank', hsrc', hnat', hgen', hitems', htgt', hl', hDet', hU'⟩ := h.hub_box laws hBF hfin hside hN'
  obtain ⟨hth₀, hh₀, hh₀', hkh, hmineh⟩ := h.th₀_facts hfin hside
  have hCf := Record.sl_cfineString hrun d
  have htrees := shadedLeafOp_runInv_trees ops test scale h.den h.uinv hrun h.applies hop
  -- the face `W` in the final digon
  have hiW : faceOf r (r.graph.L d) < r.faces.length := by
    have inv₁ := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
    have hk0 := SLCase.Valid.S₀_eq h.valid
    obtain ⟨hS, -, -, -, hUy⟩ := SLCase.Valid.base h.valid
    have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
    have hW : [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] ∈
        k.S₀.whites.map (·.ds) ++ facePieces k.S₀.pieces := List.mem_append_right _ (mem_facePieces hWd)
    obtain ⟨cyc, -⟩ := inv₁.white_face hW
    have hstep : SymPlGH.Decision.Even.Open.facePerm k.S₀.S (k.S₀.S.right (k.S₀.blU k.pl k.s)) =
        k.S₀.blR k.pl k.s := by
      have := cyc.2.2 0 (by simp)
      simpa using this
    have hrR : k.S₀.blR k.pl k.s = st.S.left y := by
      rw [← hstep, hS, hUy]
      show st.S.left (st.S.right (st.S.right y)) = _
      rw [hpair]
    have hpS : k.S₀.pieces = [Piece.face (ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds))] := by
      rw [hk0, blNorm_pieces_lift, h.pieces, pieces_rotateBy_face]
    have hW₀ : [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] =
        ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
      rw [hpS] at hWd; simpa using hWd
    have hLy : st.S.left y ∈ ds := by
      have hm : st.S.left y ∈ ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
        rw [← hW₀, hrR]; simp
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_of_mem_drop hm
      · exact List.mem_of_mem_take hm
    obtain ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩ := h.den.2.1.2.2.2.2.2.2.2
    have hds : ds = ds₀ := by rw [h.pieces] at hp₀; simpa using hp₀
    subst hds
    obtain ⟨-, j₀, -, hds₀, -⟩ := hmO
    have h₁ : (e (st.S.left y)).val ∈ outer.1 := by
      rw [hds₀, List.mem_rotate] at hLy
      exact mem_face_of_dartsOf e hLy
    have hfO : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
    have hLd : r.graph.L d = (e (st.S.left y)).val := by rw [← h.dart]; exact (h.den.2.1.1 y).symm
    rw [hLd]
    exact (faceOf_getD hrun.facesNodup.1 hfO h₁).2
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, p2, p3, hrho, -, -, -, hmem, -, T, hT₁, hT₂⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  have hcoarse := sl_blockCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid p2
    (fun it hit => hmem it (by simp [hit]))
  have hS5 := sl_digonCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid hfin hrho p3
    (fun it hit => hmem it (by simp [hit]))
  obtain ⟨hR, hFS⟩ := shadedLeafOp_runInv_final hK hdim PL ops hrot M hbl scale N nm hrun h.forms h.on hiW hT₁ hT₂
    ht hbank hsrc hnat hgen (fun _ => hitems) (fun _ => htgt) hl (fun _ => hDet) hU ht₀ hc₀ hc₀' hk hmine hcoarse hCf
    hS5 N' hth hbank' hsrc' hnat' hgen' (fun _ => hitems') (fun _ => htgt') hl' (fun _ => hDet') hU' hth₀ hh₀ hh₀' hkh
    hmineh test hop hfin hN hN' htrees
  refine ⟨hR, hFS, ?_⟩
  obtain ⟨hG, hW, -⟩ := Record.slScratchF_final (letters := letters) hK hdim PL ops hrot M hbl scale N nm hrun h.forms
    h.on hiW hT₁ hT₂ ht hbank hsrc hnat hgen (fun _ => hitems) (fun _ => htgt) hl (fun _ => hDet) hU ht₀ hc₀ hc₀' hk
    hmine hcoarse hCf hS5 N' hth hbank' hsrc' hnat' hgen' (fun _ => hitems') (fun _ => htgt') hl' (fun _ => hDet') hU'
    hth₀ hh₀ hh₀' hkh hmineh
  exact (shadedLeafOp_gstate_final ops test scale hop hfin hN hN' hG hW).1.on

end SlAt

end SymPlGH.Paper.Section14Record
