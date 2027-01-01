module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafAt

/-!
# The invariants of the run after the shaded doubled leaf, away from the final digon (Lemma 14.9(b), proof of
Lemma 14.23)

At a record of the run where the shaded doubled leaf applies away from the final digon, the record after the move
keeps the invariants of the run with sound forms and a program on the listed letters (`SlAt.runInv_nonfinal`), the
merged reading of `W` and the readings of the other faces merging to the strings after the move
(`sl_mergedWords`, `sl_otherWords`); the box of the closed tree of the leaf, the closed tree before its
normal form, the parts of `W`, the block and the output list of the box come from the state the record describes.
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

/-- The block `S_u B` of `W` merges to the entries of `V`, away from the final digon. -/
theorem blockCoarse (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) :
    r.SLBlockCoarse d := by
  have hs := h.stageInv
  have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
  have hdeg := sl_deg_of_final h.den hf'
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  have ha : Applies r .shadedLeaf (e y).val := by rw [h.dart]; exact h.applies
  rw [← h.dart]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK
      (fun it hit => hmem it (by simp [hit]))
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK
      (fun it hit => hmem it (by simp [hit]))
  | ly pl he fresh move₁ dat =>
    obtain ⟨-, hK, -, -, -, -, hmem, -⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK
      (fun it hit => hmem it (by simp [hit]))
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, hK, -, -, -, hmem, -⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact sl_blockCoarse h.den h.uinv h.run hs h.move h.black ha h.valid hK
      (fun it hit => hmem it (by simp [hit]))
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

/-- **The record after the shaded doubled leaf, away from the final digon, keeps the invariants of the run with sound
forms and a program on the listed letters**. -/
theorem runInv_nonfinal (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    RunInv K r' ∧ r'.FormsSound K Kt ∧ ∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p) := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hMW : r.SLMergedWords r' d ops scale N :=
    sl_mergedWords ops test scale ops scale N h.den h.uinv hrun h.stageInv h.applies hf hop
  have hS4 : r.SLOtherWords r' d := sl_otherWords ops test scale h.den h.uinv hrun h.stageInv h.applies hf hop
  have hiW := (slFaceShape_of_denotes h.den h.uinv hrun h.applies hf).W_lt
  obtain ⟨T, hT₁, hT₂⟩ := h.W_split laws hcp hf
  obtain ⟨ht, hbank, hsrc, hnat, hgen, hitems, htgt, hl, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨ht₀, hc₀, hc₀', hk, hmine⟩ := h.tu₀_facts
  have hcoarse := h.blockCoarse laws hcp hf
  have hCf := Record.sl_cfineString hrun d
  have htrees := shadedLeafOp_runInv_trees ops test scale h.den h.uinv hrun h.applies hop
  obtain ⟨hR, hFS⟩ := shadedLeafOp_runInv_nonfinal hK hdim PL ops hrot M hbl scale N nm hrun h.forms h.on hiW hT₁ hT₂
    ht hbank hsrc hnat hgen (fun _ => hitems) (fun _ => htgt) hl (fun _ => hDet) hU ht₀ hc₀ hc₀' hk hmine hcoarse
    test hop hf hN hCf hMW hS4 htrees
  refine ⟨hR, hFS, ?_⟩
  obtain ⟨Vf, hS2, hVf, hst, hclose, -⟩ := hMW
  obtain ⟨hG, -, -⟩ := Record.slScratchF_nonfinal (letters := letters) hK hdim PL ops hrot M hbl scale N nm hrun
    h.forms h.on hiW hT₁ hT₂ ht hbank hsrc hnat hgen (fun _ => hitems) (fun _ => htgt) hl (fun _ => hDet) hU ht₀ hc₀
    hc₀' hk hmine hcoarse Vf hCf hS2 hVf hst hclose
  exact (shadedLeafOp_gstate_nonfinal ops test scale hop hf hN hiW hG).1.on

end SlAt

end SymPlGH.Paper.Section14Record
