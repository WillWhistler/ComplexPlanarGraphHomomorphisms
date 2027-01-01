module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvFinal
public import SymPlGH.Paper.Section14RecordMoveShadedLeafScratchRetBox

/-!
# The box of the hub through the contents of the scratch record, in the final digon (proof of Lemma 14.23, `Boxes`)

In the final digon, read at its tip on the shore `R`, the content left by the leaf spells the entries of the contour
of the closed tree of the hub, one entry each (`Record.slScratchF_rf₃`, `Record.SLDigonCoarse`); the box of the hub
(`Record.slBoxH`) is then a new first face on the scratch record spelling the duals of these entries backwards, one
entry each, with the content left by the leaf one face further (`SlAt.hubBox_scratch`, from `sl_retireBox_chain`).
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

set_option maxHeartbeats 2000000 in
/-- **The box of the hub on the scratch record** (see the head of the file). -/
theorem hubBox_scratch (laws : KitLaws Kt letters decs)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (Record.slScratch (([], [], 0) ::
        (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).faces)
        0 (r.slForms₀ d ++ [(r.slRf₃ ops scale d N).2]) (slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
          (r.slStubs d) (r.slTh₀ d).contour none (r.slRf₃ ops scale d N))).GState
        K Kt letters (kbank K) (kgen K) ∧
      (Record.slScratch (([], [], 0) ::
        (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).faces)
        0 (r.slForms₀ d ++ [(r.slRf₃ ops scale d N).2]) (slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
          (r.slStubs d) (r.slTh₀ d).contour none (r.slRf₃ ops scale d N))).FaceW K 0
        ((r.slTh₀ d).contour.map fun x =>
          WordNode.dualWord (crossWord (r.slRf₃ ops scale d N).1.program x.1 x.2)).reverse ∧
      (Record.slScratch (([], [], 0) ::
        (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).faces)
        0 (r.slForms₀ d ++ [(r.slRf₃ ops scale d N).2]) (slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N'
          (r.slStubs d) (r.slTh₀ d).contour none (r.slRf₃ ops scale d N))).FaceW K 1
        ((r.slTh₀ d).contour.map fun x => crossWord (r.slRf₃ ops scale d N).1.program x.1 x.2) ∧
      (∃ more, (slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d)
          (r.slTh₀ d).contour none (r.slRf₃ ops scale d N)).1.program = (r.slRf₃ ops scale d N).1.program ++ more) ∧
      ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slRf₃ ops scale d N).1.program.length := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  obtain ⟨ht, hbank, hsrc, hnat, hgen, hitems, htgt, hl, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨ht₀, hc₀, hc₀', hk, hmine⟩ := h.tu₀_facts
  obtain ⟨hth, hbank', hsrc', hnat', hgen', hitems', htgt', hl', hDet', hU'⟩ := h.hub_box laws hBF hfin hside hN'
  obtain ⟨hth₀, hh₀, hh₀', hkh, hmineh⟩ := h.th₀_facts hfin hside
  have hCf := Record.sl_cfineString hrun d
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
  obtain ⟨g₃, f₃, ⟨m₃, hm₃⟩, -⟩ := Record.slScratchF_rf₃ (letters := letters) hK hdim PL ops hrot M hbl scale N nm hrun
    h.forms h.on hiW hT₁ hT₂ ht hbank hsrc hnat hgen (fun _ => hitems) (fun _ => htgt) hl (fun _ => hDet) hU ht₀ hc₀
    hc₀' hk hmine hcoarse hCf
  obtain ⟨hρ, B, hB₁, hB₂⟩ := hS5
  rw [hρ, List.append_nil] at f₃
  rw [← hB₁] at f₃
  have f₃c := f₃.coarsen
  rw [hB₂] at f₃c
  have hF₀ : 0 < (r.slScratchF (e y).val).length := by simp [Record.slScratchF]
  have hlen₃ : (r.slProgram (e y).val).length ≤ (r.slRf₃ ops scale (e y).val N).1.program.length := by rw [hm₃]; simp
  have hdet : ∀ more : WordProgram, K.detached (r.slHubTree (e y).val) (r.slProgram (e y).val ++ more) N' =
      K.detached (r.slHubTree (e y).val) (r.slProgram (e y).val) N' := fun more =>
    hK _ _ more N' (Record.sl_norm_y hrun (e y).val shadedKit₀ false).backward hth
  have hinw : ∀ x ∈ dualItems ((r.slHubTree (e y).val).contour.map fun x => Item.node x.1 x.2),
      x.InProgram (r.slRf₃ ops scale (e y).val N).1.program ∧
      x.word (r.slRf₃ ops scale (e y).val N).1.program = x.word (r.slProgram (e y).val) := fun x hx =>
    ⟨by rw [hm₃]; exact (hl' x hx).1.append m₃, by rw [hm₃]; exact Item.word_append _ _ x (hl' x hx).1⟩
  have hiw : itemsWord (r.slRf₃ ops scale (e y).val N).1.program
      (dualItems ((r.slHubTree (e y).val).contour.map fun x => Item.node x.1 x.2)) =
      itemsWord (r.slProgram (e y).val) (dualItems ((r.slHubTree (e y).val).contour.map fun x => Item.node x.1 x.2)) := by
    rw [hm₃]; exact itemsWord_append_prog _ _ _ fun x hx => (hl' x hx).1
  have hcw₃ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < (r.slProgram (e y).val).length) →
      itemsString (r.slRf₃ ops scale (e y).val N).1.program L = itemsString (r.slProgram (e y).val) L :=
    fun L hL => by rw [hm₃]; exact itemsString_grow_sl _ _ L hL
  have hW : (Record.slScratch (r.slScratchF (e y).val) 0 (r.slForms₀ (e y).val) (r.slRf₃ ops scale (e y).val N)).FaceW
      K 0 ((r.slTh₀ (e y).val).contour.map (fun x => crossWord (r.slRf₃ ops scale (e y).val N).1.program x.1 x.2) ++
        []) := by
    rw [List.append_nil]
    have e' : (r.slTh₀ (e y).val).contour.map (fun x => crossWord (r.slRf₃ ops scale (e y).val N).1.program x.1 x.2) =
        (r.slTh₀ (e y).val).contour.map (fun x => crossWord (r.slProgram (e y).val) x.1 x.2) :=
      List.map_congr_left fun x hx => by rw [hm₃]; exact crossWord_append_sl _ (hh₀ x hx) _
    rw [e']; exact f₃c
  obtain ⟨g₄, f₄, f₄', hp₄⟩ := sl_retireBox_chain hK hdim PL ops M hbl scale (!r.graph.slSide (e y).val)
    (r.slHubTree (e y).val) (r.slTh₀ (e y).val) N' (r.slStubs (e y).val) (r.slTh₀ (e y).val).contour nm hF₀
    (rf := r.slRf₃ ops scale (e y).val N) g₃ hW
    (fun x hx => lt_of_lt_of_le (hh₀ x hx) hlen₃)
    (RTree.nodesBelow_mono hlen₃ _ hth) hbank' (by rw [hm₃, hdet]; exact hsrc') (by rw [hm₃, hdet]; exact hnat')
    (by rw [hm₃, hdet]; exact hgen') (fun _ => hitems') (fun hu => by rw [hiw, hm₃, hdet]; exact htgt')
    (fun x hx => ⟨(hinw x hx).1, by rw [(hinw x hx).2]; exact (hl' x hx).2⟩)
    (fun hu => by rw [hiw, hcw₃ _ hh₀']; exact hDet') hU'
    (RTree.nodesBelow_mono hlen₃ _ hth₀) (fun x hx => lt_of_lt_of_le (hh₀ x hx) hlen₃)
    (fun x hx => lt_of_lt_of_le (hh₀' x hx) hlen₃) hkh hmineh (List.append_nil _).symm rfl none
    (fun C hC => by cases hC)
  refine ⟨g₄, ?_, ?_, hp₄, fun x hx => lt_of_lt_of_le (hh₀ x hx) hlen₃⟩
  · simpa [slCoutWords] using f₄
  · simpa using f₄'

end SlAt

end SymPlGH.Paper.Section14Record
