module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesFaceEntries
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvExprs
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch

/-!
# The contents of the faces after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

After the pass at `k` (`Record.passRec`) the old expression nodes keep their values (`passRec_contentMap_old`), and
the content of the face of `k` is the cup of the string of the moved stretch over the old content, placed at the
letter `passPos` where the moved items start (`passRec_cupContent`): the nested cups of the pieces are one cup
(`cupChain_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The old contents after the pass**: a node of the old expressions keeps its content. -/
theorem passRec_contentMap_old (hK : K.DetachedLocal) (hS : StageInv K letters r) (hs : PassSpot r k) {node : ℕ}
    (hn : node < r.exprs.length) : contentMap K (r.passRec k) node = contentMap K r node := by
  funext l
  simp only [contentMap]
  rw [nodeValue_extend hK (passRec_extends hS hs) hS.backward hS.exprsBelow node hn]

/-- **The content of the face of `k` after the pass**: at an index list cut after the letter `passPos` into `u` and
`v` of the letters of the pieces, the cup of `u` against `v` times the old content at the rest. -/
theorem passRec_cupContent (hK : K.DetachedLocal) (hS : StageInv K letters r) (hs : PassSpot r k)
    (pre u v c : List ℕ) (hpre : pre.length = r.passPos k)
    (hu : u.length = nodesLetters (r.passRec k).program (r.passPn k)) (hv : v.length = u.length) :
    contentMap K (r.passRec k) (cupChainTop (r.passPn k) (r.passCupFace k).2.2 r.exprs.length) (pre ++ u ++ v ++ c) =
      cupLen u.length (u ++ v) * contentMap K r (r.passCupFace k).2.2 (pre ++ c) := by
  obtain ⟨hm, -⟩ := passCupFace_mem hs.face_k
  obtain ⟨its, hl, -⟩ := hS.contentItems _ hm
  have hc : (r.passCupFace k).2.2 < r.exprs.length := lt_of_exprLegs_some hl
  have hfz := hs.fz_ne
  have hchain : ∀ j (hj : j < (r.passPn k).length), ∃ hi : r.exprs.length + j < (r.passRec k).exprs.length,
      (r.passRec k).exprs[r.exprs.length + j] = .placeCup (r.passPn k)[j]
        (chainBase (r.passCupFace k).2.2 r.exprs.length j)
        (r.passPos k + nodesLetters (r.passRec k).program ((r.passPn k).take j)) := by
    intro j hj
    have hlen : (cupChain (r.passWs k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length).length =
        (r.passPn k).length := length_cupChain _ _ _ _ _
    have hi : r.exprs.length + j < (r.passRec k).exprs.length := by
      rw [passRec_exprs hfz]; simp [hlen]; omega
    refine ⟨hi, ?_⟩
    simp only [passRec_exprs hfz, passRec_program hfz]
    rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [getElem_cupChain]
    rfl
  have hval := cupChain_value K (r.passRec k) (r.passPn k) _ _ _ hc hchain (r.passPn k).length le_rfl pre u v c hpre
    (by rw [hu, List.take_length]) hv
  simp only [contentMap]
  rw [cupChainTop_eq_chainBase, hval, nodeValue_extend hK (passRec_extends hS hs) hS.backward hS.exprsBelow _ hc]

end SymPlGH.Paper.Section14Record
