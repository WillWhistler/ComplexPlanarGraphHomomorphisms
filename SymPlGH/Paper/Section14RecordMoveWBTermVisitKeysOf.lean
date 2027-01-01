module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermVacVerts

/-!
# The unshaded bigon on records: the data of the visit read from the record (Theorem 14.10, `The diagram`)

When the stack of the deleted `Q` is not empty, the tree of the vertex of `φ i` carries one crossing by the passage just
above the leaf of the deleted corner (`VisitShape`, `StackShape`); the data of the visit read from the record
(`Record.wbVisitKeys`) are its key and node, its legs are the sides of the stack, and a stack stands on that stem
(`wbVisitKeys_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem stackA_eq_stackFirst : ∀ ps : StripStack, stackA ps = stackFirst ps
  | [] => rfl
  | (W, a, b) :: ps => by rw [stackFirst_cons, ← stackA_eq_stackFirst ps]; rfl

theorem stackB_eq_stackSecond : ∀ ps : StripStack, stackB ps = stackSecond ps
  | [] => rfl
  | (W, a, b) :: ps => by
    simp only [stackB, stackSecond, List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [stackB_eq_stackSecond ps]
    rfl

theorem stackWord_rec_eq_open : ∀ ps : StripStack, stackWord ps = SymPlGH.Decision.Even.Open.stackWord ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [SymPlGH.Decision.Even.Open.stackWord_cons, ← stackWord_rec_eq_open ps]; rfl

theorem RTree.crossAt_crossing_corner (κ p : ℕ) (b : Bool) (k : ℕ) :
    (RTree.crossing κ p b (.corner k)).crossAt k = some (κ, p, b) := by
  simp [RTree.crossAt, RTree.cornerName?]

/-- **The data of the visit read from the record.** -/
theorem wbVisitKeys_spec {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {S : PermutationSystem Dt}
    (hL : ∀ x, (e (S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (S.right x)).val = r.graph.right.getD (e x) 0)
    (hrnd : (r.vertexTrees.map Prod.fst).Nodup) {d : Dt} {kb kz : ℕ} {ps : StripStack} (hps : stackWord ps ≠ [])
    (hvsh : VisitShape r (e d).val (e (facePerm S d)).val kb kz ps)
    (hsh : StackShape r nm (e (facePerm S d)).val kb ps) :
    (r.wbVisitKeys (e d).val).i = (e d).val ∧
      r.stemQ (e d).val = .crossing (r.wbVisitKeys (e d).val).kQ (r.wbVisitKeys (e d).val).PQ false (.corner kb) ∧
      r.program.word (r.wbVisitKeys (e d).val).PQ = SymPlGH.Decision.Even.Open.stackWord ps ∧
      (∃ w ∈ r.vertexTrees, ∃ rest : RForest, w.1 = (e (facePerm S d)).val ∧
        (w.2 = .equality (.cons (.crossing (r.wbVisitKeys (e d).val).kQ (r.wbVisitKeys (e d).val).PQ false
            (.corner kb)) rest) ∨
          (w.2 = .crossing (r.wbVisitKeys (e d).val).kQ (r.wbVisitKeys (e d).val).PQ false (.corner kb) ∧
            rest = .nil))) ∧
      names nm (r.wbVisitKeys (e d).val).kQ nearSide 0 (r.program.word (r.wbVisitKeys (e d).val).PQ).length =
        stackFirst ps ∧
      names nm (r.wbVisitKeys (e d).val).kQ farSide 0 (r.program.word (r.wbVisitKeys (e d).val).PQ).length =
        stackSecond ps ∧
      r.hasQ (e d).val = true ∧
      (r.wbVisitKeys (e d).val).b = r.visitKeyBound := by
  obtain ⟨⟨T, hRS, hST⟩, -⟩ := hvsh
  obtain ⟨κ, p, hT, hwp⟩ := hST.2 hps
  subst hT
  obtain ⟨w, hw, hw1, -, -, hcr⟩ := hsh
  obtain ⟨κ', p', inv, hca, -, hnear, hfar⟩ := hcr hps
  have hF : r.graph.F (e d).val = (e (facePerm S d)).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    unfold DartCode.L DartCode.R
    rw [← hR d, ← hL (S.right d)]
    rfl
  have htw : r.wbTreeAt (e (facePerm S d)).val = w.2 := by rw [← hw1]; exact Record.wbTreeAt_eq hrnd hw
  have hstem : r.stemQ (e d).val = .crossing κ p false (.corner kb) := by
    unfold Record.stemQ
    rw [hF]
    rcases hRS with h | ⟨rest, h⟩ <;> rw [h]
  have hV := Record.wbVisitKeys_of_crossing hstem
  have hcross : w.2.crossAt kb = some (κ, p, false) := by
    rcases hRS with h | ⟨rest, h⟩
    · rw [← htw, h]; exact RTree.crossAt_crossing_corner κ p false kb
    · rw [← htw, h]
      simp [RTree.crossAt, RForest.crossAt, RTree.cornerName?]
  rw [hca] at hcross
  simp only [Option.some.injEq, Prod.mk.injEq] at hcross
  obtain ⟨rfl, -, -⟩ := hcross
  rw [hV]
  have hlen : (r.program.word p).length = (stackWord ps).length := by rw [hwp]
  refine ⟨rfl, hstem, hwp.trans (stackWord_rec_eq_open ps), ?_, ?_, ?_, ?_, rfl⟩
  · rcases hRS with h | ⟨rest, h⟩
    · exact ⟨w, hw, .nil, hw1, Or.inr ⟨by rw [← htw, h], rfl⟩⟩
    · exact ⟨w, hw, rest, hw1, Or.inl (by rw [← htw, h])⟩
  · simp only; rw [hlen, hnear, stackA_eq_stackFirst]
  · simp only; rw [hlen, hfar, stackB_eq_stackSecond]
  · rw [Record.hasQ_eq, hstem]

end SymPlGH.Paper.Section14Record
