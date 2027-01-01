module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassSame
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRec

/-!
# The record of a placed cup with the sides of its crossing exchanged (Theorem 14.10, `Clearing`; Lemma 14.23)

The record of a placed cup with its crossing by the direct passage (`Record.cupWrap`) reads the near side after the
moved items and the far side where they were. Exchanging the two sides of the new crossing and inverting its passage
(`Record.passFlipped`) is an exchange of sides (`Record.FlipItems`, `passFlipped_flip`), which keeps the runs of the
diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pass

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

variable {s : Record} {fa fW : ℕ} {Ra Rw : List RItem} {c' K₀ Y : ℕ}

/-- **Exchanging the two sides of the new crossing of the record of a placed cup.** -/
theorem passFlipped_flip (hK : K₀ ∉ (Record.crossingInvs s).map Prod.fst) :
    Record.FlipItems [K₀] (s.cupWrap fa fW Ra Rw c' K₀ Y) (s.passFlipped fa fW Ra Rw c' K₀ Y) where
  program := rfl
  exprs := rfl
  forms := rfl
  faces := rfl
  crossings x := by rw [passFlipped_cross, Record.cupWrap_cross]
  readouts x := by rw [passFlipped_reads, Record.cupWrap_reads]
  invs κ := by
    have hsplit : Record.crossingInvs s =
        (s.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI ++ s.stretchTrees.flatMap RTree.crossingsKI := by
      unfold Record.crossingInvs; rw [Record.trees_split, List.flatMap_append]
    have hA : K₀ ∉ ((s.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI).map Prod.fst := by
      intro h; apply hK; rw [hsplit, List.map_append]; exact List.mem_append_left _ h
    rw [passFlipped_invs, Record.cupWrap_invs]
    unfold Record.stretchTrees
    rw [lookup_mid _ _ _ hA, lookup_mid _ _ _ hA]
    split
    · next h => subst h; simp
    · next h =>
      simp only [List.mem_singleton, h, ite_false]
      cases (List.lookup κ _) <;> rfl


/-- **From the record of the placed cup to the record after a pass by a new crossing**: the runs of the diagram and the
cover of the faces go along the exchange of the sides of the new crossing and the change of order of the trees. -/
theorem passTail {letters : List ℕ} {r : Record} {k : ℕ} (hS : StageInv K letters r) (hs : PassSpot r k)
    (hSP : StageInv K letters (r.passRec k)) (hf : r.passFresh k = true) {fa fW : ℕ} {Ra Rw : List RItem} {c' : ℕ}
    (H : r.PassReadings k fa fW Ra Rw c')
    (hK : r.passKey k ∉ (Record.crossingInvs (r.passGrown k)).map Prod.fst)
    (h2 : PlusRunInvW Cat K ((r.passGrown k).cupWrap fa fW Ra Rw c' (r.passKey k) (r.passNode k)) ∧
      FaceCover Cat K ((r.passGrown k).cupWrap fa fW Ra Rw c' (r.passKey k) (r.passNode k))) :
    PlusRunInvW Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k) := by
  have hFI := passFlipped_flip (s := r.passGrown k) (fa := fa) (fW := fW) (Ra := Ra) (Rw := Rw) (c' := c')
    (Y := r.passNode k) hK
  have hR3 := (Record.FlipItems.runLink (Cat := Cat) (K := K) hFI).plusRunInvW h2.1
  have hF3 : FaceCover Cat K ((r.passGrown k).passFlipped fa fW Ra Rw c' (r.passKey k) (r.passNode k)) := by
    refine faceCover_of_same hFI.same (fun s => (s.1, flipSideCode [r.passKey k] s.1 s.2.1, s.2.2)) ?_
      (fun f => hFI.readingSlots (Cat := Cat) f) h2.2
    intro q _ _ κ c sd hso
    exact ⟨κ, flipSideCode [r.passKey k] κ c, sd,
      (hFI.side_block (Cat := Cat) (K := K) (q := q) (κ := κ) (c := c) (off := sd.1) (rev := sd.2)).mpr hso,
      fun _ _ => rfl⟩
  have hM := passFlipped_sameDiagramM (Cat := Cat) (K := K) hS hs hSP hf H
  refine ⟨hM.plusRunInvWM hR3, hM.faceCoverM (fun f => ?_) hF3⟩
  unfold Record.exprLegs
  rw [← passFlipped_faceContent H f]
  rfl

end Pass

end SymPlGH.Paper.Section14Record
