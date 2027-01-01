module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxItemsNamed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadouts

/-!
# The runs of the shaded doubled leaf: the facts of the record before the box for its tree (Lemma
14.39(d))

A tree whose nodes lie on a program and whose readout leaves are split there has its slots on the program
(`slotOK_of_split`). So the closed tree of the leaf has its slots on the program after the move
(`Record.slTreeRec_slotOK`). At a record of the run where the shaded doubled leaf applies, with its readout leaves
split, the record before the box has the facts that put the closed tree of the leaf into the box
(`slPreBox_link_inputs`): the re-rooted tree at its place, the two darts of the bigon distinct, distinct keys, its
items naming crossings and readout leaves, and the slots of the closed tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

mutual
/-- **A tree on the program with split readout leaves has its slots on the program.** -/
theorem slotOK_of_split {S : Record} : ∀ t : RTree, t.NodesBelow S.program.length → t.ReadoutsSplit S.program →
    SlotOK S t
  | .equality cs, hb, hs => slotOKF_of_split cs hb (fun o ho => hs o (by simpa [RTree.readoutLeaves] using ho))
  | .crossing _ _ _ c, hb, hs =>
      ⟨hb.1, slotOK_of_split c hb.2 (fun o ho => hs o (by simpa [RTree.readoutLeaves] using ho))⟩
  | .readout k w p dd, _, hs => by
      show p < S.program.length ∧ ReadoutShape S.program dd p
      exact hs (k, w, p, dd) (by simp [RTree.readoutLeaves])
  | .corner _, _, _ => trivial

/-- A forest on the program with split readout leaves has its slots on the program. -/
theorem slotOKF_of_split {S : Record} : ∀ cs : RForest, cs.NodesBelow S.program.length →
    (∀ o ∈ cs.readoutLeaves, o.2.2.1 < S.program.length ∧ ReadoutShape S.program o.2.2.2 o.2.2.1) → SlotOKF S cs
  | .nil, _, _ => trivial
  | .cons t rest, hb, hs =>
      ⟨slotOK_of_split t hb.1 (fun o ho => hs o (by simp [RForest.readoutLeaves, ho])),
        slotOKF_of_split rest hb.2 (fun o ho => hs o (by simp [RForest.readoutLeaves, ho]))⟩
end

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} (R : Record) {d : ℕ}

/-- **The closed tree of the leaf has its slots on the program after the move.** -/
theorem slTreeRec_slotOK (hI : RunInv K r) (hR : r.ReadoutsSplit) (hext : ∃ more, R.program = r.slProgram d ++ more) :
    SlotOK (r.slTreeRec ops R d) (r.slTu₀ d) := by
  obtain ⟨more, hm⟩ := hext
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hP : (r.slTreeRec ops R d).program = R.program := rfl
  have hle : (r.slProgram d).length ≤ (r.slTreeRec ops R d).program.length := by
    rw [hP, hm, List.length_append]; omega
  have hsplit : ∀ u ∈ r.trees, u.ReadoutsSplit (r.slTreeRec ops R d).program := by
    intro u hu
    rw [hP, hm, hms, List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR u hu)
  cases hs : r.graph.slSide d
  · rw [Record.slTu₀_side_false r d hs]
    exact slotOK_of_split _ (RTree.nodesBelow_le hle _ (Record.sl_slTx_below hI d))
      (RTree.readoutsSplit_of_sub hsplit (r.slTx_readouts_mem d))
  · rw [Record.slTu₀_side_true r d hs]
    exact slotOK_of_split _ (RTree.nodesBelow_le hle _ (Record.sl_slTy_below hI d))
      (RTree.readoutsSplit_of_sub hsplit (r.slTy_readouts_mem d))

end Record

section Row

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The facts of the record before the box for the closed tree of the leaf**, at a record of the run where the
shaded doubled leaf applies, with its readout leaves split. -/
theorem slPreBox_link_inputs (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedLeaf d) (hR : r.ReadoutsSplit) (hop : shadedLeafOpAt ops test scale r d = some r') :
    (r.sbRrTrees d)[r.slTuIdx d]? =
        some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2) ∧
      r.graph.sbE₁ d ≠ r.graph.sbE₂ d ∧
      ((r.slPreBox ops r' d).trees.flatMap RTree.keys).Nodup ∧
      (∀ f, f < (r.slPreBox ops r' d).faces.length →
        ∀ it ∈ Record.faceReading ((r.slPreBox ops r' d).faces.getD f ([], [], 0)),
        (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems (r.slPreBox ops r' d)) ∨
          (it.side = none ∧ ∃ p d', (it.key, p, d') ∈ Record.readoutItems (r.slPreBox ops r' d))) ∧
      SlotOK (r.slTreeRec ops r' d) (r.slTu₀ d) := by
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨Ms, hread, hMs⟩ := Record.slW_split hI hWE
  have hmemW : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨r.slW d, hWE.W_mem, (faceReading_mem_iff _ _).mp hit⟩
  have hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems := by
    intro it hit
    apply hmemW
    rw [hread]
    have : it ∈ Ms ++ r.slY₀ d := by
      rw [hMs]; simp only [List.mem_append] at hit ⊢; tauto
    simp only [List.mem_append] at this ⊢; tauto
  obtain ⟨⟨more, hmore, -⟩, -⟩ := shadedLeafOp_grows ops test scale hop
  exact ⟨Record.slPreBox_idx h, sl_sbE_ne hde hu hA, Record.slPreBox_keys_nodup ops r' hI h,
    Record.slPreBox_items_named ops r' hI h hWE.W_lt hseg, Record.slTreeRec_slotOK ops r' hI hR ⟨more, hmore⟩⟩

end Row

end SymPlGH.Paper.Section14Record
