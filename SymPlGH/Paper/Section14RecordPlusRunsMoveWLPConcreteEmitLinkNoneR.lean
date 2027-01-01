module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkNoneL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitNoneR
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitCodesPre
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccShapes

/-!
# The emission link on the right side of the hub without another wire (Lemma 14.11, Lemma 14.40)

On the right side of the hub, with the exposed wire `m` on the right of the aligned form and no wire on its left, the
record `Record.wlpTrackEmit` transfers the runs of `Record.wlpTrackPre`: the content of the bigon is replaced
through the aligned map, the readout of (B2) is read before the aligned reading and attached to the tree of the hub
(`Record.wlpTrackEmit_runLink_noneR`), once the other facts of the created runs hold (`Record.EmitRest`). The
unit carries no markers, so the codes of the markers of the new faces are distinct when those of the aligned map are
(`Record.wlpTrackEmit_codes_noneR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section LinkNoneR

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The nodes of the emitted vector on the right side of the hub without another wire** in an extension of the
emission. -/
theorem emitNR_nodes {s : Record} {f : BVForm} {m : ℕ} {F : Record}
    (hm : f.sideWire true = some m) (ha : f.sideWire false = none)
    (hEF : WlpExt (emitStep ops cT true s f).1 F) :
    F.exprs[s.exprs.length]? = some (.cup (s.program.length + 1)) ∧
    F.exprs[s.exprs.length + 1]? = some (.ident (s.program.length + 1)) ∧
    F.exprs[s.exprs.length + 2]? = some (.mtensor (s.exprs.length + 1) f.map) ∧
    F.exprs[s.exprs.length + 3]? = some (.mcomp s.exprs.length (s.exprs.length + 2)) ∧
    F.exprs[s.exprs.length + 4]? = some (.scalar (cT m) (s.exprs.length + 3)) ∧
    F.exprs[s.exprs.length + 5]? = some (.fixed ops.unitTag [] []) ∧
    F.exprs[s.exprs.length + 6]? = some (.apply (s.exprs.length + 4) (s.exprs.length + 5)) ∧
    F.program.word s.program.length = [K.wire m] ∧
    F.program.word (s.program.length + 1) = WordNode.dualWord [K.wire m] ∧
    s.program.length + 1 < F.program.length ∧ s.program.length < F.program.length := by
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hEF
  have hst : emitStep ops cT true s f = ((({ s with program := s.program ++ emitWords K s.program.length m none } :
      Record)).pushExprs (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm true s.exprs.length none) := by
    unfold emitStep; rw [hm, show f.sideWire (!true) = none from ha]
  rw [hst] at hmp hme
  simp only [Record.pushExprs_exprs_emit] at hme
  obtain ⟨-, -, -, hpp⟩ := Record.pushExprs_fields ({ s with program := s.program ++ emitWords K s.program.length m none } : Record)
    (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1) (s.program.length + 2) none)
  rw [hpp] at hmp
  have get : ∀ i (hi : i < 7), F.exprs[s.exprs.length + i]? =
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none)[i]? := by
    intro i hi
    rw [hme, List.append_assoc, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [emitNodes]; omega)]
  have hw0 := emitWords_word₀ K s.program m none
  have hw1 := emitWords_word₁ K s.program m none
  have hlen := emitWords_length K s.program.length m none
  have hF0 : F.program.word s.program.length = [K.wire m] := by
    rw [hmp, WordProgram.word_append _ _ (by simp; omega), hw0]
  have hF1 : F.program.word (s.program.length + 1) = WordNode.dualWord [K.wire m] := by
    rw [hmp, WordProgram.word_append _ _ (by simp; omega), hw1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hF0, hF1, by rw [hmp]; simp; omega, by rw [hmp]; simp; omega⟩
  · have := get 0 (by omega); rw [Nat.add_zero] at this; rw [this]; rfl
  · rw [get 1 (by omega)]; rfl
  · rw [get 2 (by omega)]; rfl
  · rw [get 3 (by omega)]; rfl
  · rw [get 4 (by omega)]; rfl
  · rw [get 5 (by omega)]; rfl
  · rw [get 6 (by omega)]; rfl

theorem Record.leafReadout_noneR {r : Record} {d m : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) :
    r.leafReadout (leafEmission ops cT dT) d =
      some (r.freshKey, dT true m, (r.leafAligned ops d).1.program.length + 1) := by
  unfold Record.leafReadout leafEmission; simp only; rw [hside, hm]; rfl

theorem Record.wlpEmitNode_noneR {r : Record} {d m : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = none) :
    r.wlpEmitNode ops cT d = (r.leafAligned ops d).1.exprs.length + 6 := by
  unfold Record.wlpEmitNode emitStep; rw [hside, hm, show (r.leafAligned ops d).2.sideWire (!true) = none from ha]
  rfl

/-- **The emission link on the right side of the hub without another wire** (see the head of the file). -/
theorem Record.wlpTrackEmit_runLink_noneR {r F : Record} {d m : ℕ} {U : Option (ℕ × ℕ × Bool)}
    (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = none)
    (hF : LeafFaces r d U)
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F))
    (hCl : (runTgt (Cat.plusProgram F.program) (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F)
      (Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d))) 0).length =
        (Record.readingSlots Cat (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d)).length)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hFA : ∃ R, R.program = F.program ∧ R.exprs = F.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map)
    (hrest : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F) → ∀ (kU : Fin P.R.signature.coupons)
      (back fwd : ℕ × ℕ → ℕ × ℕ) (bBack bFwd : ℕ → OccBlock → OccBlock) (NewM NewC : ℕ × ℕ → Prop),
      Cat.fixed ops.unitTag (legWord F.program []) (legWord F.program []) = some kU →
      FormRunsS Cat K (r.wlpTrackPre ops cT dT d F)
        (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
        (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node)
        back fwd bBack bFwd NewM NewC →
      Record.EmitRest Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) (r.wlpBigonIdx d)
        ((r.leafAligned ops d).1.program.length + 1)
        (emitNRE (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] [])
          (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
          (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false)
          (Cat.flatAddr F.program ((r.leafAligned ops d).1.program.length + 1), false))
        (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
        (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.node)
        (leafCount (Cat.wrapOcc F.program (Cat.legTag F.program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU
          [] []) + 2)
        back NewM (fun q => q = (r.leafAligned ops d).1.program.length))
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hB : Backward F.program)
    (hJabs : ∀ p y, ¬ OccLetter (Cat.plusProgram F.program)
      (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map)
      (Cat.flatAddr F.program (r.leafAligned ops d).1.program.length) p y) :
    Record.RunLink Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hp, he, hvt, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hw0, hw1, hpD, hpM⟩ := emitNR_nodes ops cT hm ha hEF
  set s := r.wlpTrackPre ops cT dT d F with hs
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f := (r.leafAligned ops d).2 with hf
  rw [← he] at e0 e1 e2 e3 e4 e5 e6
  rw [← hp] at hw0 hw1 hpD hpM hrest hCl
  have hwD : s.program.word (s₁.program.length + 1) = WordNode.dualWord (s.program.word s₁.program.length) := by
    rw [hw0, hw1]
  have hj : f.map < s₁.exprs.length + 2 := by omega
  obtain ⟨sJ, tJ, hlJ⟩ := exprLegs_of_typed (K := K) hE.typed (show f.map < s.exprs.length from
    (List.getElem?_eq_some_iff.mp e2).1 |> fun h => by omega)
  obtain ⟨R, hRp, hRe, hRsh, ⟨-, back, fwd, bB, bF, NM, NC, XR⟩, hFS⟩ := hFA
  have hRp' : R.program = s.program := hRp.trans hp.symm
  have hRe' : R.exprs = s.exprs := hRe.trans he.symm
  have X := XR.toS hRp' hRe' hRsh
  rw [nodeTagged_congr hRp' hRe'] at X
  have hfi : r.wlpBigonIdx d < s.faces.length := by rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  obtain ⟨hfc, hfr, hff⟩ := Record.wlpTrackPre_fresh ops cT dT r F d
  have hhub' : ∃ T, (r.graph.leafR₂ d, T) ∈ s.vertexTrees ∧ hubSplit T ≠ none := by rw [hvt]; exact hhub
  have X' : FormRunsS Cat K s (Record.nodeTagged Cat K s f.map)
      (Record.nodeTagged Cat K s (Record.faceContent s (r.wlpBigonIdx d))) back fwd bB bF NM NC := by
    rw [hPc]; exact X
  obtain ⟨Ue, HS, M, hTE, O, kU, hkU, rfl⟩ := emitNoneR_parts (K := K) hE e0 e1 e2 hj e3 e4 e5 e6 hwD hpD hlJ
    (κ₀ := r.freshKey) (h := r.graph.leafR₂ d)
    (tf := hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1)))
    (Q := fun T => hubSplit T ≠ none) hfi (emitHub_crossingsKN _) (emitHub_crossingsKI _)
    (fun T x => emitHub_readouts _ _ _ T x) hhub' hfc hfr hff hCl X' (fun _ => .side r.freshKey 0 0)
  have hEm : r.wlpTrackEmit ops cT dT d F = s.swapRec (r.wlpBigonIdx d)
      (⟨r.freshKey, none, s₁.program.length + 1⟩ :: Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)))
      (s₁.exprs.length + 6) (r.graph.leafR₂ d) (hubAddReadout (some (r.freshKey, dT true m, s₁.program.length + 1))) := by
    rw [Record.wlpTrackEmit_eq, Record.leafReadout_noneR ops cT dT hside hm, Record.wlpEmitNode_noneR ops cT hside hm ha]
    congr 1
    unfold Record.wlpEmitReading
    rw [hside, Record.leafReadout_noneR ops cT dT hside hm, hPread]
    rfl
  obtain ⟨hfl, hJs, -⟩ := emitNoneR_typing (K := K) hE e0 e1 e2 hj e3 hwD hpD hlJ
  have hl' : R.exprLegs K f.map = some (sJ, tJ) := by rw [exprLegs_congr_emit hRp' hRe']; exact hlJ
  have S := emitSrcEnds_of hFS hRp' hRe' hl' (by rw [hJs, hfl])
  have Rr := fun hr => hrest hr kU back fwd bB bF NM NC hkU (by rw [hPc] at X'; exact X')
  rw [hEm] at Rr ⊢
  rw [← hPc] at Rr
  have hnD := (emitN_program_nodes ops cT true hm ha hEF).2
  have hB' : Backward s.program := by rw [hp]; exact hB
  have hpD' : s.program.getD (s₁.program.length + 1) .empty = .dual s₁.program.length := by rw [hp]; exact hnD
  have hU : ∀ B, ¬ OccAt (Cat.plusProgram s.program)
      (Cat.wrapOcc s.program (Cat.legTag s.program (s₁.exprs.length + 5) 0) kU [] [])
      (Cat.flatAddr s.program s₁.program.length) B :=
    wrapOcc_noOccAt hB' hFR hpM _ kU [] [] (by simp) (by simp)
  have hJ' : ∀ p y, ¬ OccLetter (Cat.plusProgram s.program) (Record.nodeTagged Cat K s f.map)
      (Cat.flatAddr s.program s₁.program.length) p y := by rw [hp]; exact hJabs
  have hm' : ((Cat.plusProgram s.program).word (Cat.flatAddr s.program s₁.program.length)).length =
      (Cat.flatW (s.program.word s₁.program.length)).length := by
    have := length_portWordAt_flatAddr (Cat := Cat) (ws := s.program) hpM false
    simpa [portWordAt] using this
  exact Record.RunLink.transferN (fun hr => ⟨_, _, _, _, _, _,
    HS.runTransferN_rest (NewLeaf := fun q => q = s₁.program.length) M X' O S hTE (Rr hr)
      (HS.emitNR_newLeafWires M O S hTE hFC hB' hpD' hpD hU hJ' ((Rr hr).newLeafOld _ rfl) hm' hJs)⟩)

/-- **The codes after the emission on the right side of the hub without another wire** (see the head of the
file). -/
theorem Record.wlpTrackEmit_codes_noneR {r F : Record} {d m : ℕ} {U : Option (ℕ × ℕ × Bool)}
    (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = none)
    (hF : LeafFaces r d U)
    (hbb : r.wlpBeyondIdx d ≠ r.wlpBigonIdx d) (hbl : r.wlpBeyondIdx d < r.faces.length)
    (hEF : WlpExt (emitStep ops cT true (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hE : Record.ExpOK Cat K (r.wlpTrackPre ops cT dT d F))
    (hr : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d F))
    (hJ1 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      e.2.1 = e'.2.1 → e = e')
    (hJ2 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ f < r.faces.length, Record.faceContent r f ≠ (r.bigonForm d).node →
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (Record.faceContent r f)), e.2.1 ≠ e'.2.1)
    (hJ3 : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpPreNode ops cT dT d)),
      e.2.1 ≠ e'.2.1)
    (hfree : ∀ f < r.faces.length, f ≠ r.wlpBigonIdx d → Record.faceContent r f ≠ (r.bigonForm d).node) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F)
        (Record.faceContent (r.wlpTrackEmit ops cT dT d F) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F)
        (Record.faceContent (r.wlpTrackEmit ops cT dT d F) f')) →
      f < (r.wlpTrackEmit ops cT dT d F).faces.length → f' < (r.wlpTrackEmit ops cT dT d F).faces.length →
      e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  obtain ⟨hp, he, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, -, -, -, -⟩ := emitNR_nodes ops cT hm ha hEF
  rw [← he] at e0 e1 e2 e3 e4 e5 e6
  have hfi : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by
    rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  obtain ⟨kU, hkU, hET⟩ := emitNoneR_tagged (K := K) hE e0 e1 e2 (by omega) e3 e4 e5 e6
  have hU := emitNone_gather (Cat := Cat) (i := (r.leafAligned ops d).1.exprs.length + 5) hkU
  have mJ : ∀ e ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpEmitNode ops cT d)),
      ∃ e₀ ∈ markers (Record.nodeTagged Cat K (r.wlpTrackPre ops cT dT d F) (r.leafAligned ops d).2.map),
        e = (e₀.1 + (leafCount (Cat.wrapOcc (r.wlpTrackPre ops cT dT d F).program
          (Cat.legTag (r.wlpTrackPre ops cT dT d F).program ((r.leafAligned ops d).1.exprs.length + 5) 0) kU [] []) +
          2), e₀.2) := by
    intro e hm'
    rw [Record.wlpEmitNode_noneR ops cT hside hm ha, hET] at hm'
    rcases emitNR_markers hm' with hu | h
    · rcases hU.marks e hu with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
    · exact h
  rw [Record.wlpTrackEmit_eq]
  refine Record.swapRec_codes hfi hr.codes ?_ ?_
  · intro e hm' e' hm'' hc
    obtain ⟨e₀, he₀, rfl⟩ := mJ e hm'
    obtain ⟨e₀', he₀', rfl⟩ := mJ e' hm''
    rw [hJ1 e₀ he₀ e₀' he₀' hc]
  · intro e hm' f hf hfi' e' he'
    obtain ⟨e₀, he₀, rfl⟩ := mJ e hm'
    exact Record.wlpTrackPre_codes_aligned ops cT dT hbb hbl hJ2 hJ3 hfree e₀ he₀ f hf hfi' e' he'

end LinkNoneR

end SymPlGH.Paper.Section14Record
