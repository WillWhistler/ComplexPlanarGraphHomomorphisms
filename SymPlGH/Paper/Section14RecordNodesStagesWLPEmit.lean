module

public import SymPlGH.Paper.Section14RecordWiringSeriesWLPStepOccs
public import SymPlGH.Paper.Section14RecordWiringSeriesOcc
public import SymPlGH.Paper.Section14RecordWiringNodesContraction
public import SymPlGH.Paper.Section14RecordNodesWBMove

/-!
# The record with the emitted vector is a stage of the move for one term (Lemma 14.39 (b))

In the move for one term at an unshaded doubled leaf, the record with the emitted vector before its last rotation
(`Record.wlpTrackEmit`) keeps the runs of the diagram, is reached from the record before the move by a step of the
wiring record, and has the program of the record after the move (`Record.wlpTrackEmit_stage`): every occurrence of an
old node goes back along the growth of the program and of the expressions, the aligned bigon, the rotated face beyond
and the emission; its trees are those of the record before the move with the readout leaf of (B2) attached to the tree
of the hub under a fresh key, on nodes of its program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The keys of the tree of the hub with the readout leaf of (B2)**: those of the tree of the hub and the key of the
readout leaf. -/
theorem hubAddReadout_keys_perm {T : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit T = some (U, cz, th)) (ro : Option (ℕ × ℕ × ℕ)) :
    (hubAddReadout ro T).keys.Perm ((ro.map Prod.fst).toList ++ T.keys) := by
  rcases ro with _ | ⟨key, k, p⟩
  · simp [hubAddReadout]
  · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
      simp [hubAddReadout, hubSplit, RTree.keys, RForest.keys] <;>
      exact List.Perm.swap _ _ _

/-- **The trees of a record with the facts of a row lie below its program.** -/
theorem Record.WrapFacts.treesBelow {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {s : Record}
    (F : Record.WrapFacts Cat K s) : ∀ t ∈ s.trees, t.NodesBelow s.program.length := fun t ht =>
  RTree.nodesBelow_of _ t
    (fun c hc => F.crossLt c.1 c.2.1 (List.mem_flatMap.mpr ⟨t, ht, by
      rw [← RTree.crossT_kn]; exact List.mem_map_of_mem (f := fun c => (c.1, c.2.1)) hc⟩))
    (fun c hc => F.readLt c.1 c.2.1 c.2.2 (List.mem_flatMap.mpr ⟨t, ht, hc⟩))

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The record with the emitted vector is a stage of the move for one term** (Lemma 14.39 (b)): it keeps the runs
of the diagram, it is reached from the record before the move by a step of the wiring record, and it has the program
of the record after the move. -/
theorem Record.wlpTrackEmit_stage
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hFR : Cat.FlatReach) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r')
    :
    PlusRunInvW Cat K (r.wlpTrackEmit ops cT dT d r') ∧ Record.RunRow Cat K r (r.wlpTrackEmit ops cT dT d r') ∧
      (r.wlpTrackEmit ops cT dT d r').program = r'.program := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = r.program.length := ⟨_, rfl⟩
  have hN : N ≤ r.program.length := hNdef.le
  have hS := H.stage
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hE := H.extends
  obtain ⟨more, hmore⟩ := hE.program
  have hpre' : r.program <+: r'.program := ⟨more, hmore.symm⟩
  have hl' : r.program.length ≤ r'.program.length := hpre'.length_le
  -- the growth of the program and of the expressions
  obtain ⟨hch, W₀⟩ := Record.stageHead_links hS hE H.stage' hcov' hCat hNew hK htr hP hFC hF.faces_ne
  have L₁ : Record.RunLink Cat K r (r.withProgOf r') := (List.isChain_cons_cons.mp hch).1
  have L₂ : Record.RunLink Cat K (r.withProgOf r') (r.withPEOf r') :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
  have hR₁ : PlusRunInvW Cat K (r.withProgOf r') := L₁.plusRunInvW hP.runs
  have hR₂ : PlusRunInvW Cat K (r.withPEOf r') := L₂.plusRunInvW hR₁
  have hgrow : Record.ProgGrow r (r.withProgOf r') := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.withProgOf r') := ⟨hCat, hNew, hK, hS.growInv, hP.covered, hgrow⟩
  have O₁ : Record.OldOccs Cat K N r (r.withProgOf r') := E.oldOccs hN
  have hPR : PlusInv Cat K (r.withProgOf r') := plusInv_extend Cat K hCat hNew hK hS.growInv hgrow hP
  have hEr : r.Extends (r.withProgOf r') := ⟨⟨more, hmore⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTr : (r.withProgOf r').WellTyped K :=
    wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hEr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.withProgOf r').exprs, e.NodesBelow (r.withProgOf r').program.length := fun e he =>
    ENode.nodesBelow_mono hl' e (hS.exprsBelow e he)
  have hlt : ∀ f, Record.faceContent (r.withProgOf r') f < (r.withProgOf r').exprs.length := by
    intro f
    rcases stageInv_faceContent_lt hS f with h | h
    · exact h
    · exact absurd h hF.faces_ne
  obtain ⟨new, hnew⟩ := hE.exprs
  have hSD : Record.SameDiagram Cat K (r.withProgOf r') (r.withPEOf r') :=
    Record.sameDiagram_grow htr hCat hK (by show Backward r'.program; exact H.stage'.backward) hTr hbelow
      hS.exprBackward hPR.covered rfl (by show r'.exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have O₂ : Record.OldOccs Cat K N (r.withProgOf r') (r.withPEOf r') := hSD.oldOccs
  -- the aligned bigon and the rotated face beyond
  have hxR : WlpExt (r.leafRun ops cT d).1 r' := wlpStepDead_wlpExt_leafRun ops cT dT H.step
  have hxA : WlpExt (r.leafAligned ops d).1 r' :=
    (emitStep_wlpExt ops cT _ _ _).trans ((leafRun_wlpExt ops cT r d).trans hxR)
  obtain ⟨LA, WA⟩ := Record.wlpTrackAlign_link ops W₀ (hWL _) (hOW _) hS hF hxA
  obtain ⟨BA, -⟩ := Record.wlpTrackAlign_oldOccBack ops W₀ (hWL _) (hOW _) hS hF hxA (N := N) (by omega)
  have hpre : r.wlpPre d = (r.wlpBeyondReading d).take (r.wlpPre d).length := by
    unfold Record.wlpBeyondReading
    rw [hF.beyond_eq, (beyond_split (lk := leafEmission ops cT dT) hS hF).1, List.append_assoc, List.take_left']
    rfl
  obtain ⟨LP, -⟩ := Record.wlpTrackPre_link ops cT dT WA (hWL _) (hOW _) hS hF hpre
    (wlpStepDead_wlpExt_pre ops (leafEmission ops cT dT) H.step)
  obtain ⟨BP, -⟩ := Record.wlpTrackPre_oldOccBack ops cT dT WA (hWL _) (hOW _) hS hF hpre
    (wlpStepDead_wlpExt_pre ops (leafEmission ops cT dT) H.step) (N := N) (by omega)
  have hRA : PlusRunInvW Cat K (r.wlpTrackAlign ops d r') := LA.plusRunInvW hR₂
  have hRP : PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d r') := LP.plusRunInvW hRA
  have eA : (r.wlpTrackAlign ops d r').program = r'.program := (Record.wlpTrackAlign_basics ops r r' d).1
  have eP : (r.wlpTrackPre ops cT dT d r').program = r'.program := (Record.wlpTrackPre_basics ops cT dT r r' d).1
  have O₃ : Record.OldOccs Cat K N (r.withPEOf r') (r.wlpTrackAlign ops d r') :=
    Record.OldOccs.of_back hRA (by rw [eA]; omega) BA.1
  have O₄ : Record.OldOccs Cat K N (r.wlpTrackAlign ops d r') (r.wlpTrackPre ops cT dT d r') :=
    Record.OldOccs.of_back hRP (by rw [eP]; omega) BP.1
  -- the emitted vector and its last rotation
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hxR', -, -, -⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  obtain ⟨LE, WE⟩ := Record.wlpTrackEmit_link ops cT dT hrot hdim PL MC hbl hFl hCat hNew hK htr hinj hWL hOW hSp hnil
    happ hFR H hP hFC hcov'
  have hLA : r.program.length ≤ (r.leafAligned ops d).1.program.length := by
    obtain ⟨⟨a, ha⟩, -⟩ := leafAligned_wlpExt ops r d
    rw [ha, List.length_append]; omega
  have O₅ : Record.OldOccs Cat K N (r.wlpTrackPre ops cT dT d r') (r.wlpTrackEmit ops cT dT d r') :=
    Record.wlpTrackEmit_oldOccs ops cT dT hrot hdim PL MC hbl hFl hCat hNew hK htr hinj hWL hOW hSp hnil happ hFR H
      hP hFC hcov' (by omega)
  have hRE : PlusRunInvW Cat K (r.wlpTrackEmit ops cT dT d r') := LE.plusRunInvW hRP
  have hEP : (r.wlpTrackEmit ops cT dT d r').program = r'.program := eP
  have hO : Record.OldOccs Cat K r.program.length r (r.wlpTrackEmit ops cT dT d r') := by
    rw [← hNdef]; exact O₁.trans (O₂.trans (O₃.trans (O₄.trans O₅)))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, FE⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  -- the trees of the record with the emitted vector
  obtain ⟨R, hR, hr'⟩ := Option.map_eq_some_iff.mp H.step
  obtain ⟨U, cz, th, hs⟩ := wlpStepDead_split H.step
  have hU : r.leafU d = U := leafU_eq hs
  have hrun := Record.wlpTrackRun_rtrees_perm (F := r') hS hR hs (hU ▸ hF) H.shape.trees
  have hER : (r.wlpTrackEmit ops cT dT d r').rtrees = (r.wlpTrackRun ops cT dT d r').rtrees := by
    unfold Record.wlpTrackRun; split <;> rfl
  have hp0 := H.shape.trees.perm hS hR hs
  have hnd0 := (hp0.flatMap_right RTree.keys).nodup_iff.mp hS.keysNodup
  have hkeys : ((r.wlpTrackEmit ops cT dT d r').rtrees.flatMap RTree.keys).Nodup := by
    rw [hER]
    refine (hrun.flatMap_right RTree.keys).nodup_iff.mpr ?_
    rw [List.flatMap_cons]
    refine ((hubAddReadout_keys_perm hs _).append_right _).nodup_iff.mpr ?_
    rw [List.append_assoc, ← List.flatMap_cons]
    rcases hro : r.leafReadout (leafEmission ops cT dT) d with _ | ⟨key, k, p⟩
    · simpa using hnd0
    · have hkey : key = r.freshKey := by
        unfold Record.leafReadout at hro
        obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.mp hro
        exact (Prod.mk.inj hx).1.symm
      simp only [Option.map_some, Option.toList_some, List.singleton_append, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd0⟩
      have hm' : key ∈ r.rtrees.flatMap RTree.keys := (hp0.flatMap_right RTree.keys).mem_iff.mpr hm
      obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.mp hm'
      have := Record.key_lt_freshKey ht hkt
      omega
  have hOL : Record.OccLetters Cat K (r.wlpTrackEmit ops cT dT d r') :=
    Record.occLetters_of hkeys FE.treesBelow
  have hpE : r.program <+: (r.wlpTrackEmit ops cT dT d r').program := by rw [hEP]; exact hpre'
  exact ⟨hRE, Record.RunRow.of_step ⟨hpE, Record.RunSeriesBelow.of_occ hFl hS.backward FE.backward le_rfl hpE
    hP.runs hRE (Record.occLetters_of hS.keysNodup hS.treesBelow) hOL hO⟩, hEP⟩

end SymPlGH.Paper.Section14Record
