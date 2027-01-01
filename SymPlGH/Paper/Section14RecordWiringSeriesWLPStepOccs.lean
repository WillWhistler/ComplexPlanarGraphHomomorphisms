module

public import SymPlGH.Paper.Section14RecordWiringSeriesWLPTrack
public import SymPlGH.Paper.Section14RecordWiringSeriesWLPEmit
public import SymPlGH.Paper.Section14RecordWiringSeriesWLPMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteRuns

/-!
# The move for one term at an unshaded doubled leaf keeps the old occurrences (Lemma 14.39 (b))

Along the records of the row of the move for one term (`Section14RecordPlusRunsMoveWLPConcreteTrack`): the growth of
the program (`Record.ExtOK`), the growth of the expressions with the same diagram (`Record.SameDiagram`), the aligned
bigon and the rotated face beyond (`Record.wlpTrackAlign_oldOccBack`, `Record.wlpTrackPre_oldOccBack`), the emitted
vector (`Record.wlpTrackEmit_oldOccs`), its last rotation (`Record.wlpTrackRun_oldOccBack`), the bigon merged into the
face beyond (`Record.wlpMerge_oldOccs`) and the empty leaf tree left out (`wlpDead_sameDiagram`): every occurrence of a
letter of a node of the program before the move after it has one before it (`Record.wlpStep_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The move for one term keeps the old occurrences** (Lemma 14.39 (b)): every occurrence of a letter of a node
below `N`, at most the length of the program before the move, has one before it; and the program after the move is
written after the one before it. -/
theorem Record.wlpStep_oldOccs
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
    {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: r'.program ∧ Record.OldOccs Cat K N r r' := by
  have hS := H.stage
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hE := H.extends
  obtain ⟨more, hmore⟩ := hE.program
  have hpre' : r.program <+: r'.program := ⟨more, hmore.symm⟩
  have hl' : r.program.length ≤ r'.program.length := hpre'.length_le
  refine ⟨hpre', ?_⟩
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
  obtain ⟨LR, WR⟩ := Record.wlpTrackRun_link ops cT dT WE (hWL _) (hOW _) H.stage H.shape.faces hxR'
  obtain ⟨BR, -⟩ := Record.wlpTrackRun_oldOccBack ops cT dT WE (hWL _) (hOW _) H.stage H.shape.faces hxR'
    (N := N) (by omega)
  have hRE : PlusRunInvW Cat K (r.wlpTrackEmit ops cT dT d r') := LE.plusRunInvW hRP
  have hRR : PlusRunInvW Cat K (r.wlpTrackRun ops cT dT d r') := LR.plusRunInvW hRE
  obtain ⟨eR, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := r') hF
  have O₆ : Record.OldOccs Cat K N (r.wlpTrackEmit ops cT dT d r') (r.wlpTrackRun ops cT dT d r') :=
    Record.OldOccs.of_back hRR (by rw [eR]; omega) BR.1
  -- the merge and the empty leaf tree left out
  obtain ⟨R, hR, hr'⟩ := Option.map_eq_some_iff.mp H.step
  have hX₂ : r.program.length ≤ (r.wlpCX₂ ops (leafEmission ops cT dT) d).1.program.length := by
    have e₀ : WlpExt (r.wlpC₀ (leafEmission ops cT dT) d) (r.wlpCX₁ ops (leafEmission ops cT dT) d).1 :=
      wlpRotStep_ext ops _ _ _
    have e₁ : WlpExt (r.wlpCX₁ ops (leafEmission ops cT dT) d).1 (r.wlpCX₂ ops (leafEmission ops cT dT) d).1 :=
      wlpJuxtStep_ext ops _ _ _
    obtain ⟨⟨a, ha⟩, -⟩ := e₀.trans e₁
    rw [ha, List.length_append]
    simp only [Record.wlpC₀, List.length_append]
    omega
  have O₇ : Record.OldOccs Cat K N (r.wlpTrackRun ops cT dT d r') R :=
    Record.wlpMerge_oldOccs htr hFl hCat hNew hK hWL hOW H hR hr'.symm WR hcov' hRR (by omega) (by rw [eR]; omega)
  have O₈ : Record.OldOccs Cat K N R r' := by
    rw [← hr']; exact (wlpDead_sameDiagram hR H.shape).oldOccs
  exact O₁.trans (O₂.trans (O₃.trans (O₄.trans (O₅.trans (O₆.trans (O₇.trans O₈))))))

end SymPlGH.Paper.Section14Record
