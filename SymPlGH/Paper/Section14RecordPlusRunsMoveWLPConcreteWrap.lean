module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunAligned

/-!
# The facts of the row along the move for one term at an unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

From the record `r` before the move for one term, with the invariant of the expansion and the cover of the faces, to
the record `r'` after it, the records of the row (`Section14RecordPlusRunsMoveWLPConcreteTrack`) have the facts of the
row: the growth to the program and the expressions of `r'` (`Record.stageHead_links`), the aligned bigon
(`Record.wlpTrackAlign_link`) and the rotated face beyond (`Record.wlpTrackPre_link`) keep the runs of the diagram
(`Record.wlpTrackPre_facts`). The aligned form of the bigon has the facts used by the emission
(`Record.wlpTrack_alignedFacts`, from the legs of the bigon, `BigonRead`), the record with the emitted vector keeps the
cover of the faces and the facts of the row (`Record.wlpTrackEmit_facts`), and so does the record after the last
rotation of the bigon (`Record.wlpTrackRun_wrapFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The records of the row up to the rotated face beyond keep the runs of the diagram and have the facts of the
row.** -/
theorem Record.wlpTrackPre_facts {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    PlusRunInvW Cat K (r.wlpTrackPre ops cT dT d r') ∧ Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d r') := by
  have hS := H.stage
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  obtain ⟨hch, W₀⟩ := Record.stageHead_links hS H.extends H.stage' hcov' hCat hNew hK htr hP hFC hF.faces_ne
  have hr₀ : PlusRunInvW Cat K (r.withPEOf r') := plusRunInvW_of_links (rs := [r.withProgOf r', r.withPEOf r']) hP.runs hch
  have hxR : WlpExt (r.leafRun ops cT d).1 r' := wlpStepDead_wlpExt_leafRun ops cT dT H.step
  have hxA : WlpExt (r.leafAligned ops d).1 r' :=
    (emitStep_wlpExt ops cT _ _ _).trans ((leafRun_wlpExt ops cT r d).trans hxR)
  obtain ⟨LA, WA⟩ := Record.wlpTrackAlign_link ops W₀ (hWL _) (hOW _) hS hF hxA
  have hpre : r.wlpPre d = (r.wlpBeyondReading d).take (r.wlpPre d).length := by
    unfold Record.wlpBeyondReading
    rw [hF.beyond_eq, (beyond_split (lk := leafEmission ops cT dT) hS hF).1, List.append_assoc, List.take_left']
    rfl
  obtain ⟨LP, WP⟩ := Record.wlpTrackPre_link ops cT dT WA (hWL _) (hOW _) hS hF hpre
    (wlpStepDead_wlpExt_pre ops (leafEmission ops cT dT) H.step)
  exact ⟨LP.plusRunInvW (LA.plusRunInvW hr₀), WP⟩

/-- **The aligned form of the bigon has the facts used by the emission**, from the legs of the bigon. -/
theorem Record.wlpTrack_alignedFacts
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r') :
    Record.WlpAlignedFacts K Kt (kbankW K) (fun v => K.gen v.src v.tgt v.f)
      (r.leafAligned ops d).1 (r.leafAligned ops d).2 := by
  have hI := H.stage
  have hFS := H.sound
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  have hbr := H.bigonRead
  obtain ⟨hfm, -, -⟩ := Record.bigonForm_mem hFS hF
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hf : r.FormSoundAt K Kt (r.bigonForm d) := ((formsSound_iff K Kt r).mp hFS).1 _ hfm
  have hR : OptBank (kbankW K) true (r.bigonForm d).right := fun b hb => (hI.formsInBanks _ hfm).1 b hb
  have hL : OptBank (kbankW K) false (r.bigonForm d).left := fun b hb => (hI.formsInBanks _ hfm).2 b hb
  have hgen : K.gen (nodeValue K r (r.bigonForm d).map).src (nodeValue K r (r.bigonForm d).map).tgt
      (nodeValue K r (r.bigonForm d).map).f := hI.formsGen _ hfm
  have hon : ProgAll (MagicBlocks.OnWord letters) r.program := hI.programOn
  obtain ⟨hl₁, -⟩ := hbr.nodes
  have hcw : ∀ x : ℕ × Bool, x.1 < r.program.length → crossWord r.program x.1 x.2 ≠ [] := by
    intro x hx
    have hw := hI.wordsNonempty x.1 hx
    unfold crossWord
    split
    · simpa [WordNode.dualWord] using hw
    · exact hw
  have hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [] := fun x hx =>
    hcw x (hl₁ x hx)
  obtain ⟨T₁, T₂, TU, Ns, hc, hTT, hw₁, hne₁, hwU, -, -⟩ := hbr.legs
  obtain ⟨S, tgt, hc', hm'⟩ := hI.formItems _ hfm
  rw [hc] at hc'
  cases hc'
  exact Record.leafAligned_wlpFacts hK hdim PL ops hrot MC hbl hO hf hR hL hgen hon hl₁ hl₁ne hc hm' hTT hw₁ hne₁ hwU

/-- **The tree of the hub splits.** -/
theorem Record.wlpTrack_hub {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none := by
  cases h : r.vertexTrees.lookup (r.graph.leafR₂ d) with
  | none =>
    have : r.vertexTreeAt (r.graph.leafR₂ d) = .equality .nil := by simp [Record.vertexTreeAt, h]
    rw [this] at hs; simp [hubSplit] at hs
  | some t =>
    have ht : r.vertexTreeAt (r.graph.leafR₂ d) = t := by simp [Record.vertexTreeAt, h]
    refine ⟨t, mem_of_lookup_eq_some h, ?_⟩
    rw [← ht, hs]; simp

/-- **The record with the emitted vector keeps the cover of the faces and has the facts of the row**, with the inputs
of the emission: the reading and the content of the aligned bigon, the growth of the emission, the bounds of the
aligned form, the split tree of the hub, the expansions of its nodes, the runs of the aligned form, the facts of the
aligned form and the cover of the faces of the record with the rotated face beyond. -/
theorem Record.wlpTrackEmit_facts
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    let Pre := r.wlpTrackPre ops cT dT d r'
    let Emit := r.wlpTrackEmit ops cT dT d r'
    PlusRunInvW Cat K Pre ∧ Record.WrapFacts Cat K Pre ∧
    r.wlpBigonIdx d < Pre.faces.length ∧
    Record.faceReading (Pre.faces.getD (r.wlpBigonIdx d) ([], [], 0)) = r.wlpAlignedReading d ∧
    Record.faceContent Pre (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node ∧
    WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 Emit ∧
    (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length ∧
    (∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none) ∧
    Record.ExpOK Cat K Emit ∧
    (∃ R : Record, R.program = Emit.program ∧ R.exprs = Emit.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map) ∧
    WlpExt (r.leafRun ops cT d).1 r' ∧
    Record.WlpAlignedFacts K Kt (kbankW K) (fun v => K.gen v.src v.tgt v.f)
      (r.leafAligned ops d).1 (r.leafAligned ops d).2 ∧
    FaceCover Cat K Emit ∧ Record.WrapFacts Cat K Emit := by
  intro Pre Emit
  have hS := H.stage
  have hF : LeafFaces r d (r.leafU d) := H.shape.faces
  obtain ⟨hr_p, WP⟩ := Record.wlpTrackPre_facts ops cT dT hCat hNew hK htr hWL hOW H hP hFC hcov'
  obtain ⟨b1, b2, -, -, b5⟩ := Record.wlpTrackPre_fields ops cT dT r r' d
  have hEp : Emit.program = Pre.program := rfl
  have hEe : Emit.exprs = Pre.exprs := rfl
  have hb : r.wlpBigonIdx d < Pre.faces.length := by rw [b5]; exact hF.bigon_lt
  obtain ⟨hPr, hPc⟩ := Record.wlpTrackPre_bigon (ops := ops) (cT := cT) (dT := dT) (F := r') hF
  have hxR : WlpExt (r.leafRun ops cT d).1 r' := wlpStepDead_wlpExt_leafRun ops cT dT H.step
  have hx2 : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 r' :=
    (leafRun_wlpExt ops cT r d).trans hxR
  have hEF : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 Emit :=
    ⟨by rw [hEp, b1]; exact hx2.1, by rw [hEe, b2]; exact hx2.2⟩
  have hmA := Record.leafAligned_map_lt (ops := ops) H.sound hF
  obtain ⟨U, cz, th, hs⟩ := wlpStepDead_split H.step
  have hhub := Record.wlpTrack_hub hs
  have hE : Record.ExpOK Cat K Emit := Record.wlpTrackEmit_expOK (hWL _) (hOW _) H.stage' hcov'
  obtain ⟨hX, hSE⟩ := Record.wlpAligned_formAtX_readAll ops cT dT htr hCat hNew hK hinj hWL hOW hSp hrot hnil happ
    H hP hcov'
  have hFA : ∃ R : Record, R.program = Emit.program ∧ R.exprs = Emit.exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node ∧
      Record.FormSrcEnds Cat K R (r.leafAligned ops d).2.map :=
    ⟨r'.readAll, by rw [hEp, b1]; rfl, by rw [hEe, b2]; rfl, Record.readAll_notShared r', hX, hSE⟩
  have hA := Record.wlpTrack_alignedFacts ops cT dT hrot hK hdim PL MC hbl H
  have hcov : FaceCover Cat K Emit :=
    Record.wlpTrackEmit_faceCover ops cT dT r d r' WP.cover hb hPr hPc hEF hmA hhub hE
      (by obtain ⟨R, h1, h2, h3, h4, -⟩ := hFA; exact ⟨R, h1, h2, h3, h4⟩)
  exact ⟨hr_p, WP, hb, hPr, hPc, hEF, hmA, hhub, hE, hFA, hxR, hA, hcov,
    Record.wlpTrackEmit_wrapFacts ops cT dT hdim PL MC hbl WP hF hxR hA hcov⟩

/-- **The record with the emitted vector after the last rotation of the bigon has the facts of the row** (proof of
Lemma 14.23). -/
theorem Record.wlpTrackRun_wrapFacts
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d r') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hxR, -, -, WE⟩ :=
    Record.wlpTrackEmit_facts ops cT dT hrot hdim PL MC hbl hCat hNew hK htr hinj hWL hOW hSp hnil happ H hP hFC hcov'
  exact (Record.wlpTrackRun_link ops cT dT WE (hWL _) (hOW _) H.stage H.shape.faces hxR).2

end SymPlGH.Paper.Section14Record
