module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Plus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Cover

/-!
# The contraction keeps the invariant of the expansion on a record of the state (Lemma 14.8, Lemma 14.23)

The contraction keeps the invariant of the expansion and the cover of the faces at every record that describes a
clean state of the invariant, keeps the invariants of the run, writes words of the listed letters and has sound forms,
where the contraction applies (`m2Op_plusInv_of_state`, `m2Op_faceCover_of_state`): the proofs of `m2Op_moveSpecPlus_of`
and `m2Op_moveSpecCover_of` read only these facts of a record of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the invariant of the expansion** at a record of a clean state where it applies. -/
theorem m2Op_plusInv_of_state
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    (hNorm : M2NormPlus Cat Kt K letters decs PM ops) (hClose : M2ClosePlus Cat Kt K letters decs PM ops)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hrun : RunInv K r) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hfs : r.FormsSound K Kt)
    (hA : Applies r .contraction d) (hP : PlusInv Cat K r) (hcv : FaceCover Cat K r) (hT : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (r' : Record) (hop : m2Op ops r d = some r') :
    PlusInv Cat K r' := by
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, hcut, hrc, -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hN := hNorm st r nm d facts hF hCat hNew hK rs r₁ hs hcore hC₂ hPs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  rw [← hop']
  cases hdead : (m2RotStage ops r d).m2Dead d
  · simp only [m2CloseStage, Bool.false_eq_true, ↓reduceIte]
    exact hN.1 hdead
  · obtain ⟨r₀, hst, hsd, hP₀⟩ := hN.2 hdead
    rw [hdead] at hrc
    exact hClose st r nm d facts hF hCat hNew hK hdead r₁ r₀ hcore hst hsd hP₀ hC₂ (hcut hdead) hrc


/-- **The contraction keeps the cover of the faces** at a record of a clean state where it applies, given the
invariant of the expansion after it. -/
theorem m2Op_faceCover_of_state
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) (hSubC : M2SubdivCover Cat Kt K letters decs PM ops)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (hrun : RunInv K r) (hden : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hcl : st.Clean)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hfs : r.FormsSound K Kt)
    (hA : Applies r .contraction d) (hP : PlusInv Cat K r) (hcv : FaceCover Cat K r) (hT : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (r' : Record) (hop : m2Op ops r d = some r') :
    FaceCover Cat K r' := by
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, hcut, hrc', -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hcs := hSubC st r nm d facts hF hCat hNew hK hWL hOW r₁ hcore hC₂ hC₀ hVc.1 hVc.2 hP₁ hcv₁ rs hs hPs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  rw [← hop']
  cases hdead : (m2RotStage ops r d).m2Dead d
  · simp only [m2CloseStage, Bool.false_eq_true, ↓reduceIte]
    exact m2NormCover Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK rs r₁ hs hcore hC₂ hPs hcs hdead
  · obtain ⟨hst, hsd⟩ := m2_dead_stub Kt K letters decs PM ops st r nm d facts rs r₁ hs hcore hdead
    rw [hdead] at hrc'
    exact (m2CloseStage_plus Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK hdead r₁ rs hcore hst hsd
      hPs hC₂ (hcut hdead) hrc' hWL hOW).2 hcs


end SymPlGH.Paper.Section14Record
