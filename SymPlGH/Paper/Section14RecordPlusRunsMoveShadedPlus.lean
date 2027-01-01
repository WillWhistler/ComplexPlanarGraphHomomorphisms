module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The shaded bigon keeps the invariant of the expansion (Lemma 14.9(a), Lemma 14.23)

The shaded bigon on records (`Record.sbF`) writes the merged content of the two faces across the bigon with its form
(`Record.sbPipe`) on the record of the move. At a record of the run where the move applies (`SbFacts`):

* the record after the move is covered by the catalogue (`Record.sbF_covered`), when the catalogue covers the
  transports of the rotations and the gathering maps;
* the record after the move keeps the invariants of the run, by the description of the move on records
  (`sbF_runInv`);
* the runs of the diagram (`SbRunsPlus`, from a record whose faces are covered) and the runs of the stored forms
  (`SbFormsPlus`) go over to the record after the move, and so does the cover of the faces (`SbCoverPlus`).

With them the move keeps its cover of the faces (`sbF_moveSpecCover_of`) and, with the split readout leaves, the
invariant of the expansion and the cover of the faces together (`sbF_moveSpecPlusCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The facts at a record of the run where the shaded bigon applies.** -/
def SbFacts {Dt : Type} [Fintype Dt] [DecidableEq Dt] (r : Record) (nm : Naming) (st : OState Dt) : Prop :=
  Denotes Kt K r nm st ∧ UInv Kt letters decs PM st ∧ st.Clean ∧ RunInv K r ∧ r.FormsSound K Kt ∧
    (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))

/-- **The runs of the diagram go over to the record after the shaded bigon.** -/
def SbRunsPlus : Prop :=
  ops.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    SbFacts Kt K letters decs PM r nm st → Applies r .shadedBigon d →
    Cat.FlatCat → Cat.TransColour → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    RunInv K (r.sbF d ops) → Record.Covered Cat K (r.sbF d ops) → PlusInv Cat K r → FaceCover Cat K r →
      PlusRunInvW Cat K (r.sbF d ops)

/-- **The runs of the stored forms go over to the record after the shaded bigon.** -/
def SbFormsPlus : Prop :=
  KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    SbFacts Kt K letters decs PM r nm st → Applies r .shadedBigon d →
    Cat.FlatCat → Cat.TransColour → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    ExprsTgtShape r.exprs → r.RotSides → RunInv K (r.sbF d ops) → Record.Covered Cat K (r.sbF d ops) →
      PlusInv Cat K r → PlusRunInvW Cat K (r.sbF d ops) → Record.FormsRun Cat K (r.sbF d ops)

/-- **The cover of the faces goes over to the record after the shaded bigon**, when that record keeps the invariant
of the expansion. -/
def SbCoverPlus : Prop :=
  ops.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    SbFacts Kt K letters decs PM r nm st → Applies r .shadedBigon d →
    Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    RunInv K (r.sbF d ops) → PlusInv Cat K r → FaceCover Cat K r → PlusInv Cat K (r.sbF d ops) →
      FaceCover Cat K (r.sbF d ops)

end Stages

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The facts of a record of the run, with the two faces across a shaded bigon where the move applies. -/
theorem sbFacts_of_holds {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedBigon d) :
    ∃ (nm : Naming) (Dt : Type) (_ : Fintype Dt) (_ : DecidableEq Dt) (st : OState Dt),
      SbFacts Kt K letters decs PM r nm st ∧ SBFaceShape r d := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  exact ⟨nm, Dt, inferInstance, inferInstance, st, ⟨hden, hu, hcl, hrun, hfs, hon⟩,
    sbFaceShape_of_denotes hde hu hrun hA⟩

/-- **The record after the shaded bigon keeps the invariants of the run**, from the description of the move on
records (`MoveSpec`). -/
theorem sbF_runInv (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedBigon d) :
    RunInv K (r.sbF d ops) :=
  (hMS x r d hH hA).1.1

/-- **The shaded bigon keeps the cover of the faces** (Lemma 14.9(a) with Lemma 14.23). -/
theorem sbF_moveSpecCover_of (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hC : SbCoverPlus Cat Kt K letters decs PM ops) :
    MoveSpecCover Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA hP hFC _ _ r' hop hP'
  simp only [Option.some.injEq] at hop
  subst hop
  obtain ⟨nm, Dt, _, _, st, facts, -⟩ := sbFacts_of_holds D K Kt letters decs PM hH hA
  exact hC hrot laws hdim PL MC hbank st r nm d facts hA hF hCat hNew hK hWL hOW (sbF_runInv D K Kt letters decs PM ops hMS hH hA)
    hP hFC hP'

/-- **The shaded bigon keeps the invariant of the expansion, the cover of the faces and the split readout leaves**
(Lemma 14.9(a) with Lemma 14.23). -/
theorem sbF_moveSpecPlusCover_of
    (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hR : SbRunsPlus Cat Kt K letters decs PM ops) (hFo : SbFormsPlus Cat Kt K letters decs PM ops)
    (hC : SbCoverPlus Cat Kt K letters decs PM ops)
    (hRS : MoveSpecReadouts Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops))) :
    MoveSpecPlusCover Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA hP hT hrs r' hop
  have hop' := hop
  simp only [Option.some.injEq] at hop
  subst hop
  have hI' := sbF_runInv D K Kt letters decs PM ops hMS hH hA
  obtain ⟨nm, Dt, _, _, st, facts, hFS⟩ := sbFacts_of_holds D K Kt letters decs PM hH hA
  have hI : RunInv K r := facts.2.2.2.1
  have hcov' : Record.Covered Cat K (r.sbF d ops) :=
    Record.sbF_covered ops hCat hK hrc hgc hbank hI facts.2.2.2.2.2
      (fun fm hfm => ⟨fun b hb => (hI.formsInBanks fm hfm).1 b hb, fun b hb => (hI.formsInBanks fm hfm).2 b hb⟩)
      hP.1.covered hFS
  have hW' : PlusRunInvW Cat K (r.sbF d ops) :=
    hR hrot laws hdim PL MC hbank st r nm d facts hA hF htr hCat hNew hK hWL hOW hI' hcov' hP.1 hP.2.1
  have hP' : PlusInv Cat K (r.sbF d ops) :=
    ⟨hW', hcov', hFo laws hdim PL MC hbank st r nm d facts hA hF htr hCat hNew hK hWL hOW hT hrs hI' hcov' hP.1 hW'⟩
  exact ⟨hP', sbF_moveSpecCover_of D Cat K Kt letters decs PM ops hMS hrot laws hdim PL MC hbank hF hCat hNew hK hWL hOW hC
    x r d hH hA hP.1 hP.2.1 hT hrs _ rfl hP', hRS x r d hH hA hP.1 hP.2.1 hP.2.2 _ hop'⟩

end Move

end SymPlGH.Paper.Section14Record
