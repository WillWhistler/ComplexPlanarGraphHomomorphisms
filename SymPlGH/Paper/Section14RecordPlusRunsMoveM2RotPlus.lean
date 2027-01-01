module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotBase

/-!
# The rotation of the content of the white face keeps the invariant of the expansion (Lemma 14.8, Lemma 14.23)

When the content of the white face around `z` is rotated (`m2Wrap`), the view of the rotated record reads the list of
darts of that face from `R (L z)` on. The program grows first by the node for the dual of the items read first
(`plusInv_extend`); the rotated record and its view keep the record covered (`m2RotStage_covered`); the runs of the
diagram and of the stored forms go over to the view (`M2RotRuns`, `M2RotForms`). Without the rotation the view is the
record itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The record with the program grown by the node for the dual of the items read first. -/
def Record.m2RotGrow (r : Record) (d : ℕ) : Record := { r with program := (r.m2RotDual d).2 }

/-- **The view keeps the record covered.** -/
theorem m2RotView_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hrc : Cat.RotCovered K ops)
    {r : Record} {d : ℕ} (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hcov : Record.Covered Cat K r) : Record.Covered Cat K (r.m2RotView ops d) := by
  have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
  have hS := m2RotStage_covered (Cat := Cat) ops hCat hK hrc hI.backward hI.exprsBelow hcov hl
    (fun hw => by
      have := m2RotStage_progOn (d := d) ops hI hon
      obtain ⟨⟨more, hm⟩, hp⟩ := m2RotDual_grow hI.backward hw hl
      have e : (m2RotStage ops r d).program = (r.m2RotDual d).2 := by
        unfold m2RotStage; rw [if_pos hw]; exact rotFace_program _ _ _ _ _
      rw [e] at this
      exact this _ hp)
    (fun fm hfm => ⟨fun b hb => (hI.formsInBanks fm hfm).1 b hb, fun b hb => (hI.formsInBanks fm hfm).2 b hb⟩)
  unfold Record.m2RotView
  split_ifs
  · exact hS
  · exact hcov

/-- **The runs of the diagram go over to the view**, from the record with the grown program. -/
def M2RotRuns : Prop :=
  ops.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    r.m2Wrap d = true → FaceCover Cat K r → Record.Covered Cat K r → PlusInv Cat K (r.m2RotGrow d) →
      PlusRunInvW Cat K (r.m2RotView ops d)

/-- **The runs of the stored forms go over to the view**, from the record with the grown program. -/
def M2RotForms : Prop :=
  ops.rotInv = true → KitLaws Kt letters decs → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f) → (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    ExprsTgtShape r.exprs → r.RotSides → r.m2Wrap d = true → PlusInv Cat K (r.m2RotGrow d) →
      PlusRunInvW Cat K (r.m2RotView ops d) → Record.FormsRun Cat K (r.m2RotView ops d)

/-- **The rotation keeps the invariant of the expansion**, from the transfers of the runs. -/
theorem m2RotPlus_of (hR : M2RotRuns Cat Kt K letters decs PM ops) (hFo : M2RotForms Cat Kt K letters decs PM ops) :
    M2RotPlus Cat Kt K letters decs PM ops := by
  intro hrot laws hdim PL MC hbank hrc Dt _ _ st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hI : RunInv K r := facts.2.2.2.1
  have hon := facts.2.2.2.2.2.1
  by_cases hw : r.m2Wrap d = true
  · have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
    obtain ⟨⟨more, hm⟩, -⟩ := m2RotDual_grow hI.backward hw hl
    have hgrow : Record.ProgGrow r (r.m2RotGrow d) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hP' := plusInv_extend Cat K hCat hNew hK hI.growInv hgrow hP
    have hRuns := hR hrot laws hdim PL MC hbank st r nm d facts hF hCat hNew hK hWL hOW hw hcv hP.covered hP'
    exact ⟨hRuns, m2RotView_covered Cat Kt K letters ops hCat hK hrc hI hon hP.covered,
      hFo hrot laws hdim PL MC hbank st r nm d facts hF hCat hNew hK hT hrs hw hP' hRuns⟩
  · have e : r.m2RotView ops d = r := by unfold Record.m2RotView; simp [hw]
    rw [e]; exact hP

end SymPlGH.Paper.Section14Record
