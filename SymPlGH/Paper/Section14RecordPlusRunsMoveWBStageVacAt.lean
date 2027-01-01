module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVac
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacRot
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordRotSidesStageWBVac
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsRun

/-!
# The vacuum step keeps the invariant of the expansion at the bigon, from its row (Theorem 14.10, Lemma 14.23)

At a record with the facts at the bigon (`VacCtx`) whose disk has a form with a left wire, the vacuum step keeps the
invariant of the expansion and the cover of the faces (`VacPlusCoverAt`): the record is covered (`vacFull_covered`);
the head of the row and the first rotation keep the runs (`Record.vacTrackY₁_facts`), and from there the rest of the
row keeps the runs and gives the cover of the faces (`VacTailRuns`); the stored forms keep their runs
(`vacFull_formsRun`), which gives `vacPlusCoverAt_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {vac : Letter → ℕ → ℂ}

variable (Cat Kt K letters vac) in
/-- **The rest of the row of the runs of the vacuum step**: from the record after the first rotation, which keeps the
runs and has the facts of the row, the record after the vacuum step keeps the runs and the cover of the faces. -/
def VacTailRuns (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Prop :=
  ∀ {r : Record} {i kb kz : ℕ} {ps : StripStack}, VacCtx K letters r i kb kz ps → r.FormsSound K Kt →
    K.DetachedLocal → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
    (∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    (∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    ∀ {fm fm₂ : BVForm} {N : ℕ}, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm →
      fm.left = some N →
      r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂ →
    Cat.FlatCat → Cat.FlatReach →
    PlusInv Cat K r → FaceCover Cat K r →
    PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂) → Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂) →
    PlusRunInvW Cat K (r.vacFull ops i) ∧ FaceCover Cat K (r.vacFull ops i)

/-- **The rotation maps after the vacuum step carry the runs of the stored forms** (`Record.rotRunsAt_holds`), at a
record whose maps of rotations read sides of rotations. -/
theorem vacRotRunsAt {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps)
    (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops) (hls : Cat.LettersSpelled letters)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hcov : Record.Covered Cat K r) (hrs : r.RotSides) : Record.RotRunsAt Cat K (r.vacFull ops i) := by
  have hSF := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  have hX : Record.ExpOKP Cat K (r.vacFull ops i) :=
    ⟨⟨hWL _, hOW _, hSF.typed, vacFull_covered C hF hK hdim PL ops hrot M hbl hvac hCat hrc hFC hcov⟩,
      fun q hq _ => Record.flatWord_pos hls hSF.programOn hSF.wordsNonempty q hq⟩
  obtain ⟨-, -, -, ⟨fm₂, -, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  have hYn : ∀ M', ∀ it ∈ (r.vacSplit i M').1 ++ (r.vacSplit i M').2, it.node < r.program.length := fun M' =>
    (vac_split_inputs C hF M' hmem₂ hnode₂).1
  exact @Record.rotRunsAt_holds _ Cat K _ hX htr (vacFull_rotSides ops hrot hrs hYn) hnil happ

/-- **The vacuum step keeps the invariant of the expansion and the cover of the faces at the bigon**, from the rest
of its row of the runs (`vacFull_formsRun` gives the runs of its stored forms). -/
theorem vacPlusCoverAt_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hFC : Cat.FormsCovered K ops) (hinj : Cat.LettersApart)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) → ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    (hls : Cat.LettersSpelled letters) (hFc : Cat.FlatCat) (hFR : Cat.FlatReach) (hT : VacTailRuns Cat Kt K letters vac ops)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    VacPlusCoverAt Cat Kt K letters vac ops := by
  intro r i kb kz ps C hF hK hdim PL M hbl hvac hvacL fm N hfm hL hts hrs hP
  obtain ⟨-, -, -, ⟨fm₂, hfm₂, -, -⟩⟩ := vac_inputs C hF
  obtain ⟨hR₂, F₂⟩ := Record.vacTrackY₁_facts C hF hK hdim PL ops hrot M hbl hvac hCat hNew htr hWL hOW hrc hFC hfm hL
    hfm₂ hP.1 hP.2
  obtain ⟨hRF, hFCF⟩ := hT C hF hK hdim PL M hbl hvac hvacL hfm hL hfm₂ hFc hFR hP.1 hP.2 hR₂ F₂
  exact ⟨⟨hRF, vacFull_covered C hF hK hdim PL ops hrot M hbl hvac hCat hrc hFC hP.1.covered,
    vacFull_formsRun C hF hK hdim PL M hbl hvac hfm hL ops hrot hCat hNew htr hWL hOW hrc hFC hinj hcolW hls hnil happ
      hP.1 hts hrs hRF⟩, hFCF⟩

end SymPlGH.Paper.Section14Record
