module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMove
public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveWLPBigonRead

/-!
# The move for one term at an unshaded doubled leaf keeps the invariant of the expansion and the cover of the faces
(Lemma 14.11, Lemma 14.23)

The move for one term at the unshaded doubled leaf at `i` (`wlpStep`, with the stretches of a leaf with no tree left
dropped by `wlpDead`) is read on records alone (`WLPStepCtx`): the record `r₁` before it keeps the invariants
between the stages, has sound forms, is cleared at the leaf, and the record `r'` after it keeps the invariants
between the stages and has sound forms. On this context the move keeps

* the runs of the diagram (`WLPStepRuns`), the nodes covered by the catalogue (`WLPStepCovered`) and the runs of
  the stored forms (`WLPStepForms`), hence the invariant of the expansion;
* the cover of the faces (`WLPStepFaceCover`).

Together they give the stage statements `WLPStepPlusF` and `WLPStepCoverF` (`wlpStepPlusF_of`, `wlpStepCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Ctx

variable (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)

/-- **The move for one term at an unshaded doubled leaf, read on records**: at the dart `i` of the record `r₁`,
which keeps the invariants between the stages, has sound forms, is cleared at the leaf (`LeafShape`), whose
expressions have the shape for their targets, whose rotation maps have their sides and whose bigon reads, from the
near side of `U`, that side and the hanging trees of the leaf (`wlp_bigon_reading`), with the legs of its content
(`BigonRead`), the move gives `r'`, which keeps the invariants between the stages and has sound forms. -/
structure WLPStepCtx {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) (r₁ : Record) (i : ℕ) (r' : Record) : Prop where
  stage : StageInv K letters r₁
  sound : r₁.FormsSound K Kt
  shape : LeafShape r₁ i
  step : (wlpStep ops lk r₁ i).map (wlpDead r₁ i) = some r'
  tgtShape : ExprsTgtShape r₁.exprs
  rotSides : r₁.RotSides
  aligned : ∃ A, Record.faceReading (r₁.faceWith i) = r₁.bigonPre i ++ A ∧
    A ++ r₁.bigonPre i = leafNear (r₁.leafU i) ++ (r₁.leafInterval i).flatMap (fun t => t.2.ritems)
  bigonRead : BigonRead K r₁ i
  stage' : StageInv K letters r'
  sound' : r'.FormsSound K Kt

end Ctx

section Parts

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)

/-- **The move for one term keeps the runs of the diagram**, from the invariant and the cover of the faces before
it, when the nodes after it are covered by the catalogue. -/
def WLPStepRuns : Prop :=
  ∀ (r₁ : Record) (i : ℕ) (r' : Record), WLPStepCtx K Kt letters ops lk r₁ i r' →
    PlusInv Cat K r₁ → FaceCover Cat K r₁ → Record.Covered Cat K r' → PlusRunInvW Cat K r'

/-- **The nodes after the move for one term are covered by the catalogue.** -/
def WLPStepCovered : Prop :=
  ∀ (r₁ : Record) (i : ℕ) (r' : Record), WLPStepCtx K Kt letters ops lk r₁ i r' →
    PlusInv Cat K r₁ → FaceCover Cat K r₁ → Record.Covered Cat K r'

/-- **The move for one term keeps the runs of the stored forms**, once the record after it keeps the runs of the
diagram. -/
def WLPStepForms : Prop :=
  ∀ (r₁ : Record) (i : ℕ) (r' : Record), WLPStepCtx K Kt letters ops lk r₁ i r' →
    PlusInv Cat K r₁ → FaceCover Cat K r₁ → PlusRunInvW Cat K r' → Record.Covered Cat K r' →
      Record.FormsRun Cat K r'

/-- **The move for one term keeps the cover of the faces**, given the invariant of the expansion on both sides. -/
def WLPStepFaceCover : Prop :=
  ∀ (r₁ : Record) (i : ℕ) (r' : Record), WLPStepCtx K Kt letters ops lk r₁ i r' →
    PlusInv Cat K r₁ → FaceCover Cat K r₁ → PlusInv Cat K r' → FaceCover Cat K r'

variable {Cat K Kt letters ops lk}

/-- **The move for one term keeps the invariant of the expansion** (Lemma 14.11 with Lemma 14.23). -/
theorem WLPStepCtx.plusInv (hR : WLPStepRuns Cat K Kt letters ops lk) (hC : WLPStepCovered Cat K Kt letters ops lk)
    (hF : WLPStepForms Cat K Kt letters ops lk) {r₁ : Record} {i : ℕ} {r' : Record}
    (H : WLPStepCtx K Kt letters ops lk r₁ i r') (hP : PlusInv Cat K r₁) (hFC : FaceCover Cat K r₁) :
    PlusInv Cat K r' := by
  have hc := hC r₁ i r' H hP hFC
  have hr := hR r₁ i r' H hP hFC hc
  exact ⟨hr, hc, hF r₁ i r' H hP hFC hr hc⟩

end Parts

section Aligned

variable (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The bigon read from the near side of `U`**, under the hypotheses of `WLPTermSpec` with the cleared tree of the
hub split: its reading is the items
before the near side of `U` followed by a rest, and the rest followed by them is that side and then the items of the
hanging trees of the leaf; and the content of the bigon has the legs that this reading gives (`BigonRead`). -/
def WLPStepAligned : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r₁ : Record) (nm : Naming)
    (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs →
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c →
    OpenInv Kt letters decs PM (st.liftAt c) → WLPAt (st.liftAt c) d →
    DenotesE Kt K r₁ nm e ((((st.liftAt c).wlpClear d).strip).clean₃ Kt) → StageInv K letters r₁ →
    r₁.FormsSound K Kt → LeafShape r₁ (e d).val → r₁.wlpResidual (e d).val = false →
    (∃ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th)) →
    (∃ A, Record.faceReading (r₁.faceWith (e d).val) = r₁.bigonPre (e d).val ++ A ∧
      A ++ r₁.bigonPre (e d).val =
        leafNear (r₁.leafU (e d).val) ++ (r₁.leafInterval (e d).val).flatMap (fun t => t.2.ritems)) ∧
      BigonRead K r₁ (e d).val

end Aligned

section Stage

/-- The move for one term applies only where the cleared tree of the hub splits. -/
theorem wlpStepDead_split {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bk : Bool → ℕ → Prop}
    {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bk Gen} {lk : LeafEmission} {r r' : Record} {i : ℕ}
    (h : (wlpStep ops lk r i).map (wlpDead r i) = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ i)) = some (U, cz, th) := by
  rcases hR : wlpStep ops lk r i with _ | R
  · rw [hR] at h; exact absurd h (by simp)
  · obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts hR
    exact ⟨U, cz, th, hs⟩

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt' letters bk Gen} {lk : LeafEmission}

/-- **The move for one term keeps the invariant of the expansion**, under the hypotheses of `WLPTermSpec`, from the
invariant and the cover of the faces before it. -/
theorem wlpStepPlusF_of (hAl : WLPStepAligned K Kt letters decs PM) (hR : WLPStepRuns Cat K Kt letters ops lk)
    (hC : WLPStepCovered Cat K Kt letters ops lk) (hF : WLPStepForms Cat K Kt letters ops lk) :
    WLPStepPlusF Cat Kt K letters decs PM ops lk := by
  intro _ _ _ _ Dt _ _ st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E _ _ Z
    nm' e' hd' hu' hZc hs' hfs' hT hrs hP hFC
  exact WLPStepCtx.plusInv hR hC hF
    ⟨hs, hfs, hsh, hstep, hT, hrs,
      (hAl st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres (wlpStepDead_split hstep)).1,
      (hAl st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres (wlpStepDead_split hstep)).2, hs', hfs'⟩
    hP hFC

/-- **The move for one term keeps the cover of the faces**, under the hypotheses of `WLPTermSpec`. -/
theorem wlpStepCover_of (hAl : WLPStepAligned K Kt letters decs PM) (hFC : WLPStepFaceCover Cat K Kt letters ops lk) :
    WLPStepCoverF Cat Kt K letters decs PM ops lk := by
  intro _ _ _ _ Dt _ _ st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E _ _ Z
    nm' e' hd' hu' hZc hs' hfs' hT hrs hP hC hP'
  exact hFC r₁ (e d).val r'
    ⟨hs, hfs, hsh, hstep, hT, hrs,
      (hAl st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres (wlpStepDead_split hstep)).1,
      (hAl st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres (wlpStepDead_split hstep)).2, hs', hfs'⟩
    hP hC hP'

end Stage

end SymPlGH.Paper.Section14Record
