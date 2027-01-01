module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPMove
public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps

/-!
# The unshaded doubled leaf keeps the invariant of the expansion with the cover of the faces (Lemma 14.11, Lemma 14.23)

The stages of the unshaded doubled leaf on records keep the invariant of the expansion `PlusInv` from the invariant
and the cover of the faces `FaceCover` of the record before the stage: the clearing (`WLPClearPlusF`), the move for
one term (`WLPStepPlusF`) and the residual configuration (`WLPResidualPlusF`). With the stages keeping the cover of
the faces (`WLPClearCover`, `WLPStepCoverF`, `WLPResidualCoverF`) and the split readout leaves, the move keeps the
invariant of the expansion, the cover of the faces and the split readout leaves (`wlpOp_moveSpecPlusCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing keeps the invariant of the expansion**, from the invariant and the cover of the faces before it,
under the hypotheses of `WLPClearSpec`. -/
def WLPClearPlusF : Prop :=
  WLPClearHyps Cat Kt K letters decs PM fun r r₁ => PlusInv Cat K r → FaceCover Cat K r → PlusInv Cat K r₁

/-- **The move for one term keeps the invariant of the expansion**, from the invariant and the cover of the faces
before it, whose expressions have the shape for their targets and whose rotation maps have their sides, under the
hypotheses of `WLPTermSpec`. -/
def WLPStepPlusF {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  WLPStepHyps Cat Kt K letters decs PM ops lk fun r₁ r' =>
    ExprsTgtShape r₁.exprs → r₁.RotSides → PlusInv Cat K r₁ → FaceCover Cat K r₁ → PlusInv Cat K r'

/-- **The move for one term keeps the cover of the faces**, given the invariant of the expansion on both sides, at
a record whose expressions have the shape for their targets and whose rotation maps have their sides, under the
hypotheses of `WLPTermSpec`. -/
def WLPStepCoverF {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  WLPStepHyps Cat Kt K letters decs PM ops lk fun r₁ r' =>
    ExprsTgtShape r₁.exprs → r₁.RotSides → PlusInv Cat K r₁ → FaceCover Cat K r₁ → PlusInv Cat K r' →
      FaceCover Cat K r'

end Stages

section Residual

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf in the residual configuration keeps the invariant of the expansion**, from the
invariant and the cover of the faces of the record of the run where the move applies, whose expressions have the
shape for their targets and whose rotation maps have their sides. -/
def WLPResidualPlusF {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r →
    FaceCover Cat K r → ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' →
      PlusInv Cat K r'

/-- **The unshaded doubled leaf in the residual configuration keeps the cover of the faces**, given the invariant of
the expansion on both sides, at a record whose expressions have the shape for their targets and whose rotation maps
have their sides. -/
def WLPResidualCoverF {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .unshadedLeaf d →
    (wlpClear r d).wlpResidual d = true → ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r →
    FaceCover Cat K r → ∀ r', (wlpResidualOp ops lk normRec (wlpClear r d) d).map normRec = some r' →
      PlusInv Cat K r' → FaceCover Cat K r'

end Residual

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded doubled leaf keeps the invariant of the expansion, the cover of the faces and the split readout
leaves** (Lemma 14.11 with Lemma 14.23), from its stages: the clearing, the move for one term and the residual
configuration keep both; the normal form of the trees keeps both (`plusInv_normRec`, `faceCover_normRec`). -/
theorem wlpOp_moveSpecPlusCover_of {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bk Gen) (lk : LeafEmission)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hclear : WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt))
    (hterm : WLPTermSpec K Kt letters decs PM (fun s => (s.strip).clean₃ Kt) ops lk)
    (laws : KitLaws Kt letters decs)
    (hclearP : WLPClearPlusF Cat Kt K letters decs PM) (hstepP : WLPStepPlusF Cat Kt K letters decs PM ops lk)
    (hclearC : WLPClearCover Cat Kt K letters decs PM) (hstepC : WLPStepCoverF Cat Kt K letters decs PM ops lk)
    (hresP : WLPResidualPlusF D Cat K Kt letters decs PM ops lk)
    (hresC : WLPResidualCoverF D Cat K Kt letters decs PM ops lk)
    (hRS : MoveSpecReadouts Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec)) :
    MoveSpecPlusCover Cat K D Kt letters decs PM .unshadedLeaf (wlpOp ops lk normRec) := by
  intro x r d hH hA hI hT hrs r' hop
  have hRS' := hRS x r d hH hA hI.1 hI.2.1 hI.2.2 r' hop
  suffices h : PlusInv Cat K r' ∧ FaceCover Cat K r' from ⟨h.1, h.2, hRS'⟩
  by_cases hR : (wlpClear r d).wlpResidual d = true
  · simp only [wlpOp, hR, ite_true] at hop
    have hP' := hresP x r d hH hA hR hT hrs hI.1 hI.2.1 r' hop
    exact ⟨hP', hresC x r d hH hA hR hT hrs hI.1 hI.2.1 r' hop hP'⟩
  refine wlpOp_stages D Cat K Kt letters decs PM ops lk hF hCat hNew hK hclear hterm laws
    (fun r r₁ => ExprsTgtShape r.exprs ∧ r.RotSides ∧ PlusInv Cat K r ∧ FaceCover Cat K r →
      ExprsTgtShape r₁.exprs ∧ r₁.RotSides ∧ PlusInv Cat K r₁ ∧ FaceCover Cat K r₁)
    (fun r₁ r₂ => ExprsTgtShape r₁.exprs ∧ r₁.RotSides ∧ PlusInv Cat K r₁ ∧ FaceCover Cat K r₁ →
      PlusInv Cat K r₂ ∧ FaceCover Cat K r₂)
    (fun r₂ => PlusInv Cat K r₂ ∧ FaceCover Cat K r₂ →
      PlusInv Cat K (normRec r₂) ∧ FaceCover Cat K (normRec r₂))
    (fun r r' => ExprsTgtShape r.exprs ∧ r.RotSides ∧ PlusInv Cat K r ∧ FaceCover Cat K r →
      PlusInv Cat K r' ∧ FaceCover Cat K r')
    ?_ ?_ ?_ ?_ x r d hH hA (by simpa using hR) r' hop ⟨hT, hrs, hI.1, hI.2.1⟩
  · intro hF hCat hNew hK Dt _ _ st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs' hfs'
      hg' hsh' hJ
    have h₁ := hclearP hF hCat hNew hK st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs'
      hfs' hg' hsh' hJ.2.2.1 hJ.2.2.2
    exact ⟨(clearVertex_tgtGrow r (r.graph.R (r.graph.L (e d).val))).shape hJ.1,
      (Record.clearVertex_rotGrow (hrun.stageInv (letters := letters) hon) (r.graph.R (r.graph.L (e d).val))).2 hJ.2.1,
      h₁, hclearC hF hCat hNew hK st r nm e ds c d laws hd hu hrun hon hfs hp spot hoi hwl nm' e' hd' he' hs'
      hfs' hg' hsh' hJ.2.2.1 hJ.2.2.2 h₁⟩
  · intro hF hCat hNew hK Dt _ _ st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E _ _ Z
      nm' e' hd' hu' hZc hs' hfs' hJ
    have h₂ := hstepP hF hCat hNew hK st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E
      inferInstance inferInstance Z nm' e' hd' hu' hZc hs' hfs' hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
    exact ⟨h₂, hstepC hF hCat hNew hK st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hd hs hfs hsh hres r' hstep E
      inferInstance inferInstance Z nm' e' hd' hu' hZc hs' hfs' hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2 h₂⟩
  · intro Dt _ _ st r nm e hd hu hng hs hfs hJ
    exact ⟨plusInv_normRec hd hu hng hs hK hfs hF hCat hNew hJ.1,
      faceCover_normRec hd hu hng hs hK hfs hF hCat hNew hJ.1 hJ.2⟩
  · intro r r₁ r₂ q₁ q₂ q₃ hJ
    exact q₃ (q₂ (q₁ hJ))

end Move

end SymPlGH.Paper.Section14Record
