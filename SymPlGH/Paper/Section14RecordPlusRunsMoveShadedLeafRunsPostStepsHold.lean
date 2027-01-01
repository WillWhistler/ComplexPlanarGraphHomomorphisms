module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAssembly
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentAbove

/-!
# The runs of the shaded doubled leaf: the normal form of the hub after the merge (Lemma 14.40)

At a record of the run where the shaded doubled leaf applies outside the final digon, the steps of the move act on the
entries after the merge as the steps of the normal form of the hub without its removals (`Record.sl_stepO`,
`Record.sl_stepM`), the nodes of that normal form occur nowhere after the merge (`Record.slPost_absentAbove`), and the
faces after the merge are pieces of the contour of its state (`Record.sl_postFaces_pieces`): the statement
`SLPostSteps` holds (`slPostSteps_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The normal form of the hub after the merge** (the statement `SLPostSteps`). -/
theorem slPostSteps_holds {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
    (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) :
    SLPostSteps D Cat K Kt letters decs PM ops test scale := by
  intro hF hFR _ _ hCat hNew hK x r r' d N hH hA hP _ hop hH' _ hf hN
  exact ⟨Record.sl_stepO hH hA hf, Record.sl_stepM hH hA hf,
    Record.slPost_absentAbove ops test scale hF hCat hNew hK hFR hH hA hP hop hH' hf hN,
    Record.sl_postFaces_pieces ops scale N hH hA hf⟩

end SymPlGH.Paper.Section14Record
