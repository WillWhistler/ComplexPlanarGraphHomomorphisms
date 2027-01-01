module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds

/-!
# The runs of the shaded doubled leaf: facts of the record before the box (Lemma
14.39(d))

At a record of the run where the shaded doubled leaf applies, the record before the box has the facts of the row, its
expressions expand (`Record.ExpOK`), the program of the record after the move refers backwards and the stretches of the
record are keyed by distinct darts (`slPreBox_facts_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **Facts of the record before the box**, at a record of the run. -/
theorem slPreBox_facts_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') :
    Record.WrapFacts Cat K (r.slPreBox ops r' d) ∧ Record.ExpOK Cat K (r.slPreBox ops r' d) ∧
      Backward r'.program ∧ (r.stretches.map Prod.fst).Nodup := by
  obtain ⟨-, -, -, F⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  exact ⟨F, ⟨hWL _, hOW _, F.typed, F.covered⟩, hH'.1.backward, hH.1.stretchesKeyed.1⟩

end Holds

end SymPlGH.Paper.Section14Record
