module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupHolds

/-!
# The runs of the shaded doubled leaf: the targets of the record with the cups of `W` absorbed (proof of Lemma
14.23, Lemma 14.39(d))

At a record of the run, the targets of the faces of the record with the cups of `W` absorbed are as long as their
readings (`slUncupped_tgtLen_holds`): the last step of absorbing the cups keeps them (`Record.slUncupped_tgtLen`), with
the facts of the record before the box (`slUncupFacts_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The targets of the faces of the record with the cups absorbed are as long as their readings**, at a record of
the run. -/
theorem slUncupped_tgtLen_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM) :
    ∀ x r r' d N, SLRegroupAt D Cat K Kt letters decs PM ops test scale x r r' d N →
      ∀ f < (r.slUncupped ops scale r' d N).faces.length,
        (runTgt (Cat.plusProgram (r.slUncupped ops scale r' d N).program)
          (Record.tagF Cat K (r.slUncupped ops scale r' d N) f) 0).length =
          (Record.readingSlots Cat (r.slUncupped ops scale r' d N) f).length := by
  intro x r r' d N hAt
  obtain ⟨hH, hA, hfs, hPG, hRS, -, hFCG, hop, hH', hcov', -, htgt⟩ := hAt
  obtain ⟨hidx, hE, hkeys, hitems, hslot⟩ :=
    slPreBox_link_inputs D K Kt letters decs PM ops test scale x r r' d hH hA hRS hop
  exact Record.slUncupped_tgtLen ops scale r r' d N
    (slUncupFacts_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW laws hcp x r r' d N hH hA
      hfs hPG hFCG hop hH' hcov' hidx hH.1.stretchesKeyed.1 hE hkeys hitems hslot htgt)

end Holds

end SymPlGH.Paper.Section14Record
