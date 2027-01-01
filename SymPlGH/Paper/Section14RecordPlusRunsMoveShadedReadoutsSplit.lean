module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBigonReadouts

/-!
# The shaded bigon from its three transfers (Lemma 14.9(a), Lemma 14.23)

The shaded bigon keeps the readout leaves split (`sbF_moveSpecReadouts`), so it keeps the invariant of the expansion,
the cover of the faces and the split readout leaves once the runs of the diagram, the runs of the stored forms and the
cover of the faces go over to the record after the move (`sbF_moveSpecPlusCover_of_stages`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The shaded bigon keeps the invariant of the expansion, the cover of the faces and the split readout leaves**
(Lemma 14.9(a) with Lemma 14.23), from the transfers of the runs, of the stored forms and of the cover. -/
theorem sbF_moveSpecPlusCover_of_stages
    (hMS : MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)))
    (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hR : SbRunsPlus Cat Kt K letters decs PM ops) (hFo : SbFormsPlus Cat Kt K letters decs PM ops)
    (hC : SbCoverPlus Cat Kt K letters decs PM ops) :
    MoveSpecPlusCover Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) :=
  sbF_moveSpecPlusCover_of D Cat K Kt letters decs PM ops hMS hrc hgc hrot laws hdim PL MC hbank hF htr hCat hNew hK hWL hOW hR hFo hC
    (sbF_moveSpecReadouts D Cat K Kt letters decs PM ops)

end Move

end SymPlGH.Paper.Section14Record
