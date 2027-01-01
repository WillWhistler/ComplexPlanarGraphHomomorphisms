module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormPlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewAgree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Readouts

/-!
# The contraction keeps the invariant of the expansion, from its stages (Lemma 14.8, Lemma 14.23)

The contraction keeps the invariant of the expansion at a record that keeps it with the cover of its faces
(`m2Op_moveSpecPlus`): the contraction reads the rotated record as its view (`m2ViewAgree`), the rotation keeps the
invariant (`m2RotPlus_of` with the runs of the diagram, `m2RotRuns_holds`, and the runs of the stored forms), the steps
of the normal form keep it (`m2NormPlus`), and so does the closing (`m2ClosePlus_of`), with the cover of the view and
the subdivision. With the cover of the faces after the move and the split readout leaves
(`m2Op_moveSpecReadouts`), the contraction keeps all three (`m2Op_moveSpecPlusCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the invariant of the expansion** (Lemma 14.8 with Lemma 14.23), from the runs of the
stored forms after the rotation, the cover of the view and the subdivision; the closing keeps it
(`m2ClosePlus_of`). -/
theorem m2Op_moveSpecPlus
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hFo : M2RotForms Cat Kt K letters decs PM ops) (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) :
    ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r .contraction d →
      PlusInv Cat K r ∧ FaceCover Cat K r → ExprsTgtShape r.exprs → r.RotSides → ∀ r', m2Op ops r d = some r' →
        PlusInv Cat K r' :=
  m2Op_moveSpecPlus_of D Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL hOW
    (m2ViewAgree Kt K letters decs PM ops)
    (m2RotPlus_of Cat Kt K letters decs PM ops (m2RotRuns_holds Cat Kt K letters decs PM ops) hFo) hRotC hSub
    (m2NormPlus Cat Kt K letters decs PM ops) (m2ClosePlus_of Cat Kt K letters decs PM ops hWL hOW)

/-- **The contraction keeps the invariant of the expansion, the cover of the faces and the split readout leaves**
(Lemma 14.8 with Lemma 14.23): the invariant from the stages (`m2Op_moveSpecPlus`), the cover of the faces after the
move, and the split readout leaves (`m2Op_moveSpecReadouts`). -/
theorem m2Op_moveSpecPlusCover
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hFo : M2RotForms Cat Kt K letters decs PM ops) (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops)
    (hc : MoveSpecCover Cat K D Kt letters decs PM .contraction (m2Op ops)) :
    MoveSpecPlusCover Cat K D Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA hI hT hrs r' hop
  have hP' := m2Op_moveSpecPlus D Cat K Kt letters decs PM ops hrot laws hdim PL MC hbank hrc hF hCat hNew hK hWL hOW
    hFo hRotC hSub x r d hH hA ⟨hI.1, hI.2.1⟩ hT hrs r' hop
  exact ⟨hP', hc x r d hH hA hI.1 hI.2.1 hT hrs r' hop hP',
    m2Op_moveSpecReadouts D Cat K Kt letters decs PM ops hrot hdim PL MC hbank hK x r d hH hA hI.1 hI.2.1 hI.2.2 r' hop⟩

end SymPlGH.Paper.Section14Record
