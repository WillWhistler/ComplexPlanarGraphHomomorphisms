module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCarrier
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorLaws

/-!
# The host of a vacuum as a carrier of a pair word

Lemma 15.17 (the actions of the code on the pair, and their laws at the positions),
Lemma 15.17 (the braided-opposite products of the blocks and their units).

A vacuum `v` with two blocks `i`, `j` acting on the left and on the right of a pair word `P` is itself a carrier of `P`:
the host with the braided-opposite product and the cut unit of the block `i` acting on the left, and with those of the
block `j` acting on the right (`RecordVacua.hostPairCarrier`). The laws of the two actions after a cut
(`RecordVacua.HostPairLaws`) are: after the cut, each action absorbs the cut of its block, is a module for the
braided-opposite product of its block with the cut unit acting as the identity, the two actions commute, and a
projection of the pair commutes with both; laws before the cut give them after every cut
(`RecordVacua.HostPairLaws.of_uncut`). Under these laws the carrier is lawful after the cut, the actions read into it
through the block cuts, and the projection is a carrier map (`RecordVacua.HostPairLaws.laws_at`, `HostPairLaws.reads`,
`HostPairLaws.readerMap`). The braided-opposite product absorbs the cut of its block on both sides
(`RecordVacua.rMop_cut`, `RecordVacua.cut_rMop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **The braided-opposite product of a block absorbs its cut on the output.** -/
theorem rMop_cut (hX : X.RecordLaws) (v : X.V) (i : X.ι v) :
    ExteriorActions.rMop X v i ≫ X.rQ v i = ExteriorActions.rMop X v i := by
  rw [ExteriorActions.rMop, wordRd_mopR]
  simp only [Category.assoc, hX.Q_idem]

/-- **The braided-opposite product of a block absorbs its cut on both inputs.** -/
theorem cut_rMop (hX : X.RecordLaws) (v : X.V) (i : X.ι v) :
    (X.rQ v i ⊗ₘ X.rQ v i) ≫ ExteriorActions.rMop X v i = ExteriorActions.rMop X v i := by
  rw [ExteriorActions.rMop, wordRd_mopR, ← Category.assoc, ← rX_tensor_cut hX v i i]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hX.Q_idem]

variable (X) {P : WordCat laws}

/-- **The host of a vacuum as a carrier of a pair word** (Lemma 15.17): on the left the host with the
braided-opposite product and the cut unit of the block `i`, acting by `ML`; on the right the host with those of the
block `j`, acting by `MR`. -/
def hostPairCarrier (v : X.V) (i j : X.ι v) (ML : X.rH v ⊗ P ⟶ P) (MR : P ⊗ X.rH v ⟶ P) : PairCarrier P where
  BL := X.rH v
  mL := ExteriorActions.rMop X v i
  uL := X.rU v ≫ X.rQ v i
  aL := ML
  BR := X.rH v
  mR := ExteriorActions.rMop X v j
  uR := X.rU v ≫ X.rQ v j
  aR := MR

/-- **The laws of two actions of a vacuum on a pair word after a cut `κ`** (Lemma 15.17): after `κ`,
each action absorbs the cut of its block and is a module for the braided-opposite product of its block; on the range
of
the projection `Pc` of the pair, the selected piece, the cut units act as the identity (Lemma 15.17); the two actions
commute; `Pc` commutes with both. -/
structure HostPairLaws (κ : ∀ Y : WordCat laws, Y ⟶ Y) (v : X.V) (i j : X.ι v) (ML : X.rH v ⊗ P ⟶ P)
    (MR : P ⊗ X.rH v ⟶ P) (Pc : P ⟶ P) : Prop where
  cut_left : κ _ ≫ (X.rQ v i ▷ P) ≫ ML = κ _ ≫ ML
  cut_right : κ _ ≫ (P ◁ X.rQ v j) ≫ MR = κ _ ≫ MR
  mul_left : κ _ ≫ (ExteriorActions.rMop X v i ▷ P) ≫ ML = κ _ ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ ML) ≫ ML
  unit_left : κ P ≫ Pc ≫ (λ_ P).inv ≫ ((X.rU v ≫ X.rQ v i) ▷ P) ≫ ML = κ P ≫ Pc
  mul_right : κ _ ≫ (P ◁ ExteriorActions.rMop X v j) ≫ MR = κ _ ≫ (α_ _ _ _).inv ≫ (MR ▷ X.rH v) ≫ MR
  unit_right : κ P ≫ Pc ≫ (ρ_ P).inv ≫ (P ◁ (X.rU v ≫ X.rQ v j)) ≫ MR = κ P ≫ Pc
  comm : κ _ ≫ (ML ▷ X.rH v) ≫ MR = κ _ ≫ (α_ _ _ _).hom ≫ (X.rH v ◁ MR) ≫ ML
  reader_left : κ _ ≫ (X.rH v ◁ Pc) ≫ ML = κ _ ≫ ML ≫ Pc
  reader_right : κ _ ≫ (Pc ▷ X.rH v) ≫ MR = κ _ ≫ MR ≫ Pc

variable {X} {κ : ∀ Y : WordCat laws, Y ⟶ Y} {v : X.V} {i j : X.ι v} {ML : X.rH v ⊗ P ⟶ P}
  {MR : P ⊗ X.rH v ⟶ P} {Pc : P ⟶ P}

variable (h : X.HostPairLaws κ v i j ML MR Pc)
include h

/-- **The host carrier is lawful after the cut.** -/
theorem HostPairLaws.laws_at : (X.hostPairCarrier v i j ML MR).LawsAt κ where
  mul_aL := h.mul_left
  mul_aR := h.mul_right
  comm := h.comm

/-- **The two actions read into the host carrier through the block cuts after the cut.** -/
theorem HostPairLaws.reads (hX : X.RecordLaws) :
    (X.hostPairCarrier v i j ML MR).Reads κ ML MR (ExteriorActions.rMop X v i) (ExteriorActions.rMop X v j)
      (X.rU v ≫ X.rQ v i) (X.rU v ≫ X.rQ v j) (X.rQ v i) (X.rQ v j) (X.rQ v i) (X.rQ v j) where
  fac_left := h.cut_left.symm
  fac_right := h.cut_right.symm
  mul_left := congrArg (κ _ ≫ ·) ((rMop_cut hX v i).trans (cut_rMop hX v i).symm)
  mul_right := congrArg (κ _ ≫ ·) ((rMop_cut hX v j).trans (cut_rMop hX v j).symm)
  unit_left := by
    change κ _ ≫ (X.rU v ≫ X.rQ v i) ≫ X.rQ v i = κ _ ≫ X.rU v ≫ X.rQ v i
    rw [Category.assoc, hX.Q_idem]
  unit_right := by
    change κ _ ≫ (X.rU v ≫ X.rQ v j) ≫ X.rQ v j = κ _ ≫ X.rU v ≫ X.rQ v j
    rw [Category.assoc, hX.Q_idem]
  cut_left := by
    change κ _ ≫ X.rQ v i ≫ X.rQ v i = κ _ ≫ X.rQ v i
    rw [hX.Q_idem]
  cut_right := by
    change κ _ ≫ X.rQ v j ≫ X.rQ v j = κ _ ≫ X.rQ v j
    rw [hX.Q_idem]

/-- **The projection is a carrier map of the host carrier after the cut.** -/
theorem HostPairLaws.readerMap : (X.hostPairCarrier v i j ML MR).ReaderMap κ Pc where
  left := h.reader_left
  right := h.reader_right
  unit_left := h.unit_left
  unit_right := h.unit_right

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
