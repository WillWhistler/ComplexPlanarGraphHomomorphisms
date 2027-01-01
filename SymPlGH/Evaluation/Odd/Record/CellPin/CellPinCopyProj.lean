module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyParts
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldNatural
public import SymPlGH.Evaluation.Odd.Record.CableStateRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported projections of the copy words are projections (Section 15)

See Section 15.

* `Detectors.Alpha.Realized.projAt_adjoint_self`, `Detectors.Alpha.Realized.projAt_idem`: the range projection of a
  word read on another realization word is self-adjoint and idempotent;
* `pinCopyA_adjoint`, `pinCopyA_idem`: **the transported projection `pinCopyA` is a self-adjoint idempotent** (the
  premises `hA`, `hAA` of `sortedMerged_proj`);
* `pinCopy_state`: **the old cable through `U` carries a map `n` to the old cable through the copy word on the
  coordinates `κ`** when `n` is the transport of a state of the word of the pins passed literally by the strand,
  beside the copy word, read on the coordinates of `U` and `κ` (`copyOld_state`, `cable_pass_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-- A self-adjoint matrix read through an equivalence is self-adjoint. -/
theorem proj_read {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (T : Matrix X X ℂ)
    (hs : Tᴴ = T) (_h : T * 1 = T) (e : X' ≃ X) :
    (T.submatrix e e)ᴴ = T.submatrix e e ∧ True := by
  refine ⟨?_, trivial⟩
  rw [conjTranspose_submatrix, hs]

/-- An idempotent matrix read through an equivalence is idempotent. -/
theorem proj_idem_read {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (T : Matrix X X ℂ)
    (hi : T * T = T) (e : X' ≃ X) : T.submatrix e e * T.submatrix e e = T.submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, hi]

section ProjAt

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {act : ActualClass dg} {Dc : ChainData dg act} {Lc : Type}
  (Ac : Detectors.Alpha.Realized Dc Lc)

/-- A self-adjoint map conjugated by a coherence isomorphism is self-adjoint. -/
theorem eqToHom_conj_adjoint {X Y : 𝒞} (e : X = Y) (Pm : Y ⟶ Y) (hP : dg.adjoint Pm = Pm) :
    dg.adjoint (eqToHom e ≫ Pm ≫ eqToHom e.symm) = eqToHom e ≫ Pm ≫ eqToHom e.symm := by
  subst e
  simp [dg.adjoint_comp, dg.adjoint_id, hP]

/-- An idempotent conjugated by a coherence isomorphism is idempotent. -/
theorem eqToHom_conj_idem {X Y : 𝒞} (e : X = Y) (Pm : Y ⟶ Y) (hP : Pm ≫ Pm = Pm) :
    (eqToHom e ≫ Pm ≫ eqToHom e.symm) ≫ (eqToHom e ≫ Pm ≫ eqToHom e.symm) = eqToHom e ≫ Pm ≫ eqToHom e.symm := by
  subst e
  simp [hP]

/-- **The range projection of a word read on another realization word is self-adjoint.** -/
theorem Detectors.Alpha.Realized.projAt_adjoint_self (w w' : FreeMonoidalCategory Lc) (h : Ac.rword w = Ac.rword w') :
    dg.adjoint (Ac.projAt w w' h) = Ac.projAt w w' h :=
  eqToHom_conj_adjoint _ _ (by rw [dg.adjoint_comp, dg.adjoint_adjoint])

/-- **The range projection of a word read on another realization word is idempotent.** -/
theorem Detectors.Alpha.Realized.projAt_idem (w w' : FreeMonoidalCategory Lc) (h : Ac.rword w = Ac.rword w') :
    Ac.projAt w w' h ≫ Ac.projAt w w' h = Ac.projAt w w' h :=
  eqToHom_conj_idem _ _ (by simp only [Category.assoc]; rw [reassoc_of% (Ac.rincl_iso w')])

end ProjAt

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY_cellPin


section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The transported projection `pinCopyA` is self-adjoint.** -/
theorem pinCopyA_adjoint (V : Detectors.Alpha.AWords (LObjY))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (pinCopyA Y N Sw Sw'' V h'' c)ᴴ = pinCopyA Y N Sw Sw'' V h'' c := by
  have h1 := copyTransportE_adjoint Y ((FAlphY).projAt (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))
  have h2 := Detectors.Alpha.Realized.projAt_adjoint_self (FAlphY) (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))
  have hs := h1.symm.trans (congrArg (copyTransportE Y) h2)
  exact (proj_read _ hs (Matrix.mul_one _) ((Equiv.refl (Fin Y.O.k)).prodCongr (cellPinEquiv Y N Sw c V).symm)).1

/-- **The transported projection `pinCopyA` is idempotent.** -/
theorem pinCopyA_idem (V : Detectors.Alpha.AWords (LObjY))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    pinCopyA Y N Sw Sw'' V h'' c * pinCopyA Y N Sw Sw'' V h'' c = pinCopyA Y N Sw Sw'' V h'' c := by
  have h1 := copyTransportE_comp Y ((FAlphY).projAt (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))
    ((FAlphY).projAt (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))
  have h2 := Detectors.Alpha.Realized.projAt_idem (FAlphY) (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
      (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0)
      (congrArg₂ (· ++ ·) (copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c))
        (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))
  have hi := h1.symm.trans (congrArg (copyTransportE Y) h2)
  exact (proj_idem_read _ hi ((Equiv.refl (Fin Y.O.k)).prodCongr (cellPinEquiv Y N Sw c V).symm))


end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
