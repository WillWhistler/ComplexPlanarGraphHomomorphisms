module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyDmHom
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPresentFix
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyWordMeet
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldMeet
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldAbsorb
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported projection of the copy word of `Sw''` fixes the copy of the presentation (Section 15)

See Section 15.

* `copyTransport_meet_fix`: **the transported identity of a word `u` read on the realization word of `w` fixes the
  transported identity of `w`** when the range projection of `w` is the meet of those of `w'` and `u`;
* `pinCopyJ_fix_copy`: **`pinCopyJ` fixes the transported identity of the copy word of `Sw`** (`copyCellWord_meet`);
* `pinCopyJ_fix_copyPresent`: **`pinCopyJ` fixes the copy of the presentation at `c`** (`cellCopy_presentFix`).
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
  Notation.Xc Notation.Wv Notation.SSY Notation.GW Notation.CRY

section Generic

variable {Yg Yg' : Type} [Fintype Yg] [DecidableEq Yg] [Fintype Yg'] [DecidableEq Yg']

/-- A matrix fixing a projection fixes what the projection fixes. -/
theorem fix_of_fix_fix {Zg : Type} {A B : Matrix Yg Yg ℂ} {Pm : Matrix Yg Zg ℂ} (hA : A * B = B) (hB : B * Pm = Pm) :
    A * Pm = Pm := by
  rw [← hB, ← Matrix.mul_assoc, hA]

/-- An idempotent fixes a product with itself on the left. -/
theorem idem_mul_of_eq_mul {E Fm Pm : Matrix Yg Yg ℂ} (hE : E * E = E) (h : Pm = E * Fm) : E * Pm = Pm := by
  rw [h, ← Matrix.mul_assoc, hE]

/-- **A matrix fixing another, read through an equivalence, fixes it there.** -/
theorem submatrix_mul_comm_of_fix {A B : Matrix Yg Yg ℂ} (h : A * B = B) (σ : Yg' ≃ Yg) :
    A.submatrix σ σ * B.submatrix σ σ = B.submatrix σ σ := by
  rw [Matrix.submatrix_mul_equiv, h]

end Generic

section Words

/-- **The transported identity of `u` read on the realization word of `w` fixes the transported identity of `w`**,
when the range projection of `w` is the meet of those of `w'` and `u`. -/
theorem copyTransport_meet_fix (w w' u : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
    (h' : (FAlphY).rword w = (FAlphY).rword u) (m : (FAlphY).ProjMeet w w' u h h') :
    ((FCTY) (𝟙 u)).submatrix (Prod.map id (Equiv.cast (congrArg (GW) h')))
        (Prod.map id (Equiv.cast (congrArg (GW) h'))) * (FCTY) (𝟙 w) = (FCTY) (𝟙 w) := by
  have hE := copyTransportE_projAt Y w u h'
  have q1 := copyTransport_id_eq Y w
  have qm := (congrArg (copyTransportE Y) m).trans
    (copyTransportE_comp Y ((FAlphY).projAt w w' h) ((FAlphY).projAt w u h'))
  have hid : (FCTY) (𝟙 u) * (FCTY) (𝟙 u) = (FCTY) (𝟙 u) :=
    (copyTransport_comp Y (𝟙 u) (𝟙 u)).symm.trans
      (copyTransport_congr_hom Y (f := 𝟙 u ≫ 𝟙 u) (g := 𝟙 u) (Category.comp_id (InducedCategory.Hom.hom (𝟙 u))))
  have hb : Function.Bijective (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h'))) :=
    ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (GW) h'))).bijective
  have hs := Matrix.submatrix_mul ((FCTY) (𝟙 u)) ((FCTY) (𝟙 u))
    (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h')))
    (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h')))
    (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h'))) hb
  have hEE : copyTransportE Y ((FAlphY).projAt w u h') * copyTransportE Y ((FAlphY).projAt w u h') =
      copyTransportE Y ((FAlphY).projAt w u h') :=
    (congrArg₂ (· * ·) hE hE).trans (hs.symm.trans ((congrArg (fun M => M.submatrix
      (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h')))
      (Prod.map (id : Fin Y.O.k → Fin Y.O.k) (Equiv.cast (congrArg (GW) h')))) hid).trans hE.symm))
  have key := idem_mul_of_eq_mul hEE qm
  exact (congrArg₂ (· * ·) hE.symm q1).trans (key.trans q1.symm)

end Words

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2

/-- **`pinCopyJ` fixes the transported identity of the copy word of `Sw`**, the range projection of the copy word of
`Sw` being the meet of those of `Sw'` and `Sw''` (`copyCellWord_meet`). -/
theorem pinCopyJ_fix_copy
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    pinCopyJ Y N Sw Sw'' h'' c *
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) =
      (copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm) := by
  have hm := copyCellWord_meet Y Sw Sw' Sw'' hch (newPairs Y N c)
  exact hm.2.elim fun h hh => hh.elim fun h' m => by
    have k := copyTransport_meet_fix Y (copyCellWord Y Sw (newPairs Y N c))
      (copyCellWord Y Sw' (newPairs Y N c)) (copyCellWord Y Sw'' (newPairs Y N c)) h h' m
    have k2 := submatrix_mul_comm_of_fix k ((Equiv.refl (Fin Y.O.k)).prodCongr (cellCopyEquiv Y N Sw c).symm)
    kernel_exact k2

/-- **`pinCopyJ` fixes the copy of the presentation at `c`** (Section 15): when the reading at the cell of
the identity of each cell word of `Sw` fixes the reading there of the isometry of its code (`cellCopy_presentFix`). -/
theorem pinCopyJ_fix_copyPresent
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
    (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hf : ∀ t, (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) *
        FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t)) :
    pinCopyJ Y N Sw Sw'' h'' c *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI c := by
  have hA := pinCopyJ_fix_copy Y N Sw Sw' Sw'' hch h'' c
  have hB := cellCopy_presentFix Y N Sw eI emb c hf
  kernel_exact fix_of_fix_fix hA hB

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
