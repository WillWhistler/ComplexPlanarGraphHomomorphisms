module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTrInterchange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The code projection at a pair commutes with the transported identity of the lift moved past the code
(hAD of the carried-code comparison; Lemmas 15.17 and 13.25)

See Lemmas 15.17 and 13.25.

* `tde_cast`: the transported identity of a letter moved past a word, read through casts of the two base words, is
  the identity moved past the cast word;
* `tdw_cell`: **the transported identity of the lift moved past the code word at a pair `d` is, on the coordinates
  of the cell, the transported identity of the lift at the cell moved past the cell word** (at the pair of the cell
  the lift is the lift of the cell);
* `codeAt_tdw_comm`: **hAD of the carried-code comparison**: the slot conjugate at `d` of the transported image of an
  endomorphism of the cell word beside the lift commutes with the transported identity of the lift moved past the word
  at `d` (`tr_interchange_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.FFamY Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord
  Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL Notation.XC Notation.FWT_LWX_etc

/-- The transported identity of a letter moved past a word, read through casts of the two base words. -/
theorem tde_cast {b b' lb lb' : Word (ShoreCharged ⊕ Bool)} (h : b = b') (h2 : lb = lb')
    (M : Matrix (Fin Y.O.k × Fine.wordTy (YB) lb) (Fin Y.O.k × Fine.wordTy (YB) lb) ℂ) :
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) b) Y.O.sort Y.O.res.ι) M).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (Fine.wordTy (YB)) h)).symm.prodCongr
          (Equiv.cast (congrArg (Fine.wordTy (YB)) h2)).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (Fine.wordTy (YB)) h)).symm.prodCongr
          (Equiv.cast (congrArg (Fine.wordTy (YB)) h2)).symm)) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) b') Y.O.sort Y.O.res.ι)
        (M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (Fine.wordTy (YB)) h2)).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (Fine.wordTy (YB)) h2)).symm)) := by
  subst h h2
  ext i j
  rfl

/-- `tde_cast` through equivalences equal to the casts. -/
theorem tde_cast' {b b' lb lb' : Word (ShoreCharged ⊕ Bool)} (h : b = b') (h2 : lb = lb')
    (eb : Fine.wordTy (YB) b ≃ Fine.wordTy (YB) b') (el : Fine.wordTy (YB) lb ≃ Fine.wordTy (YB) lb')
    (heb : eb = Equiv.cast (congrArg (Fine.wordTy (YB)) h)) (hel : el = Equiv.cast (congrArg (Fine.wordTy (YB)) h2))
    (M : Matrix (Fin Y.O.k × Fine.wordTy (YB) lb) (Fin Y.O.k × Fine.wordTy (YB) lb) ℂ) :
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) b) Y.O.sort Y.O.res.ι) M).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (eb.symm.prodCongr el.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (eb.symm.prodCongr el.symm)) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) b') Y.O.sort Y.O.res.ι)
        (M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr el.symm) ((Equiv.refl (Fin Y.O.k)).prodCongr el.symm)) := by
  subst heb hel
  exact tde_cast Y h h2 M

set_option maxHeartbeats 1600000 in
/-- **The transported identity of the lift moved past the code word at a pair, on the coordinates of the cell**, is
the transported identity of the lift at the cell moved past the cell word. -/
theorem tdw_cell (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY)) :
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d w))) Y.O.sort Y.O.res.ι)
        (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm)) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) w)) Y.O.sort Y.O.res.ι)
        ((CTY) (𝟙 (cellLiftLetter Y x))) := by
  have h2 : copyBase Y (copyLiftLetter Y x) = (CBaseY) (cellLiftLetter Y x) :=
    copyBase_atPair Y (cellPair₀ Y) (cellLiftLetter Y x)
  have h1 : copyBase Y (copyWordAt Y d w) = (CBaseY) w := copyBase_atPair Y d w
  have t := tde_cast' Y h1 h2 (copyBaseEquiv Y d w) (liftBaseEquiv Y x) rfl rfl
    (copyTransport Y (𝟙 (copyLiftLetter Y x)))
  have r : (copyTransport Y (𝟙 (copyLiftLetter Y x))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm) = (CTY) (𝟙 (cellLiftLetter Y x)) := by
    cases x <;> rfl
  exact t.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) w)) Y.O.sort Y.O.res.ι)) r)

set_option hygiene false in
local notation "ACd" d:max w:max e:max => (Y.O.res.α (cellExch Y d) ⊗ₖ
  (1 : Matrix (Fine.wordTy (YB) ((CBaseY) w) × XC) (Fine.wordTy (YB) ((CBaseY) w) × XC) ℂ)) *
  openWhiskerRight (XC) ((CTY) e) * ((Y.O.res.α (cellExch Y d))ᴴ ⊗ₖ
  (1 : Matrix (Fine.wordTy (YB) ((CBaseY) w) × XC) (Fine.wordTy (YB) ((CBaseY) w) × XC) ℂ))

set_option hygiene false in
local notation "TDd" d:max w:max => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d w)))
  Y.O.sort Y.O.res.ι) (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm))

set_option maxHeartbeats 1600000 in
/-- **hAD of the carried-code comparison**: at a pair `d`, the slot conjugate of the transported image of an
endomorphism `e` of a cell word beside the lift commutes with the transported identity of the lift moved past the word
at `d`. -/
theorem codeAt_tdw_comm (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY))
    (e : w ⟶ w) : (ACd d w e) * (TDd d w) = (TDd d w) * (ACd d w e) := by
  have t := tdw_cell Y x d w
  have hr : openWhiskerRight (XC) ((CTY) e) = rtensorMat ((CTY) e) (XC) := by
    ext ⟨a, u, l⟩ ⟨a', u', l'⟩
    simp only [openWhiskerRight, rtensorMat, Matrix.of_apply, Matrix.one_apply]
  have hk : (ACd d w e) = kronConj (Y.O.res.α (cellExch Y d)) (rtensorMat ((CTY) e) (XC)) := by
    rw [hr]
    unfold kronConj
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [t, hk]
  exact tr_interchange_conj Y (cellExch Y d) (cellLiftLetter Y x) e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
