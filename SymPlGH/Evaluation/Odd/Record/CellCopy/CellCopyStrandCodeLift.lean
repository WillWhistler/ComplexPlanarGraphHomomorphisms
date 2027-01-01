module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandWord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedIdWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The transported adjoint passage of the strand on the code at a position pair beside the lift at the cell
(Lemma 15.17)

Lemma 15.17 (at independent slots the crossing is the restriction to the realization of the
second object of the passage of the first through the physical word), Lemma 15.17 (the copies over the position pairs).

For a word `w` of the cell carried to a position pair `d` (the code at `d`) and the vacuum lift `x` kept at the cell:

* `crossK_algebra` (matrix algebra): `K = C P`, `P = D R`, `R A = A`, `A D = D A`, `D D = D` give `K (A D) = C (A D)`;
* `copyTransport_idTensor_split`: the transport of the adjoint passage followed by the passage, read on the pairs of
  coordinates of the code word and of the lift, is the transported identity of the lift moved past the code word
  after the right rule of the transported identity of the code word;
* `strandAdj_codeLift_K`: **on the range `A D` of a projection `A` of the code word at `d` (fixed by the transported
  identity of the code word there) beside the transported identity `D` of the lift moved past the code word, the
  transported adjoint passage of the strand is the adjoint of the physical cable** (`copyStrandCore`).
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

section Algebra

variable {M N : Type} [Fintype M] [DecidableEq M]

/-- **The adjoint passage on the joint range when the cable absorbs the lift**: `K = C P`, `P = D R`, `C D = C`,
`R A = A` give `K (A D) = C (A D)`. -/
theorem crossK_algebra' (K C : Matrix N M ℂ) (P Dm R A : Matrix M M ℂ) (hK : K = C * P) (hP : P = Dm * R)
    (hCD : C * Dm = C) (hRA : R * A = A) : K * (A * Dm) = C * (A * Dm) := by
  rw [hK, hP, ← Matrix.mul_assoc C, hCD, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRA]

end Algebra

section RealizedCore

open SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
  [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] {dg : MonoidalDagger Cg} {actg : ActualClass dg}
  {Dg : ChainData dg actg} {Lg : Type} (A : Realized Dg Lg) (lx : Lg)
  (q : ∀ b, Structure.Passage dg (A.obj lx) (Dg.letter b))

/-- **The adjoint of the realized cable of a letter absorbs the range projection of the letter on its source**:
the cable is compressed to the realization of the letter. -/
theorem letterCore_adjoint_proj (T : List Bool) :
    ((Dg.appendIso T (A.word lx)).hom ≫ (𝟙 (Dg.wordObj T) ⊗ₘ (dg.adjoint (A.ι lx) ≫ A.ι lx)) ≫
      (Dg.appendIso T (A.word lx)).inv) ≫ dg.adjoint (RNatCell.letterCore A lx q T) =
    dg.adjoint (RNatCell.letterCore A lx q T) := by
  have hι := A.ι_iso lx
  simp only [RNatCell.letterCore, RNatCell.realizedLetterCable, adjoint_comp', Dg.appendIso_adjoint_inv,
    adjoint_whiskerLeft', adjoint_whiskerRight', Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.id_tensorHom]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hι, Category.comp_id]

end RealizedCore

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
  Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL

section CodeLift

variable (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY))

open scoped Notation.UD_WD_etc Notation.XC Notation.PJX_TDW

set_option maxHeartbeats 1600000 in
/-- **The transported range projection of the code word at `d` beside the lift, on the pairs of coordinates**: the
transported identity of the lift moved past the code word after the right rule of the transported identity of the
code word. -/
theorem copyTransport_idTensor_split :
    (copyTransport Y (copyStrandPassFAdj Y x UD ≫ copyStrandPassF Y x UD)).submatrix (COLSD) (COLSD) =
      (TDW) * (RTD) := by
  have hφ := congrArg InducedCategory.Hom.hom (copyStrandPassFAdj_tensor_id Y x UD)
  have a0 : copyTransport Y (copyStrandPassFAdj Y x UD ≫ copyStrandPassF Y x UD) =
      copyTransportE Y ((FAlphY).realize (copyStrandPassFAdj Y x UD ≫ copyStrandPassF Y x UD).hom) := rfl
  have b0 : copyTransport Y (𝟙 UD ⊗ₘ 𝟙 (copyLiftLetter Y x)) =
      copyTransportE Y ((FAlphY).realize (𝟙 UD ⊗ₘ 𝟙 (copyLiftLetter Y x)).hom) := rfl
  have e0 := congrArg (fun k => copyTransportE Y ((FAlphY).realize k)) hφ
  have h0 := (a0.trans e0).trans b0.symm
  have h1 := copyTransport_realize_tensorHom Y (𝟙 UD) (𝟙 (copyLiftLetter Y x))
  have hL' := ltensor_eq_ltensorMat Y (copyBase Y UD) (copyTransport Y (𝟙 (copyLiftLetter Y x)))
  have h2 := congrArg (fun M => M.submatrix (RHOD) (RHOD)) (h1.trans (congrArg (· * _) hL'))
  have h3 := (Matrix.submatrix_mul_equiv
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι)
      (copyTransport Y (𝟙 (copyLiftLetter Y x))))
    (Fine.rtensor (copyBase Y (copyLiftLetter Y x)) (copyTransport Y (𝟙 UD))) (RHOD) (RHOD) (RHOD)).symm
  exact ((congrArg (fun M => M.submatrix (COLSD) (COLSD)) h0).trans h2).trans h3

set_option maxHeartbeats 1600000 in
/-- The transported identity of the lift moved past the code word is idempotent. -/
theorem tdw_idem : (TDW) * (TDW) = TDW := by
  have hc := Y.O.res.compPass_unitary' (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d w)))
  have hm := ltensorMat_mul (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι) hc.2
    (copyTransport Y (𝟙 (copyLiftLetter Y x))) (copyTransport Y (𝟙 (copyLiftLetter Y x)))
  have r : copyTransport Y (𝟙 (copyLiftLetter Y x)) =
      copyTransportE Y ((FAlphY).rproj (FreeMonoidalCategory.of (LFX[x]))) :=
    congrArg (copyTransportE Y) ((FAlphY).realize_id (FreeMonoidalCategory.of (LFX[x])))
  have p : (FAlphY).rproj (FreeMonoidalCategory.of (LFX[x])) ≫ (FAlphY).rproj (FreeMonoidalCategory.of (LFX[x])) =
      (FAlphY).rproj (FreeMonoidalCategory.of (LFX[x])) := by
    simp only [Detectors.Alpha.Realized.rproj, Category.assoc,
      reassoc_of% ((FAlphY).rincl_iso (FreeMonoidalCategory.of (LFX[x])))]
  have hi : copyTransport Y (𝟙 (copyLiftLetter Y x)) * copyTransport Y (𝟙 (copyLiftLetter Y x)) =
      copyTransport Y (𝟙 (copyLiftLetter Y x)) :=
    (congrArg₂ (· * ·) r r).trans (((copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) p)).trans
      r.symm)
  have hs := Matrix.submatrix_mul_equiv
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι)
      (copyTransport Y (𝟙 (copyLiftLetter Y x))))
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι)
      (copyTransport Y (𝟙 (copyLiftLetter Y x)))) (RHOD) (RHOD) (RHOD)
  exact hs.trans (congrArg (fun M => M.submatrix (RHOD) (RHOD)) (hm.symm.trans
    (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι)) hi)))

set_option maxHeartbeats 1600000 in
/-- **The adjoint of the transported physical cable absorbs the transported identity of the lift moved past the code
word**: the cable is compressed to the realization of the lift. -/
theorem coreAdj_mul_tdw :
    ((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD) * (TDW) =
      ((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD) := by
  have e1 := letterCore_adjoint_proj (FAlphY) (LFX[x]) (QFX[x]) ((FAlphY).rword UD)
  have e2 := (copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) e1)
  have e3 := copyTransportE_adjoint Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) ((FAlphY).rword UD))
  have e4 := copyTransportE_appendIso_tensorHom Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)))
    ((PJX))
  have e5 : copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have e6 : copyTransportE Y ((PJX)) =
      copyTransport Y (𝟙 (copyLiftLetter Y x)) :=
    (congrArg (copyTransportE Y) ((FAlphY).realize_id (FreeMonoidalCategory.of (LFX[x])))).symm
  have e7 : Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).word (LFX[x]))))
      (copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)))) = 1 :=
    (congrArg (Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).word (LFX[x]))))) e5).trans
      ((Fine.rtensor_eq_rtensorMat _ _).trans Fine.rtensorMat_one)
  have hL := ltensor_eq_ltensorMat Y ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))
    (copyTransportE Y ((PJX)))
  have hT : (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).hom ≫
      (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ (PJX)) ≫
      ((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).inv)).submatrix (COLSD) (COLSD) = TDW := by
    have k := congrArg (fun M => M.submatrix (RHOD) (RHOD)) (e4.trans ((congrArg (fun M =>
      Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))
        (copyTransportE Y ((PJX))) * M) e7).trans
      ((Matrix.mul_one _).trans (hL.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY)
        ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))) Y.O.sort Y.O.res.ι)) e6)))))
    have k1 := (Matrix.submatrix_submatrix _ _ _ _ _).symm.trans k
    have hf : (⇑(COLSD)) = (Prod.map id ((FWAY) ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).symm) ∘ ⇑(RHOD) :=
      funext fun _ => rfl
    exact (congrArg₂ (fun r c => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD)
      ((FAlphY).word (LFX[x]))).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ
        (PJX)) ≫ ((FExtY).appendIso ((FAlphY).rword UD)
          ((FAlphY).word (LFX[x]))).inv)).submatrix r c) hf hf).trans k1
  have hm := Matrix.submatrix_mul_equiv
    ((copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) ((FAlphY).rword UD)))ᴴ)
    (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).hom ≫
      (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ (PJX)) ≫
      ((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).inv)) (ROWSD) (COLSD) (COLSD)
  have hc := (congrArg (· * copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).hom ≫
      (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ (PJX)) ≫
      ((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).inv)) e3.symm).trans (e2.trans e3)
  have fin := (congrArg ((((copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x])
      ((FAlphY).rword UD))))ᴴ).submatrix (ROWSD) (COLSD) * ·) hT.symm).trans
    (hm.trans (congrArg (fun M => M.submatrix (ROWSD) (COLSD)) hc))
  exact fin

set_option maxHeartbeats 1600000 in
/-- **The transported adjoint passage of the strand on the code at `d` beside the lift at the cell**
(Lemma 15.17): on the range `A D` of a matrix `A` fixed by the right rule of the transported identity of the code
word at `d`, beside the transported identity `D` of the lift moved past the code word, the transported adjoint
passage of the strand of `x` is the adjoint of the transported physical cable through the realization word of the
code word. -/
theorem strandAdj_codeLift_K (A : Matrix (Fin Y.O.k × (WD × XC)) (Fin Y.O.k × (WD × XC)) ℂ)
    (hRA : (RTD) * A = A) :
    (copyTransport Y (copyStrandPassFAdj Y x UD)).submatrix (ROWSD) (COLSD) * (A * (TDW)) =
      ((copyStrandCore Y x UD)ᴴ).submatrix (ROWSD) (COLSD) * (A * (TDW)) := by
  have h1 := copyTransport_strandPassAdj_core Y x UD
  have hK := (congrArg (fun M => M.submatrix (ROWSD) (COLSD)) h1).trans
    (Matrix.submatrix_mul_equiv ((copyStrandCore Y x UD)ᴴ)
      (copyTransport Y (copyStrandPassFAdj Y x UD ≫ copyStrandPassF Y x UD)) (ROWSD) (COLSD) (COLSD)).symm
  exact crossK_algebra' _ _ _ _ _ A hK (copyTransport_idTensor_split Y x d w) (coreAdj_mul_tdw Y x d w) hRA

end CodeLift

end RNatCell

end SymPlGH.Evaluation.Odd.Record
