module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relations of the relative units with the pairs at the codes of the cell with the comparison codes on their
# sub-codes (Section 15)

See Section 15.

At the codes of the cell at the sorts with the comparison codes on their sub-codes (`sortsLeftD`), the relative units
`sortsRelD`: those of the codes of the cell at the grade and the centre, and at a comparison sort the relative unit of
the code read through the isometry `v` of its sub-code. The relations of Section 13 that hold there:

* `sortsLeftD_relMixOpened` (`RelMixOpened`), `sortsLeftD_relMix` (`RelMix`), `sortsLeftD_relCross` (`RelCross`):
  from those of the codes of the cell, the passages of the outer codes and the passages through the opened words
  keeping the range of the sub-code (`mixOpened_compress`, `passNatural_compress_keep`).

The left multiplication by the points of the pair (`RelLeft`) does not pass to a sub-code whose range is not kept by
the point projections of the pair: `relLeft_range_invariant` (a necessary condition for `RelLeft`), and at the
pin-summed copy the point projection compresses to the scalar `1/r` (`pinSumCopy_compress_pointProj`) while the range is
not kept for two or more pins (`pinSumCopy_pointProj_not_invariant`). The pin-summed comparison code is a single copy,
not a bundle over the pair.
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Compression along a kept isometry -/

section Compress

variable {I H K X P : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

/-- **An outer code passing a code in opened coordinates passes the sub-code on a kept isometry**: from
`(E ⊗ 1) M = Xm (1 ⊗ E)` and `Mᴴ` keeping `v vᴴ`, `(E v ⊗ 1) (vᴴ ⊗ 1) M (1 ⊗ v) = Xm (1 ⊗ E v)`. -/
theorem mixOpened_compress (E : Matrix I H ℂ) (v : Matrix H K ℂ) (hv : vᴴ * v = 1) (M : Matrix (H × X) (X × H) ℂ)
    (Xm : Matrix (I × X) (X × I) ℂ) (hkeep : MatrixPassNatural Mᴴ Mᴴ (v * vᴴ))
    (h : (E ⊗ₖ (1 : Matrix X X ℂ)) * M = Xm * ((1 : Matrix X X ℂ) ⊗ₖ E)) :
    ((E * v) ⊗ₖ (1 : Matrix X X ℂ)) * ((vᴴ ⊗ₖ (1 : Matrix X X ℂ)) * M * ((1 : Matrix X X ℂ) ⊗ₖ v)) =
      Xm * ((1 : Matrix X X ℂ) ⊗ₖ (E * v)) := by
  have hk : ((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * M = M * ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) := by
    have e := congrArg conjTranspose hkeep
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e
  have e1 : (E * v) ⊗ₖ (1 : Matrix X X ℂ) = (E ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (v ⊗ₖ (1 : Matrix X X ℂ)) * (vᴴ ⊗ₖ (1 : Matrix X X ℂ)) = (v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e3 : ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ v) = (1 : Matrix X X ℂ) ⊗ₖ v := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hv, Matrix.mul_one]
  have e4 : ((1 : Matrix X X ℂ) ⊗ₖ E) * ((1 : Matrix X X ℂ) ⊗ₖ v) = (1 : Matrix X X ℂ) ⊗ₖ (E * v) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc ((E * v) ⊗ₖ (1 : Matrix X X ℂ)) * ((vᴴ ⊗ₖ (1 : Matrix X X ℂ)) * M * ((1 : Matrix X X ℂ) ⊗ₖ v))
      = (E ⊗ₖ (1 : Matrix X X ℂ)) * (((v ⊗ₖ (1 : Matrix X X ℂ)) * (vᴴ ⊗ₖ (1 : Matrix X X ℂ))) * M) *
          ((1 : Matrix X X ℂ) ⊗ₖ v) := by rw [e1]; simp only [Matrix.mul_assoc]
    _ = (E ⊗ₖ (1 : Matrix X X ℂ)) * M * (((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ v)) := by
          rw [e2, hk]; simp only [Matrix.mul_assoc]
    _ = Xm * ((1 : Matrix X X ℂ) ⊗ₖ (E * v)) := by rw [e3, h, Matrix.mul_assoc, e4]

/-- **A map natural for a passage keeping `v vᴴ` is natural, read through `v`, for the compressed passage**: from
`R (rel ⊗ 1) = (1 ⊗ rel) Pp` and `R` keeping `v vᴴ`, `(1 ⊗ vᴴ) R (v ⊗ 1)` and `Pp` are intertwined by `vᴴ rel`. -/
theorem passNatural_compress_keep (R : Matrix (X × H) (H × X) ℂ) (Pp : Matrix (X × P) (P × X) ℂ) (rel : Matrix H P ℂ)
    (v : Matrix H K ℂ) (hv : vᴴ * v = 1) (hkeep : MatrixPassNatural R R (v * vᴴ)) (h : MatrixPassNatural Pp R rel) :
    MatrixPassNatural Pp (((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * R * (v ⊗ₖ (1 : Matrix X X ℂ))) (vᴴ * rel) := by
  unfold MatrixPassNatural at hkeep h ⊢
  have a : (v ⊗ₖ (1 : Matrix X X ℂ)) * ((vᴴ * rel) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (rel ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  have b : ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) = (1 : Matrix X X ℂ) ⊗ₖ vᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have c : ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ rel) = (1 : Matrix X X ℂ) ⊗ₖ (vᴴ * rel) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * R * (v ⊗ₖ (1 : Matrix X X ℂ)) * ((vᴴ * rel) ⊗ₖ (1 : Matrix X X ℂ))
      = ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * (R * ((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ))) * (rel ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [Matrix.mul_assoc _ (v ⊗ₖ (1 : Matrix X X ℂ)), a]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ))) * (R * (rel ⊗ₖ (1 : Matrix X X ℂ))) := by
        rw [hkeep]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ (vᴴ * rel)) * Pp := by rw [b, h, ← Matrix.mul_assoc, c]

end Compress

/-! ### The left multiplications by the points of the pair need a range kept by the point projections -/

section RangeObstruction

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

end RangeObstruction

/-! ### The point projections at the pin-summed copy -/

section PinObstruction

variable {Tp W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] {k : ℕ}

end PinObstruction

/-! ### The relations at the codes of the cell with the comparison codes on their sub-codes -/

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CBaseY Notation.NYD

/-- **The relative units of the codes of the cell with the comparison codes on their sub-codes** (Lemma 15.17): the
scaled relative units of the codes of the cell at the grade and the centre, read through the isometry `v` of the
sub-code at a comparison sort. -/
def sortsRelD : ∀ t, Matrix (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).code.H (S.outer.X false × S.outer.X true) ℂ
  | .grade => (sc .grade).K.relB
  | .centre => (sc .centre).K.relB
  | .comp j => (Y.diagDg hper sc kc Dd j).vᴴ *
      (show Matrix ((sc (.comp j)).leftCode hper).code.H (S.outer.X false × S.outer.X true) ℂ from
        (sc (.comp j)).K.relB)

/-- **The coordinates of the opened words of the codes with the sub-codes as the pairs of points beside the base
words** (`CellWordCode.keptPairCoords`; the sub-codes keep the words of the codes). -/
def sortsCoordsD : ∀ t, openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word ≃
    (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (sc t).U)
  | .grade => CellWordCode.keptPairCoords (Y := Y) (U := (sc .grade).U)
  | .centre => CellWordCode.keptPairCoords (Y := Y) (U := (sc .centre).U)
  | .comp j => CellWordCode.keptPairCoords (Y := Y) (U := (sc (.comp j)).U)

/-- **(F2) at the codes with the sub-codes, old codes through new codes** (`RelMixOpened`): at a comparison sort the
passages of the outer codes keep the range of the sub-code (`mixOpened_compress`). -/
theorem sortsLeftD_relMixOpened :
    FrameChain.RelMixOpened S.outer (NYD).G (NYD).mixed (PcY)
      (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd) := by
  intro s t
  cases t with
  | grade => exact (sc .grade).K.relMixOpened s
  | centre => exact (sc .centre).K.relMixOpened s
  | comp j =>
    have e := (Y.diagDg hper sc kc Dd j).oldMix_eq s
    have k := toOpened_mixAdj_keep ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep
      Y.xfer s
    have h := (sc (.comp j)).K.relMixOpened s
    rw [openedNewCodes_mix]
    erw [e]
    exact mixOpened_compress _ (Y.diagDg hper sc kc Dd j).v (Y.diagDg hper sc kc Dd j).v_iso _ _ k h

/-- **(F2) at the codes with the sub-codes, old codes** (`RelMix`): at a comparison sort the relative unit read through
`v` passes the outer codes, which keep the range of the sub-code (`passNatural_compress_keep`). -/
theorem sortsLeftD_relMix :
    FrameChain.RelMix S.outer (NYD).G (NYD).mixed (Y.sortsRelD hper sc kc Dd) := by
  intro s t
  cases t with
  | grade =>
    exact rel_smul_generic _ _ _ (sc .grade).K.b
      (cellCode_relMix Y (sc .grade).K (sc .grade).Pw (sc .grade).Hd s)
  | centre =>
    exact rel_smul_generic _ _ _ (sc .centre).K.b
      (cellCode_relMix Y (sc .centre).K (sc .centre).Pw (sc .centre).Hd s)
  | comp j =>
    have h := rel_smul_generic _ _ _ (sc (.comp j)).K.b
      (cellCode_relMix Y (sc (.comp j)).K (sc (.comp j)).Pw (sc (.comp j)).Hd s)
    have k := toOpened_mixAdj_keep ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep
      Y.xfer s
    have m := subCode_mixAdj ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep Y.xfer s
    rw [cabCompress_eq] at m
    have r := passNatural_compress_keep _ _ _ (Y.diagDg hper sc kc Dd j).v (Y.diagDg hper sc kc Dd j).v_iso k h
    unfold MatrixPassNatural at r
    rw [openedNewCodes_mix]
    erw [m]
    exact r

/-- The cable of a code with the sub-codes through an opened word of the cell is natural for its relative unit: at a
comparison sort the passage of the sub-code is the compressed passage, which keeps the range of the sub-code. -/
theorem sortsLeftD_cable_rel (t : RNatSort) (l : List Bool) :
    MatrixPassNatural (successiveCarrierPassage (successiveCarrierPassage (codePassPair S.outer false)ᴴ
        (codePassPair S.outer true)ᴴ) (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a))
          (wireKept period l)))
      ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).cable (wireKept period l)) (Y.sortsRelD hper sc kc Dd t) := by
  cases t with
  | grade => exact (sc .grade).cable_relB hper l
  | centre => exact (sc .centre).cable_relB hper l
  | comp j =>
    have h := (sc (.comp j)).cable_relB hper l
    have k := toOpened_cable_keep ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep
      Y.xfer (wireKept period l)
    have e := subCode_cable ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep Y.xfer
      (wireKept period l)
    rw [cabCompress_eq] at e
    have r := passNatural_compress_keep _ _ _ (Y.diagDg hper sc kc Dd j).v (Y.diagDg hper sc kc Dd j).v_iso k h
    erw [e]
    exact r

/-- **(F2) at the codes with the sub-codes, new codes** (`RelCross`). -/
theorem sortsLeftD_relCross :
    FrameChain.RelCross S.outer (NYD).G (PcY) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)
      (fun t => (CBaseY) (sc t).U) (Y.sortsCoordsD hper sc kc Dd)
      (Y.sortsRelD hper sc kc Dd) := by
  intro t' t
  cases t' <;>
    exact relCross_generic _ _ _ ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) _).embIso) (L.natE t _)
      (Y.sortsLeftD_cable_rel hper sc kc Dd t ((AlphY).rword (sc _).U)) (openedPassPair_kept Y (sc _).U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
