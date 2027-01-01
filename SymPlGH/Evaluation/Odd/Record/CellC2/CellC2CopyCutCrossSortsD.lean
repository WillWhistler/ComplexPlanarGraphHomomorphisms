module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSorts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLiftPassDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelRefl

/-!
# The cell-level cut at every list of codes at the codes of the cell with the comparison codes on their sub-codes,
from the comparison at independent positions (Section 15)

See Section 15.

At the codes of the cell at the sorts with the comparison codes on their sub-codes (`sortsLeftD`) the opened words,
their coordinates and the half-passages of the words through the letters are those of the codes of the cell at the
sorts, and the inclusion of the sub-code of a comparison code is the inclusion of the code after the isometry `v` of
the sub-code. The cut is linear in the inclusions, so the merged relative passages and the merged codes at every
position pair carry over, the merged code being the transported projection of the code itself.

* `bridge_of_cableBridge`, `bridge_mul_right`, `mergedFix_mul_right`: the matrix algebra of the passage to sub-codes;
* `RNatCell.sortsD_bridgeG`: the bridge of a code with the pin cable of its host cable;
* `RNatCell.sortsD_mergedRel_pair`, `RNatCell.sortsD_mergedRel_at`, `RNatCell.sortsD_mergedRel_at_E0`: the merged
  relative passage of a code at every position pair;
* `RNatCell.sortsD_mergedCode_at`: the merged code at every position pair;
* `RNatCell.sortsLeftD_codePart_inputs`: the inputs of the code part;
* `RNatCell.cutCell_sortsD_of_cross`: **the cell-level cut at every list of codes and every list of pairs** from the
  comparison inputs (`cutCell_all_of_cross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section SubAlgebra

variable {A B T X H H' : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] [Fintype X]
  [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

/-- A bridge on the range of an isometry `E` is a bridge after `E`. -/
theorem bridge_of_cableBridge (Qm G : Matrix A (B × X) ℂ) (E : Matrix B H ℂ) (Ψ : B × X ≃ T)
    (hE : Eᴴ * E = 1)
    (h : Qm * (((E * Eᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (1 : Matrix T T ℂ).submatrix Ψ Ψ *
      (E ⊗ₖ (1 : Matrix X X ℂ))) = G * (E ⊗ₖ (1 : Matrix X X ℂ))) :
    Qm * (E ⊗ₖ (1 : Matrix X X ℂ)) = G * (E ⊗ₖ (1 : Matrix X X ℂ)) := by
  have hP : ((E * Eᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (1 : Matrix T T ℂ).submatrix Ψ Ψ *
      (E ⊗ₖ (1 : Matrix X X ℂ)) = E ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [Matrix.submatrix_one_equiv, Matrix.mul_one, ← mul_kronecker_mul, Matrix.mul_assoc, hE, Matrix.mul_one,
      Matrix.mul_one]
  rw [hP] at h
  exact h

/-- A bridge after `E` is a bridge after `E v`. -/
theorem bridge_mul_right (Qm G : Matrix A (B × X) ℂ) (E : Matrix B H ℂ) (v : Matrix H H' ℂ)
    (h : Qm * (E ⊗ₖ (1 : Matrix X X ℂ)) = G * (E ⊗ₖ (1 : Matrix X X ℂ))) :
    Qm * ((E * v) ⊗ₖ (1 : Matrix X X ℂ)) = G * ((E * v) ⊗ₖ (1 : Matrix X X ℂ)) := by
  have e : (E * v) ⊗ₖ (1 : Matrix X X ℂ) = (E ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

end SubAlgebra

section MergedFix

variable {K Pp Wu Xc I H H' : Type} [Fintype K] [DecidableEq K] [Fintype Pp] [DecidableEq Pp] [Fintype Wu]
  [DecidableEq Wu] [Fintype Xc] [DecidableEq Xc] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype H'] [DecidableEq H']

/-- The merged inclusion after `E v` is the merged inclusion after `E`, then `v`. -/
theorem mergedIncl_mul_right (st : Matrix (K × Pp) K ℂ) (e : I ≃ Pp × Wu) (E : Matrix I H ℂ) (v : Matrix H H' ℂ) :
    ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * (E * v)) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) *
        ((1 : Matrix K K ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ))) := by
  have hk : ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))) *
      ((1 : Matrix K K ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      (1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * (E * v)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hs : ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
        (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id *
        ((1 : Matrix K K ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      (((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))) *
        ((1 : Matrix K K ℂ) ⊗ₖ (v ⊗ₖ (1 : Matrix Xc Xc ℂ)))).submatrix
        (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
    ext i j
    rfl
  rw [Matrix.mul_assoc, hs, hk]

/-- A merged code fixing the merged inclusion after `E` fixes the merged inclusion after `E v`. -/
theorem mergedFix_mul_right (st : Matrix (K × Pp) K ℂ) (Ad : Matrix (K × (Wu × Xc)) (K × (Wu × Xc)) ℂ)
    (e : I ≃ Pp × Wu) (E : Matrix I H ℂ) (v : Matrix H H' ℂ)
    (h : Ad * ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      (stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * E) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) :
    Ad * ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * (E * v)) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      (stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ ((ofEquiv e * (E * v)) ⊗ₖ (1 : Matrix Xc Xc ℂ))).submatrix
          (fun c : (K × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  rw [mergedIncl_mul_right st e E v, ← Matrix.mul_assoc, h]

end MergedFix

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY



variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.BXY Notation.NYD

set_option hygiene false in
local notation "ID[" t "]" => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word

set_option hygiene false in
local notation "QD[" t "]" => (show Matrix (BXY × ID[t]) (ID[t] × BXY) ℂ from
  Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) t)

set_option hygiene false in
local notation "QSD" => fun t => Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) t

set_option hygiene false in
local notation "EmD[" t "]" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

set_option hygiene false in
local notation "eD[" t "]" => Y.sortsCoordsD hper sc kc Dd t

open scoped Notation.WuS Notation.LtS Notation.AD

set_option hygiene false in
local notation "GPD[" t "]" => ((Y.sortPinG (sc t) x * (cellPinFramePass Y x ⊗ₖ
  (1 : Matrix (WuS[t]) (WuS[t]) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
  ((Equiv.refl _).prodCongr ((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
  (((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

/-- The inclusion of a code with the comparison codes on their sub-codes is an isometry. -/
theorem sortsD_emb_iso (t : RNatSort) : (EmD[t])ᴴ * EmD[t] = 1 :=
  (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso

/-- **The bridge of a code with the comparison codes on their sub-codes with the pin cable of its host cable**
(Lemma 15.17): after the inclusion of the code, its passage through the vacuum lift `x` is the adjoint of the
reading of `sortG1` after the lift passing the pins; at a comparison sort the inclusion is the inclusion of the code
after the isometry of the sub-code. -/
theorem sortsD_bridgeG (x : Bool) (t : RNatSort) :
    QD[t] * (EmD[t] ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) = GPD[t] * (EmD[t] ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) := by
  cases t with
  | grade =>
    have e : Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) .grade = Y.sortOwnPass (sc .grade) x :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword (cellLiftLetter Y x))).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword (cellLiftLetter Y x)) .grade)
    rw [e]
    exact bridge_of_cableBridge _ _ _ _ (sc .grade).K.embR_iso (Y.sort_cableBridge (sc .grade) hper x)
  | centre =>
    have e : Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) .centre = Y.sortOwnPass (sc .centre) x :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword (cellLiftLetter Y x))).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword (cellLiftLetter Y x)) .centre)
    rw [e]
    exact bridge_of_cableBridge _ _ _ _ (sc .centre).K.embR_iso (Y.sort_cableBridge (sc .centre) hper x)
  | comp j =>
    have e : Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) (.comp j) = Y.sortOwnPass (sc (.comp j)) x :=
      congrArg (SymPlGH.CopyPartition.reindexCarrierPassage
        (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword (cellLiftLetter Y x))).symm)).symm)
        (ownWireCable_eq_treeCable Y (NYD) (I := fun t => ID[t]) (Y.sortsLetterTqD hper sc kc Dd)
          ((AlphY).rword (cellLiftLetter Y x)) (.comp j))
    rw [e]
    exact bridge_mul_right _ _ _ (Dd j).v
      (bridge_of_cableBridge _ _ _ _ (sc (.comp j)).K.embR_iso (Y.sort_cableBridge (sc (.comp j)) hper x))

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XA XA ℂ)

set_option hygiene false in
local notation "QDA[" t "]" => (show Matrix (XA × ID[t]) (ID[t] × XA) ℂ from Y.sortsOwnPassD hper sc kc Dd L A t)

set_option hygiene false in
local notation "QSDA" => fun t => Y.sortsOwnPassD hper sc kc Dd L A t

set_option hygiene false in
local notation "GPDA[" t "]" => ((Rp t * ((S.outer.framePassage (Fine.wordCar (PcY) ((CBaseY) A))
  (Fine.lastTwo Y.O.sort))ᴴ ⊗ₖ (1 : Matrix (WuS[t]) (WuS[t]) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm)ᴴ).submatrix
  ((Equiv.refl _).prodCongr ((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))))
  (((eD[t]).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))

set_option hygiene false in
local notation "HBR" => ∀ t, QDA[t] * (EmD[t] ⊗ₖ ONEA) = GPDA[t] * (EmD[t] ⊗ₖ ONEA)

set_option hygiene false in
local notation "HMR" => ∀ t, ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
    ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Rp t)ᴴ.submatrix (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
      (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
      (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
  Lt t * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ))

set_option maxHeartbeats 1000000 in
/-- **The relative passage of a word `A` through a code with the comparison codes on their sub-codes, merged at
the pair of the cell, is the transport of a host cable `Lt` after the merged inclusion of the code** (Lemma 15.17),
from the bridge `hBr` of each code with the pin cable of a pin reading `Rp` and the step merge `hMR` of `Rp` at the
pair of the cell. -/
theorem strandSortsD_mergedRel_pair {A : Detectors.Alpha.AWords (LObjY)}
    (Lt : ∀ t : RNatSort, Matrix (Fin Y.O.k × (XA × WuS[t])) (Fin Y.O.k × (WuS[t] × XA)) ℂ)
    (Rp : ∀ t : RNatSort, Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × WuS[t]) × XA)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (XA × WuS[t])) ℂ)
    (hBr : HBR) (hMR : HMR) (t : RNatSort) :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          strandCodeRelCoords Y (NYD) (fun t => (sc t).U)
            (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) A (QSDA) t).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      Lt t * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (EmD[t] ⊗ₖ ONEA).submatrix
          (Prod.map (eD[t]).symm id) id).submatrix frameColsEquiv id := by
  have hF := framePassage_pair (Fine.wordCar (PcY) ((CBaseY) A)) (Fine.lastTwo Y.O.sort)
    ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1) ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2)
  have hR := relPass_of_bridge (QDA[t]) (EmD[t] ⊗ₖ ONEA) (EmD[t] ⊗ₖ ONEA) (eD[t]) (pinEquiv Y) (Rp t)
    (S.outer.framePassage (Fine.wordCar (PcY) ((CBaseY) A)) (Fine.lastTwo Y.O.sort))
    (slotPairPass (Fine.wordCar (PcY) ((CBaseY) A))) hF
    (slotPairPass_unitary (Fine.wordCar (PcY) ((CBaseY) A))).1 (hBr t)
  have hg := relBox_eq_sub (slotPairPass (Fine.wordCar (PcY) ((CBaseY) A))) (eD[t]) (QDA[t]) (EmD[t])
  have hR2 := hg.trans hR
  have hS := single_star_algebra (stepOne S.outer Y.O (cellPair₀ Y))ᴴ _ _ _ _ (Lt t) hR2 (hMR t)
  exact hS

set_option maxHeartbeats 1000000 in
/-- **The relative passage of the lift through a code with the comparison codes on their sub-codes, merged at the
pair of the cell, is the transport of its host cable after the merged inclusion of the code** (Lemma 15.17). -/
theorem sortsD_mergedRel_pair (x : Bool) (t : RNatSort) :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (BXY × WuS[t]) (BXY × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          codeRelCoords Y (NYD) (fun t => (sc t).U)
            (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) x (QSD) t).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      LtS[t] * ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (EmD[t] ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)).submatrix
          (Prod.map (eD[t]).symm id) id).submatrix frameColsEquiv id := by
  kernel_exact strandSortsD_mergedRel_pair Y hper sc kc Dd L (A := cellLiftLetter Y x) (fun t => LtS[t])
    (fun t => Y.sortPinG (sc t) x) (fun t => sortsD_bridgeG Y hper sc kc Dd L x t)
    (fun t => Y.sort_mergeReadG (sc t) x) t

/-- **The merged relative passage of a word `A` through a code with the comparison codes on their sub-codes at
every position pair** (Lemma 15.17): `M_d = G_d J_d` with `G_d = (α ⊗ 1) Lt (αᴴ ⊗ 1)`. -/
theorem strandSortsD_mergedRel_at {A : Detectors.Alpha.AWords (LObjY)}
    (Lt : ∀ t : RNatSort, Matrix (Fin Y.O.k × (XA × WuS[t])) (Fin Y.O.k × (WuS[t] × XA)) ℂ)
    (Rp : ∀ t : RNatSort, Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × WuS[t]) × XA)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (XA × WuS[t])) ℂ)
    (hBr : HBR) (hMR : HMR) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          strandCodeRelCoords Y (NYD) (fun t => (sc t).U)
            (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) A (QSDA) t).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      ((AD[d] ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) * Lt t *
          ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ))) *
        ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (EmD[t] ⊗ₖ ONEA).submatrix
          (Prod.map (eD[t]).symm id) id).submatrix frameColsEquiv id := by
  have h0 := strandSortsD_mergedRel_pair Y hper sc kc Dd L Lt Rp hBr hMR t
  have hst := stepOne_slotTwist S.outer Y.O (pairSwap Y (cellPair₀ Y) d) d (cellPair₀ Y)
    (pairSwap_slot_false Y (cellPair₀ Y) d) (pairSwap_slot_true Y (cellPair₀ Y) d)
  have hα : (AD[d])ᴴ * AD[d] = 1 := mul_eq_one_comm.mp (Y.O.res.α_unitary _)
  have key := Fine.mergedFactor_of_conj (T := Fin Y.O.k) (P := S.outer.X false × S.outer.X true)
    (Yo := XA × WuS[t]) (Yo' := WuS[t] × XA) (AD[d]) hα (stepOne S.outer Y.O d)
    (stepOne S.outer Y.O (cellPair₀ Y)) hst
    (strandCodeRelCoords Y (NYD) (fun t => (sc t).U)
      (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) A (QSDA) t) (fun q => ((q.1, q.2.1), q.2.2))
    ((EmD[t] ⊗ₖ ONEA).submatrix (Prod.map (eD[t]).symm id) id)
    (fun q => ((q.1, q.2.1), q.2.2)) (Lt t) h0
  exact key

/-- **The merged relative passage of a code with the comparison codes on their sub-codes at every position pair**
(Lemma 15.17): `M_d = G_d J_d` with `G_d = (α ⊗ 1) G_(c₀) (αᴴ ⊗ 1)`. -/
theorem sortsD_mergedRel_at (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (BXY × WuS[t]) (BXY × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          codeRelCoords Y (NYD) (fun t => (sc t).U)
            (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) x (QSD) t).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      ((AD[d] ⊗ₖ (1 : Matrix (BXY × WuS[t]) (BXY × WuS[t]) ℂ)) * LtS[t] *
          ((AD[d])ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ))) *
        ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (EmD[t] ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)).submatrix
          (Prod.map (eD[t]).symm id) id).submatrix frameColsEquiv id := by
  kernel_exact strandSortsD_mergedRel_at Y hper sc kc Dd L (A := cellLiftLetter Y x) (fun t => LtS[t])
    (fun t => Y.sortPinG (sc t) x) (fun t => sortsD_bridgeG Y hper sc kc Dd L x t)
    (fun t => Y.sort_mergeReadG (sc t) x) t d

/-- **`strandSortsD_mergedRel_at` on the coordinates of the inclusion of the code.** -/
theorem strandSortsD_mergedRel_at_E0 {A : Detectors.Alpha.AWords (LObjY)}
    (Lt : ∀ t : RNatSort, Matrix (Fin Y.O.k × (XA × WuS[t])) (Fin Y.O.k × (WuS[t] × XA)) ℂ)
    (Rp : ∀ t : RNatSort, Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × WuS[t]) × XA)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (XA × WuS[t])) ℂ)
    (hBr : HBR) (hMR : HMR) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (XA × WuS[t]) (XA × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          strandCodeRelCoords Y (NYD) (fun t => (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) A (QSDA)
            t).submatrix
          (fun r : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (XA × WuS[t]) =>
            (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      strandSortsHostAt Y (Lt t) d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ ONEA)).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × XA) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) := by
  have h := strandSortsD_mergedRel_at Y hper sc kc Dd L Lt Rp hBr hMR t d
  have hE : (EmD[t] ⊗ₖ ONEA).submatrix (Prod.map (eD[t]).symm id) id = (ofEquiv (eD[t]) * EmD[t]) ⊗ₖ ONEA := by
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul]
    ext ⟨i, b⟩ ⟨h', b'⟩
    rfl
  have hJ : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (EmD[t] ⊗ₖ ONEA).submatrix
        (Prod.map (eD[t]).symm id) id).submatrix frameColsEquiv id =
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ ONEA)).submatrix
        (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × XA) =>
          (c.1.1, ((c.1.2, c.2.1), c.2.2))) id :=
    (congrArg (fun M => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ M).submatrix frameColsEquiv id) hE).trans rfl
  exact h.trans ((Matrix.mul_assoc _ _ _).trans (congrArg (fun M => strandSortsHostAt Y (Lt t) d *
    (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × XA) (WuS[t] × XA) ℂ)) * M)) hJ))

/-- **`sortsD_mergedRel_at` on the coordinates of the inclusion of the code.** -/
theorem sortsD_mergedRel_at_E0 (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (BXY × WuS[t]) (BXY × WuS[t]) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          codeRelCoords Y (NYD) (fun t => (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t]) x (QSD)
            t).submatrix
          (fun r : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (BXY × WuS[t]) =>
            (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      sortsHostAt Y sc x t d * (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) := by
  kernel_exact strandSortsD_mergedRel_at_E0 Y hper sc kc Dd L (A := cellLiftLetter Y x) (fun t => LtS[t])
    (fun t => Y.sortPinG (sc t) x) (fun t => sortsD_bridgeG Y hper sc kc Dd L x t)
    (fun t => Y.sort_mergeReadG (sc t) x) t d

/-- **The merged code of a code with the comparison codes on their sub-codes at every position pair**
(Lemma 15.17): the transported projection of the code fixes the merged inclusion of the code, and at a comparison
sort it fixes the merged inclusion of the sub-code, which is the merged inclusion of the code after `v`. -/
theorem sortsD_mergedCode_at (x : Bool) (t : RNatSort) (d : PositionPair S.outer Y.O) :
    sortsCodeAt Y sc x t d *
      (((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O d)ᴴ ⊗ₖ (1 : Matrix (WuS[t] × BXY) (WuS[t] × BXY) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((ofEquiv (eD[t]) * EmD[t]) ⊗ₖ
          (1 : Matrix (BXY) (BXY) ℂ))).submatrix
          (fun c : (Fin Y.O.k × (S.outer.X false × S.outer.X true)) × (WuS[t] × BXY) =>
            (c.1.1, ((c.1.2, c.2.1), c.2.2))) id := by
  cases t with
  | grade => exact sorts_mergedCode_at Y hper sc x .grade d
  | centre => exact sorts_mergedCode_at Y hper sc x .centre d
  | comp j =>
    exact mergedFix_mul_right (stepOne S.outer Y.O d) (sortsCodeAt Y sc x (.comp j) d)
      (Y.sortsCoords hper sc (.comp j)) (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb (Dd j).v
      (sorts_mergedCode_at Y hper sc x (.comp j) d)

/-- **The inputs of the naturality of the code part at the codes with the comparison codes on their sub-codes**
(Lemma 15.17): the passage of each code through the record word of a vacuum lift is carried by its opened passage,
is half-braided with the old codes, and the opened coordinates of each code are natural. -/
theorem sortsLeftD_codePart_inputs {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (x : Bool) (t : RNatSort) :
    MatrixPassNatural ((cellLiftRecordCar Y (NYD) R' X E x).pass (Sum.inr t))
      (Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) t) (EmD[t]) ∧
    (∀ s, ProbeHalfBraid (((NYD).newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s)
      ((cellLiftRecordCar Y (NYD) R' X E x).pass (Sum.inr t))) ∧
    CodeFamily.Carrier.Hom ((NYD).newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (sc t).U)))
      (ofEquiv (eD[t]) * EmD[t]) := by
  refine ⟨Y.sortsLeftD_codes_natural hper sc kc Dd L R' X E x t, fun s => ?_,
    relMixOpened_hom (Y.sortsLeftD_relMixOpened hper sc kc Dd L) t ((NYD).newCodeCarrier t) (fun _ => rfl)⟩
  have b := (cellLiftRecordCar Y (NYD) R' X E x).braid (Sum.inl s) (Sum.inr t)
  have hp := relPassYOld_cell Y (NYD) R' X E ((AlphY).rword (cellLiftLetter Y x)) s
  exact (congrArg (fun P => ProbeHalfBraid ((NYD).mixed.mix s t) P
    ((cellLiftRecordCar Y (NYD) R' X E x).pass (Sum.inr t))) hp).mp b

open scoped Notation.ONEX_3

set_option hygiene false in
local notation "SwS" => fun t : (NYD).τ => (sc t).U

set_option hygiene false in
local notation "eIS" => Y.sortsCoordsD hper sc kc Dd

set_option hygiene false in
local notation "embS" => fun t => EmD[t]

section Record

variable {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

include R' X E in
set_option maxHeartbeats 1600000 in
/-- **The cell-level cut at every list of codes and every list of pairs at the codes of the cell with the comparison
codes on their sub-codes, from the comparison inputs** (Section 15). -/
theorem cutCell_sortsD_of_cross (x : Bool)
    (hX : CrossInputs Y (NYD) (SwS) x (QSD)
      (fun t d => sortsHostAt Y sc x t d) (fun t d => sortsCodeAt Y sc x t d))
    (ts : List (NYD).τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts))
      (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts)) ℂ))ᴴ) *
      listPresentedPass Y (NYD) (SwS) (eIS) x (QSD) ts *
      (listPresentProj Y (NYD) (SwS) x ts * (listCodesIncl Y (NYD) (SwS) (eIS) (embS) ts ⊗ₖ ONEX)) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) (regroupWord (fun t : (NYD).τ => (CBaseY) ((sc t).U)) ts)) *
      (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y (SwS) (codesAtPairs Y (NYD) ts cs)))).submatrix
      (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y (SwS) (codesAtPairs Y (NYD) ts cs)) (liftBaseEquiv Y x)
      (pairsEquiv Y (NYD) (SwS) ts cs))
      (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y (SwS) (codesAtPairs Y (NYD) ts cs)) (liftBaseEquiv Y x)
      (pairsEquiv Y (NYD) (SwS) ts cs)) *
      (listOldConj Y (NYD) (SwS) x ts * (listCopyJ Y (NYD) (SwS) (eIS) (embS) ts cs ⊗ₖ ONEX)) :=
  cutCell_all_of_cross Y (NYD) (SwS) (eIS) (embS)
    (fun t => sortsD_emb_iso Y hper sc kc Dd t)
    (fun t => (sortsLeftD_codePart_inputs Y hper sc kc Dd L R' X E x t).2.2) x (QSD)
    (fun t => (cellLiftRecordCar Y (NYD) R' X E x).pass (Sum.inr t))
    (fun t => (sortsLeftD_codePart_inputs Y hper sc kc Dd L R' X E x t).1)
    (fun t => (sortsLeftD_codePart_inputs Y hper sc kc Dd L R' X E x t).2.1)
    (fun t d => sortsHostAt Y sc x t d) (fun t d => sortsCodeAt Y sc x t d)
    (fun t d => sortsD_mergedRel_at_E0 Y hper sc kc Dd L x t d)
    (fun t d => sortsD_mergedCode_at Y hper sc kc Dd x t d) hX ts cs

end Record

end RNatCell

end SymPlGH.Evaluation.Odd.Record
