module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePairScalars
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDiagSupport
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.BendWirePairCut
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Sums of images through a code map at the copairing of the code: centrality and scalars (Section 15)

Lemma 15.17 (the Z controls of the comparison code, kept by the crossings and the passages),
Lemma 15.17 (the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`), Lemma 15.17.

For any code `J` (not necessarily COPY), a code `Z` and a matrix `M` from the coordinates of `J` to those of `Z`, the
copairing of `J` mapped by `M`, `w = (1 ⊗ M) m^* η`, read as the matrix `copairMap M` (`(copairMap M)(z, x) = w(x, z)`),
gives the selector `g = ∑_x γ_i(e_x) γ_j(∑_z (copairMap M)(z, x) e_z)`, the image of `w` read through the product of the
frame (`positionMapSum_col_cup`). For a COPY code `copairMap M = M` (`copairMap_of_isCopy`), the sum of the COPY case.
The
facts of the COPY case hold for it with the same proofs, since these read `M` only through `w`:

* `carrierPass_positionMapSum_cup`, `carrierPass_leftMulM_positionMapSum_cup`: it passes a carrier as a unit and by
  left multiplication when `M` intertwines the passages of `J` and `Z` through it;
* `lineCompress_mapCopair_cup`, `positionMapSum_central_cup`: for codes on their whole spaces it is central when `M`
  intertwines the crossings of `J` and of `Z` with every code;
* `ResolvedChargedData.pairPass_leftMulM_positionMapSum_cup`, `ResolvedChargedData.bendWire_isCentral_cup`: at the
  charged data and the bend datum;
* `RNatCell.CellBentData.mem_of_positionMapSum_cup`: at the host of the cell it is a scalar of the whole lifts passing
  the embedded letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker Matrix

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The copairing of a code mapped by `M`, as a matrix**: `(copairMap M)(z, x) = ((1 ⊗ M) m^* η)(x, z)`. -/
def copairMap {sJ sZ : σ} (M : Matrix (F.code sZ).H (F.code sJ).H ℂ) : Matrix (F.code sZ).H (F.code sJ).H ℂ :=
  Matrix.of fun z x => (((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η)) (x, z) ()

/-- **The image of the mapped copairing, read through the product of the frame, is the selector.** -/
theorem positionMapSum_col_cup {sJ sZ : σ} (M : Matrix (F.code sZ).H (F.code sJ).H ℂ)
    (i : Fin (Fintype.card (C.X sJ))) (j : Fin (Fintype.card (C.X sZ))) :
    C.compMul R.ι * (((Matrix.of fun t (x : (F.code sJ).H) => R.copyImage sJ i x t) ⊗ₖ
        (Matrix.of fun t (z : (F.code sZ).H) => R.copyImage sZ j z t)) *
      (((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η))) =
      vecCol (∑ x, vecProd (C.compMul R.ι) (R.copyImage sJ i x)
        (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t)) := by
  set w := ((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η) with hw
  have hwv : ∀ a z, w (a, z) () = copairMap M z a := fun _ _ => rfl
  ext t u
  rw [Matrix.mul_apply]
  simp only [vecCol, Matrix.of_apply, Finset.sum_apply, vecProd, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply, hwv,
    Finset.mul_sum]
  calc ∑ p, ∑ q, ∑ x, ∑ z, C.compMul R.ι t (p, q) * (R.copyImage sJ i x p * R.copyImage sZ j z q * copairMap M z x)
      = ∑ x, ∑ p, ∑ q, ∑ z, C.compMul R.ι t (p, q) * (R.copyImage sJ i x p * R.copyImage sZ j z q * copairMap M z x) :=
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun z _ => by ring

/-- **The selector passes the carriers as a unit** (Lemmas 15.17 and 13.19), for any code `J`. -/
theorem carrierPass_positionMapSum_cup (V : F.Carrier Y) {sJ sZ : σ}
    (M : Matrix (F.code sZ).H (F.code sJ).H ℂ) (hE : MatrixPassNatural (V.pass sJ) (V.pass sZ) M)
    (i : Fin (Fintype.card (C.X sJ))) (j : Fin (Fintype.card (C.X sZ))) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (R.carrierPass V)
      (vecCol (∑ x, vecProd (C.compMul R.ι) (R.copyImage sJ i x)
        (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t))) := by
  have n1 : MatrixPassNatural (successiveCablePassage (R.carrierPass V) (R.carrierPass V)) (R.carrierPass V)
      (C.compMul R.ι) := R.carrierPass_natural_mul V
  have n2 := MatrixPassNatural.kronecker (R.carrierPass_copyImage V sJ i) (R.carrierPass_copyImage V sZ j)
  have h := n1.mul (n2.mul (mapCopair_passNatural V M hE))
  rwa [positionMapSum_col_cup R M i j] at h

/-- **The selector passes the carriers by left multiplication**, for any code `J`. -/
theorem carrierPass_leftMulM_positionMapSum_cup (V : F.Carrier Y) {sJ sZ : σ}
    (M : Matrix (F.code sZ).H (F.code sJ).H ℂ) (hE : MatrixPassNatural (V.pass sJ) (V.pass sZ) M)
    (i : Fin (Fintype.card (C.X sJ))) (j : Fin (Fintype.card (C.X sZ))) :
    MatrixPassNatural (R.carrierPass V) (R.carrierPass V)
      (leftMulM (C.compMul R.ι)
        (∑ x, vecProd (C.compMul R.ι) (R.copyImage sJ i x) (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t))) :=
  leftMulM_passNatural_of_unit (R.carrierPass_natural_mul V) (carrierPass_positionMapSum_cup R V M hE i j)

/-- **The successive adjoint passages through the lines carry the mapped copairing**, for codes on their whole spaces
and any code `J`:
`∑_x ∑_z (copairMap M)(z, x) ∑_w ℓ_J^*(u, x'; x, w) ℓ_Z^*(w, z'; z, w') = [u = w'] (copairMap M)(z', x')`. -/
theorem lineCompress_mapCopair_cup (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ}
    (M : Matrix (F.code sZ).H (F.code sJ).H ℂ) (hE : ∀ t, MatrixPassNatural (F.T sJ t) (F.T sZ t) M)
    (u : Fin k) (x' : (F.code sJ).H) (z' : (F.code sZ).H) (w' : Fin k) :
    ∑ x, ∑ z, copairMap M z x * ∑ w, (R.lineCompress sJ)ᴴ (u, x') (x, w) * (R.lineCompress sZ)ᴴ (w, z') (z, w') =
      if u = w' then copairMap M z' x' else 0 := by
  set wv := ((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η) with hwv
  set c := R.carrierPass ((F.lineCarrier sJ).tensor (F.lineCarrier sZ)) with hc
  set D := (unitCarrierPassage (H := Fin k))ᴴ with hD
  have hd : c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) = (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * D := by
    ext ⟨y', r⟩ ⟨r', ⟨⟩⟩
    have e := R.carrierPass_sum_of_hom (mapCopair_hom hP M hE) y' r r' ()
    rw [R.carrierPass_unitC] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single r' (fun r'' _ hr => Finset.sum_eq_zero fun w _ => by
        simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rw [← hwv, ← hc] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hD, unitCarrierPassage, eq_comm]
  have hcu := R.carrierPass_unitary ((F.lineCarrier sJ).tensor (F.lineCarrier sZ))
  have hDu : D * Dᴴ = 1 := by
    rw [hD, Matrix.conjTranspose_conjTranspose]
    exact (unitCarrierPassage_unitary (X := Fin k)).1
  have hadj : cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) * Dᴴ := by
    calc cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        = cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (D * Dᴴ) := by rw [hDu, Matrix.mul_one]
      _ = cᴴ * (c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv)) * Dᴴ := by
          rw [hd]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hcu.1, Matrix.one_mul]
  have hcs : cᴴ = successiveCablePassage (R.lineCompress sJ)ᴴ (R.lineCompress sZ)ᴴ := by
    rw [hc, FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor, successiveCarrierPassage_adjoint,
      lineCompress_eq_carrierPass_of_full R hP sJ, lineCompress_eq_carrierPass_of_full R hP sZ]
  have eL : (cᴴ * (wv ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) (u, (x', z')) ((), w') =
      ∑ y : (F.code sJ).H × (F.code sZ).H, cᴴ (u, (x', z')) (y, w') * wv y () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single w' (fun r _ hr => by simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have eR : (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wv) * Dᴴ) (u, (x', z')) ((), w') =
      wv (x', z') () * if u = w' then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun r _ hr => by simp [Matrix.kroneckerMap_apply, Ne.symm hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply, hD, unitCarrierPassage, Matrix.one_apply, eq_comm]
  have lhs : ∑ x, ∑ z, copairMap M z x *
      ∑ w, (R.lineCompress sJ)ᴴ (u, x') (x, w) * (R.lineCompress sZ)ᴴ (w, z') (z, w') =
      ∑ y : (F.code sJ).H × (F.code sZ).H, successiveCablePassage (R.lineCompress sJ)ᴴ (R.lineCompress sZ)ᴴ
        (u, (x', z')) (y, w') * wv y () := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm]
    rfl
  rw [lhs, ← hcs, ← eL, hadj, eR, hwv]
  by_cases h : u = w' <;> simp [h, copairMap]

end Frame

section Central

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The selectors are central in the regular frame** (Lemmas 15.17 and 13.19): for codes on their whole spaces, any
code `J` and a matrix `M` intertwining the crossings of `J` and of `Z` with every code. -/
theorem positionMapSum_central_cup (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ}
    (M : Matrix (F.code sZ).H (F.code sJ).H ℂ) (hE : ∀ t, MatrixPassNatural (F.T sJ t) (F.T sZ t) M)
    (i : Fin (Fintype.card (C.X sJ))) (j : Fin (Fintype.card (C.X sZ))) :
    leftMulM R.toSlotFrame.mul
        (∑ x, vecProd (C.compMul R.ι) (R.copyImage sJ i x) (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t)) =
      rightMulM R.toSlotFrame.mul
        (∑ x, vecProd (C.compMul R.ι) (R.copyImage sJ i x) (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t)) :=
  leftMulM_eq_rightMulM_of_comm _ fun w =>
    positionMapSum_comm_of_lines R.toSlotFrame.mul R.toSlotFrame.mul_assoc (copairMap M) (copyImage_imagesPass R sJ i)
      (copyImage_imagesPass R sZ j) (lineCompress_mapCopair_cup R hP M hE) w

end Central

section Pair

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

/-- **The pair word of the left shore passes the left multiplication by a selector** (Lemmas 15.17 and 13.19), when
the map intertwines the passages of `J` and `Z` through the carrier of the pair, for any code `J`. -/
theorem ResolvedChargedData.pairPass_leftMulM_positionMapSum_cup
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
    {sJ sZ : σ} (M : Matrix (F.code sZ).H (F.code sJ).H ℂ)
    (hE : MatrixPassNatural ((frobPairCarrier period V W 0).pass sJ) ((frobPairCarrier period V W 0).pass sZ) M)
    (i : Fin (Fintype.card (Cd.X sJ))) (j : Fin (Fintype.card (Cd.X sZ))) :
    MatrixPassNatural (X.pairPass 0) (X.pairPass 0)
      (leftMulM R.toSlotFrame.mul
        (∑ x, vecProd (Cd.compMul R.ι) (R.copyImage sJ i x)
          (fun t => ∑ z, copairMap M z x * R.copyImage sZ j z t))) := by
  rw [ResolvedChargedData.pairPass_carrier X 0]
  exact carrierPass_leftMulM_positionMapSum_cup R (frobPairCarrier period V W 0) M hE i j

end Pair

section Bend

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

end Bend

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3 Notation.AtI_2

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
