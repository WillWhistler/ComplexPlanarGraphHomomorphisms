module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePhys
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.FrobFrameCups
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdent
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copies of the centre of the cell realized at the member frame of the bend datum

Lemma 15.17 (the lifted block unit `p̂_i = √d_B (γ_i ⊗ 1)(m^* η)`), Lemma 13.19 (the slotwise
product, the merges `m(γ_x ⊗ I)`, the cup of a code; work on the full frame, restricting to the regular
part only at the end).

The value at the unit of the copy of the centre at a slot (`RNatCell.centreCopy`) is `√d_B Σ_{h,h'} (m^* η)(h,h')` times
the realization along the chain of the old reference of the bundle column of `h'` on the image `γ_i(e_h)`
(`RNatCell.unitRead_centreCopy`). The image is the compression of the slot embedding in the full frame, the chain column
is the unit head diagram after the range vector up to the regular projection (`RNatCell.ι_mul_chainK_compress`), and the
regular projections are central for the full product (`compress_fullMul_kron`), so the value is the compression of a
copy in the full frame (`RNatCell.recordWordRealizeMatAt_centreCol`, `RNatCell.centreCopyMat_apply`):

* `RNatCell.centreCopyMat`: the cup of the code of the centre, its second leg carried by its range vectors into the old
  word beside the host word and by the unit head diagram into the frame, its first leg merged into the frame from the
  left at the slot; it is a member (`RNatCell.centreCopyMat_mem`) when the sort of the centre sits at the opened word of
  the code of the centre by the coordinates of its range;
* so the value at the unit of the copy is realized at the member frame placement of the datum with the wire
  (`RNatCell.uRealized_centreCopy`), and with that of its adjoint at that of the bend datum
  (`RNatCell.uRealized_centreCopy_bend`); at the placement of the cell, when the code of the centre is the code of the
  cell given at the left letters (`RNatCell.uRealized_cellCentreCopy`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix PhysicalFrame
  SymPlGH.TwoSorted.MarkedRectangularOperator Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The value at the unit of a product with a compressed chain column -/

section FrameValue

variable {H : Type} [Fintype H] [DecidableEq H] {k : ℕ} (ι : Matrix H (Fin k) ℂ) (hι : ιᴴ * ι = 1)
  (F : Matrix H (H × H) ℂ)
  (hF₁ : F * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) = ι * ιᴴ * F)
  (hF₂ : F * ((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * F)

include hι hF₁ hF₂ in
/-- **A product compressed to the range of an isometry central for it reads its factors through the range**: the
compressed product of the compressions of `g` and of a vector `b` with `ι b = ι ιᴴ y` is the compression of the full
product of `g` and `y`. -/
theorem compress_fullMul_kron (g y : Matrix H Unit ℂ) (b : Matrix (Fin k) Unit ℂ) (hb : ι * b = ι * ιᴴ * y) :
    ιᴴ * F * (ι ⊗ₖ ι) * ((ιᴴ * g) ⊗ₖ b) = ιᴴ * F * (g ⊗ₖ y) := by
  have hP : ιᴴ * (ι * ιᴴ) = ιᴴ := by rw [← Matrix.mul_assoc, hι, Matrix.one_mul]
  have e : (ι ⊗ₖ ι) * ((ιᴴ * g) ⊗ₖ b) =
      ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) * (g ⊗ₖ y)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hb, Matrix.one_mul,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, e]
  calc ιᴴ * F * (((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ)) * (((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) * (g ⊗ₖ y)))
      = ιᴴ * (F * ((ι * ιᴴ) ⊗ₖ (1 : Matrix H H ℂ))) * (((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ)) * (g ⊗ₖ y)) := by
        simp only [Matrix.mul_assoc]
    _ = ιᴴ * (ι * ιᴴ) * (F * ((1 : Matrix H H ℂ) ⊗ₖ (ι * ιᴴ))) * (g ⊗ₖ y) := by
        rw [hF₁]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * F * (g ⊗ₖ y) := by rw [hP, hF₂, ← Matrix.mul_assoc, hP]

/-- **An entry of a copy assembled from a cup**: the merge of the first leg from the left after the second leg beside a
word, on the cup, is the sum over the cup of the product of the column of the first leg and the second leg. -/
theorem merge_leg_cup_apply {Hs W : Type} [Fintype Hs] [DecidableEq Hs] [Fintype W] [DecidableEq W]
    (G : Matrix H Hs ℂ) (Leg : Matrix (H × W) Hs ℂ) (cup : Matrix (Hs × Hs) Unit ℂ) (t : H) (w : W) :
    (((F * (G ⊗ₖ (1 : Matrix H H ℂ))) ⊗ₖ (1 : Matrix W W ℂ)) *
        ((((1 : Matrix Hs Hs ℂ) ⊗ₖ Leg) * cup).submatrix (Equiv.prodAssoc _ _ _) id)) (t, w) () =
      ∑ a, ∑ b, cup (a, b) () * (F * (colAt G a ⊗ₖ Matrix.of fun u (_ : Unit) => Leg (u, w) b)) t ((), ()) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, colAt, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq H] in
/-- An entry of a map on the product of two columns. -/
theorem mul_kron_col_apply {I : Type} (A : Matrix I (H × H) ℂ) (u w : Matrix H Unit ℂ) (r : I) :
    (A * (u ⊗ₖ w)) r ((), ()) = ∑ a, ∑ b, A r (a, b) * u a () * w b () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, mul_assoc]

/-- **The cup of a code read through an identification of the code.** -/
theorem sum_cup_cast {c c' : FrobCode} (e : c' = c) (Φ : c'.H → c'.H → ℂ) :
    ∑ a, ∑ b, (c'.mᴴ * c'.η) (a, b) () * Φ a b =
      ∑ h, ∑ h', (c.mᴴ * c.η) (h, h') () *
        Φ (cast (congrArg FrobCode.H e).symm h) (cast (congrArg FrobCode.H e).symm h') := by
  subst e
  rfl

omit [Fintype H] [DecidableEq H] in
/-- An entry of a map beside the identity after a matrix given by its entries. -/
theorem kron_one_mul_of_apply {A W Hc : Type} [Fintype A] [Fintype W] [DecidableEq W] (M : Matrix H A ℂ)
    (f : A × W → Hc → ℂ) (u : H) (w : W) (b : Hc) :
    ((M ⊗ₖ (1 : Matrix W W ℂ)) * Matrix.of f) (u, w) b = ∑ p, M u p * f (p, w) b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq H] in
/-- **The opening of a multiple of a sum of products**, entry by entry. -/
theorem open_smul_sum_apply {k : ℕ} (ι : Matrix H (Fin k) ℂ) (F : Matrix H (H × H) ℂ) {I J W : Type} [Fintype I]
    [Fintype J] [Fintype W] [DecidableEq W] (c : ℂ) (Mc : Matrix (H × W) Unit ℂ) (cv : I → J → ℂ)
    (Z : I → J → W → Matrix (H × H) (Unit × Unit) ℂ)
    (hM : ∀ t w, Mc (t, w) () = ∑ h, ∑ h', cv h h' * (F * Z h h' w) t ((), ())) (r : Fin k) (w : W) (y : Unit) :
    ((ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (c • Mc)) (r, w) y = ∑ h, ∑ h', (c * cv h h') * (ιᴴ * F * Z h h' w) r ((), ()) := by
  cases y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM, Matrix.mul_assoc]
  simp only [Matrix.mul_apply (M := ιᴴ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun t _ => by ring

end FrameValue

/-! ### The value at the unit of a combination of opened maps -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The value at the unit of a multiple of a double sum of opened maps, read in `ℂ`**, is the combination of their
values at the unit. -/
theorem unitRead_map_smul_sum {v : List (Fin R.letters)} {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : L.K)
    (κ : ι → ι' → L.K) (f : ι → ι' → R.OMap [] v) :
    (R.unitRead (atUnit (R.regAlgebra laws) (c • ∑ h, ∑ h', κ h h' • f h h'))).map L.complexEmbedding =
      ∑ h, ∑ h', (L.complexEmbedding c * L.complexEmbedding (κ h h')) •
        (R.unitRead (atUnit (R.regAlgebra laws) (f h h'))).map L.complexEmbedding := by
  have h1 : atUnit (R.regAlgebra laws) (c • ∑ h, ∑ h', κ h h' • f h h') =
      c • ∑ h, ∑ h', κ h h' • atUnit (R.regAlgebra laws) (f h h') := by
    ext p q
    simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun u _ => by ring
  rw [unitRead_eq_mul, h1]
  ext p y
  simp only [unitRead_eq_mul, Matrix.map_apply, Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (Np : N.Placement)
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2
  Notation.WAY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY
  Notation.Rb_2 Notation.lawsb_2 Notation.WFPB Notation.PFB Notation.WFP Notation.Lpal

set_option hygiene false in
local notation "Cr" => Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep

set_option hygiene false in
local notation "fullC" => Np.familyRanges_full Y.xfer Y.roots C Y.conj Y.keep

set_option hygiene false in
local notation "ewC" => local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep

open scoped Notation.oldW_tupO

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

/-- **The range vectors of the code of the centre on the old word and the record word of the host**: at a point of
the old word and a coordinate of the host word, the range vector of a coordinate of the code at the labels of the
last two slots. -/
def centreRangeMat :
    Matrix (N.family.word (oldW) × WordIdx (Rn).letterDim (cellWord Y N R' X (Eb) U))
      (N.family.code (Sum.inr zs)).H ℂ :=
  Matrix.of fun p a => K.rangeIso (Fine.cellTup S.outer Y.O.sort (tupO p.1), cellWordEquiv Y N R' X (Eb) U p.2)
    (cast (centreH_eq Y N K zs hZ) a)


set_option hygiene false in
local notation "nilW" => ([] : List Bool).map (X.cellWireLetter R' (Eb))

set_option hygiene false in
local notation "UH" => FrameChain.unitHeadMat S.outer N.G N.mixed Cd Y.O (FrameChain.newWord S.outer N.G N.mixed Cd)
  (FrameChain.places S.outer N.G N.mixed Cd Y.O) (FrameChain.places_get S.outer N.G N.mixed Cd Y.O)

/-- **The chain of the old reference on a compressed column reads through the unit head diagram** after the regular
projection of the frame (Lemma 15.17 and Section 13). -/
theorem ι_mul_chainK_compress (x : Matrix (S.outer.Tup Y.O.sort) Unit ℂ) :
    FrameChain.Jw S.outer N.G N.mixed Cd R' * ((Cfc).K * ((Y.O.res.ι)ᴴ * x)) =
      FrameChain.Jw S.outer N.G N.mixed Cd R' * (FrameChain.Jw S.outer N.G N.mixed Cd R')ᴴ * (UH * x) := by
  have hJ := FrameChain.Jw_range S.outer N.G N.mixed Cd R'
  have hJi := FrameChain.Jw_iso S.outer N.G N.mixed Cd R'
  have hd := FrameChain.newWord_disjoint S.outer N.G N.mixed Cd Y.O
  have hreg := FrameChain.headMat_regular S.outer N.G N.mixed Cd Y.O _ (FrameChain.places S.outer N.G N.mixed Cd Y.O)
    (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) hd
  have hU := FrameChain.frameP_unitHeadMat S.outer N.G N.mixed Cd Y.O _ (FrameChain.places S.outer N.G N.mixed Cd Y.O)
    (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) hd
  set J := FrameChain.Jw S.outer N.G N.mixed Cd R' with hJdef
  have hP : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJi, Matrix.one_mul]
  change J * (Jᴴ * FrameChain.headMat S.outer N.G N.mixed Cd Y.O (FrameChain.newWord S.outer N.G N.mixed Cd)
    (FrameChain.places S.outer N.G N.mixed Cd Y.O) (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) * Y.O.res.ι *
      ((Y.O.res.ι)ᴴ * x)) = J * Jᴴ * (UH * x)
  calc _ = J * Jᴴ * (FrameChain.headMat S.outer N.G N.mixed Cd Y.O (FrameChain.newWord S.outer N.G N.mixed Cd)
          (FrameChain.places S.outer N.G N.mixed Cd Y.O) (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) *
          (Y.O.res.ι * (Y.O.res.ι)ᴴ)) * x := by simp only [Matrix.mul_assoc]
    _ = J * Jᴴ * (J * Jᴴ * UH) * x := by rw [Y.O.res.range, ← hreg, hJ, hU]
    _ = J * Jᴴ * (UH * x) := by rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc]

/-- The right multiplication by an element on the unit is the element. -/
theorem rightMul_mulVec_unit_rn (γ : (Rn).Reg → X.L.K) : (Rn).rightMul γ *ᵥ (Rn).unit = γ := by
  funext i
  simp only [RecordDatum.rightMul, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h := (RLaws).unit_mul i
  calc ∑ y, ∑ x, (Rn).mul i (x, y) * γ y * (Rn).unit x = ∑ y, γ y * ∑ x, (Rn).unit x * (Rn).mul i (x, y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = γ i := by simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The value at the unit of a realization after a right multiplication** of the empty word. -/
theorem atUnit_ocomp_realMat_rmulO {l' : List Bool}
    (T : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ)
    (hT : MatOverL X.L T) (γ : (Rn).Reg → X.L.K) :
    atUnit ((Rn).regAlgebra (RLaws)) (RecordDatum.ocomp (RLaws) (realMat Y N R' X (Eb) hK hO T hT)
        (RecordDatum.rmulO (RLaws) γ)) =
      atUnit ((Rn).regAlgebra (RLaws)) (realMat Y N R' X (Eb) hK hO T hT) *
        ((Rn).rightMul γ ⊗ₖ (1 : Matrix (WordIdx (Rn).letterDim (nilW)) (WordIdx (Rn).letterDim (nilW)) X.L.K)) := by
  simp only [realMat, RecordDatum.recordWordRealizeAtL]
  rw [RecordDatum.ocomp_leftExtend_rmulO, atUnit_leftExtend, atUnit_leftExtend]

/-- **The value at the unit of a realization after a right multiplication, read in `ℂ`**: the realization along the
chain on the element beside the identity of the empty word. -/
theorem unitRead_ocomp_realMat_rmulO {l' : List Bool}
    (T : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ)
    (hT : MatOverL X.L T) (γ : (Rn).Reg → X.L.K) :
    ((Rn).unitRead (atUnit ((Rn).regAlgebra (RLaws)) (RecordDatum.ocomp (RLaws)
        (realMat Y N R' X (Eb) hK hO T hT) (RecordDatum.rmulO (RLaws) γ)))).map X.L.complexEmbedding =
      RecordDatum.recordWordRealizeMatAt (Rr := Rn) (Cfc) (wireEquiv Y N R' X (Eb) []) (wireEquiv Y N R' X (Eb) l') T *
        Matrix.of fun (q : (Rn).Reg × WordIdx (Rn).letterDim (nilW)) (y : WordIdx (Rn).letterDim (nilW)) =>
          X.L.complexEmbedding (γ q.1) * (if q.2 = y then 1 else 0) := by
  rw [atUnit_ocomp_realMat_rmulO, RecordDatum.unitRead_eq_mul, Matrix.mul_assoc]
  erw [RecordDatum.kron_mul_unitBeside]
  rw [
    Matrix.map_mul, rightMul_mulVec_unit_rn]
  simp only [realMat]
  erw [RecordDatum.atUnit_recordWordRealizeAtL]
  congr 1
  ext q y
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul]
  split_ifs <;> simp

set_option maxHeartbeats 700000 in
/-- **The value at the unit of a copy of the centre, read in `ℂ`** (Lemma 15.17):
`√d_B Σ_{h,h'} (m^* η)(h,h')` times the
realization along the chain of the bundle column of `h'` on the image of `h` at the slot. -/
theorem unitRead_centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    ((Rn).unitRead (atUnit ((Rn).regAlgebra (RLaws)) (centreCopy (Eb) hK hO hF root i))).map X.L.complexEmbedding =
      ∑ h, ∑ h', (X.L.complexEmbedding root * centreCopyVec Y K (h, h') ()) •
        (RecordDatum.recordWordRealizeMatAt (Rr := Rn) (Cfc) (wireEquiv Y N R' X (Eb) [])
          (wireEquiv Y N R' X (Eb) ((AlphY).rword U)) (centreCol Y K h') *
        Matrix.of fun (q : (Rn).Reg × WordIdx (Rn).letterDim (nilW)) (y : WordIdx (Rn).letterDim (nilW)) =>
          centreImage Y N R' K zs hZ i h q.1 * (if q.2 = y then 1 else 0)) := by
  unfold centreCopy
  rw [RecordDatum.unitRead_map_smul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  have hγ : ∀ t, X.L.complexEmbedding ((hF.image i h t).choose) = centreImage Y N R' K zs hZ i h t :=
    fun t => (hF.image i h t).choose_spec
  rw [unitRead_ocomp_realMat_rmulO, (hF.vec h h').choose_spec]
  congr 2
  ext q y
  simp only [Matrix.of_apply]
  erw [hγ]

/-- **An entry of the realization along the chain on an element beside the identity of the empty word**: the product
of the regular frame of the element and the chain after the column of the map. -/
theorem recordWordRealizeMatAt_mul_col {l' : List Bool}
    (T : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ)
    (g : Fin (Rn).rdim → ℂ) (p : (Rn).Reg × WordIdx (Rn).letterDim (l'.map (X.cellWireLetter R' (Eb))))
    (y : WordIdx (Rn).letterDim (nilW)) :
    (RecordDatum.recordWordRealizeMatAt (Rr := Rn) (Cfc) (wireEquiv Y N R' X (Eb) []) (wireEquiv Y N R' X (Eb) l') T *
        Matrix.of fun (q : (Rn).Reg × WordIdx (Rn).letterDim (nilW)) (y : WordIdx (Rn).letterDim (nilW)) =>
          g q.1 * (if q.2 = y then 1 else 0)) p y =
      ∑ a, ∑ b, Cd.compMul R'.ι p.1 (a, b) * g a *
        ((Cfc).K * fcol Y.O.res.unitCol T (wireEquiv Y N R' X (Eb) l' p.2) (wireEquiv Y N R' X (Eb) [] y)) b () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [RecordDatum.recordWordRealizeMatAt_apply]
  simp only [Fine.RefChain.realizeMat, indMat, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    frobRight, Matrix.of_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

/-- The unit head diagram on the tuples of the opening, at the coordinates of the full frame. -/
abbrev centreHead : Matrix Cd.frameCode.H (S.outer.Tup Y.O.sort) ℂ := UH

/-- The range vector of a coordinate of the code of the centre at a coordinate of the host word, on the tuples of the
opening: the range vector at the labels of the last two slots. -/
def centreXCol (a : K.codeR.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) :
    Matrix (S.outer.Tup Y.O.sort) Unit ℂ :=
  Matrix.of fun τ _ => K.rangeIso (Fine.cellTup S.outer Y.O.sort τ, z) a

/-- The image of a coordinate of the code of the centre at a slot in the full frame, `G e_h`. -/
def centreGCol (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) : Matrix Cd.frameCode.H Unit ℂ :=
  colAt (Cd.gmatFull (Sum.inr zs) ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i))
    (cast (centreH_eq Y N K zs hZ).symm h)

/-- **The image of a coordinate at a slot is the compression of its image in the full frame.** -/
theorem centreImage_eq (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) (t : Fin k') :
    centreImage Y N R' K zs hZ i h t = ((R'.ι)ᴴ * centreGCol Y N K zs hZ i h) t () := by
  unfold centreImage FrobCodeFamily.Coords.FrameResolution.copyImage centreGCol
  rw [R'.image_eq_full, Cd.slotStateFull_mk]

set_option maxHeartbeats 450000 in
/-- **The realization of a bundle column on the image of a coordinate at a slot, in the full frame**
(Lemmas 13.19 and 15.17): the compressed full product of the image in the full frame and the unit
head diagram after the range vector; the
regular projections cancel. -/
theorem recordWordRealizeMatAt_centreCol (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h h' : K.codeR.H)
    (p : (Rn).Reg × WordIdx (Rn).letterDim (cellWord Y N R' X (Eb) U)) (y : WordIdx (Rn).letterDim (nilW)) :
    (RecordDatum.recordWordRealizeMatAt (Rr := Rn) (Cfc) (wireEquiv Y N R' X (Eb) [])
        (wireEquiv Y N R' X (Eb) ((AlphY).rword U)) (centreCol Y K h') *
      Matrix.of fun (q : (Rn).Reg × WordIdx (Rn).letterDim (nilW)) (y : WordIdx (Rn).letterDim (nilW)) =>
        centreImage Y N R' K zs hZ i h q.1 * (if q.2 = y then 1 else 0)) p y =
      ((R'.ι)ᴴ * Cd.fullMul * (centreGCol Y N K zs hZ i h ⊗ₖ
        (centreHead Y N (Cd := Cd) * centreXCol Y K h' (cellWordEquiv Y N R' X (Eb) U p.2)))) p.1 ((), ()) := by
  erw [recordWordRealizeMatAt_mul_col, fcol_centreCol]
  have hb := ι_mul_chainK_compress Y N R' (centreXCol Y K h' (cellWordEquiv Y N R' X (Eb) U p.2))
  have e := compress_fullMul_kron R'.ι R'.iso Cd.fullMul R'.fullMul_mul_range_kronecker_one
    R'.fullMul_mul_one_kronecker_range (centreGCol Y N K zs hZ i h)
    (centreHead Y N (Cd := Cd) * centreXCol Y K h' (cellWordEquiv Y N R' X (Eb) U p.2))
    ((Cfc).K * centreColVec Y K h' (cellWordEquiv Y N R' X (Eb) U p.2)) hb
  refine Eq.trans ?_ (congrFun (congrFun e p.1) ((), ()))
  rw [← R'.compMul_eq_fullMul]
  refine Eq.trans ?_ (mul_kron_col_apply (Cd.compMul R'.ι) ((R'.ι)ᴴ * centreGCol Y N K zs hZ i h)
    ((Cfc).K * centreColVec Y K h' (cellWordEquiv Y N R' X (Eb) U p.2)) p.1).symm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [centreImage_eq]

set_option hygiene false in
local notation "H0" => N.family.unitHeadDiag (oldW) (FrameChain.newWord S.outer N.G N.mixed Cd) Cd.frameWord
  (FrameChain.places S.outer N.G N.mixed Cd Y.O) (FrameChain.places_get S.outer N.G N.mixed Cd Y.O)

set_option hygiene false in
local notation "hostW" => cellWord Y N R' X (Eb) U

set_option hygiene false in
local notation "WIh" => WordIdx (Rn).letterDim (hostW)

/-- The point of the sort of the centre at a slot. -/
abbrev centreSlotPt (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : Cd.X (Sum.inr zs) :=
  (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i

/-- **The second leg of the copy**: the range vectors of the code of the centre on the old word beside the host word,
carried to the full frame by the unit head diagram. -/
def centreLegMat : Matrix (Cd.frameCode.H × WIh) (N.family.code (Sum.inr zs)).H ℂ :=
  (FrobCodeFamily.mat (H0) ⊗ₖ (1 : Matrix WIh WIh ℂ)) * centreRangeMat Y N R' X E K zs hZ

/-- **The copy of the centre at a slot in the full frame** (Lemmas 13.19, 15.17 and 17.24): the cup of the code of the
centre, its second leg carried into the full frame beside the host word, its first leg merged into the frame from the
left at the slot. -/
def centreCopyMat (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : Matrix (Cd.frameCode.H × WIh) Unit ℂ :=
  ((Cd.fullMul * (Cd.gmatFull (Sum.inr zs) (centreSlotPt N (Cd := Cd) zs i) ⊗ₖ
      (1 : Matrix Cd.frameCode.H Cd.frameCode.H ℂ))) ⊗ₖ
      (1 : Matrix WIh WIh ℂ)) *
    ((((1 : Matrix (N.family.code (Sum.inr zs)).H (N.family.code (Sum.inr zs)).H ℂ) ⊗ₖ
        centreLegMat Y N R' X E K zs hZ) *
      ((N.family.code (Sum.inr zs)).mᴴ * (N.family.code (Sum.inr zs)).η)).submatrix (Equiv.prodAssoc _ _ _) id)

set_option maxHeartbeats 300000 in
/-- **The copy of the centre in the full frame is a member** from the empty word to the frame beside the host word, when
the sort of the centre sits at the opened word of the code of the centre by the coordinates of its range. -/
theorem centreCopyMat_mem (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hw : (Cr).amb (Sum.inr zs) = openedKeptWord D period (keptWord Y U))
    (hχ : HEq ((Cr).codeChart (Sum.inr zs)) (openedKeptChart S (keptWord Y U) * K.embR)) :
    centreCopyMat Y N R' X E K zs hZ i ∈ (Lpal).currentCodeMapBank (shores (.empty : Word (Letter (Lpal))))
      (Fin.append (shores ((Cr).wordAmb Cd.frameWord)) (shores ((WFP).wordW (hostW))))
      (currents (.empty : Word (Letter (Lpal))))
      (Fin.append (currents ((Cr).wordAmb Cd.frameWord)) (currents ((WFP).wordW (hostW))))
      (SymPlGH.Record.Direct.emptyChart q)
      (orderedProductChart ((Cr).wordChart Cd.frameWord) ((WFP).wordCh (hostW))) := by
  have adj : (Lpal).AdjointClosed := fun h => local_adjoint C Y.conj Y.keep h
  have hcup := (Cr).cupMat_mem (fullC) adj (Sum.inr zs)
  have hX := centreRange_mem Y N R' X (Eb) Np Y.xfer Y.roots Y.conj Y.keep Y.positive K zs hZ hw hχ
  have hH := bankMem_headBeside Y N R' X (Eb) Np Y.xfer Y.roots Y.conj Y.keep Y.positive ((AlphY).rword U)
  have hleg := (Lpal).currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ ((Cr).wordChart_iso (oldW)) ((WFP).wordCh_iso (hostW))) hX hH
  have hpar := (Lpal).currentCodeMapBank_parallel ((Cr).codeChart_wire (fullC) (Sum.inr zs)) hleg
  have h1 := (Lpal).currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (rangeChart_iso ((Cr).ambIso (Sum.inr zs)) ((Cr).embIso (Sum.inr zs)))
      (rangeChart_iso ((Cr).ambIso (Sum.inr zs)) ((Cr).embIso (Sum.inr zs)))) hcup hpar
  have h2 := (Lpal).currentCodeMapBank_assocOutputLeft h1
  have hLM := (Lpal).currentCodeMapBank_parallel
    ((Cr).leftMerge_mem (fullC) (ewC) Cd (Sum.inr zs) (centreSlotPt N (Cd := Cd) zs i))
    ((WFP).wordCh_wire (hostW))
  exact (Lpal).currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _
      (rangeChart_iso ((Cr).ambIso (Sum.inr zs)) ((Cr).embIso (Sum.inr zs))) ((Cr).wordChart_iso Cd.frameWord))
      ((WFP).wordCh_iso (hostW)) <;> rfl) h2 hLM

/-- **The second leg of the copy on a coordinate of the code** is the unit head diagram after the range vector. -/
theorem centreLegMat_col (h' : K.codeR.H) (w : WIh) :
    (Matrix.of fun u (_ : Unit) => centreLegMat Y N R' X E K zs hZ (u, w) (cast (centreH_eq Y N K zs hZ).symm h'))
      = centreHead Y N (Cd := Cd) * centreXCol Y K h' (cellWordEquiv Y N R' X (Eb) U w) := by
  ext u x
  rw [Matrix.of_apply]
  unfold centreLegMat centreRangeMat
  erw [kron_one_mul_of_apply]
  rw [Matrix.mul_apply, CopyFrame.sum_tup S.outer N.G N.mixed Y.O.sort]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [centreHead, FrameChain.unitHeadMat, centreXCol, Matrix.of_apply, Equiv.apply_symm_apply]
  congr 1
  exact congrArg _ ((cast_cast _ _ _).trans (cast_eq _ _))

/-- **An entry of the copy of the centre in the full frame**: `Σ_{h,h'} (m^* η)(h,h')` times the full product of the
image of `h` at the slot and the unit head diagram after the range vector of `h'`. -/
theorem centreCopyMat_apply (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (t : Cd.frameCode.H) (w : WIh) :
    centreCopyMat Y N R' X E K zs hZ i (t, w) () = ∑ h, ∑ h', centreCopyVec Y K (h, h') () *
      (Cd.fullMul * (centreGCol Y N K zs hZ i h ⊗ₖ
        (centreHead Y N (Cd := Cd) * centreXCol Y K h' (cellWordEquiv Y N R' X (Eb) U w)))) t ((), ()) := by
  unfold centreCopyMat
  rw [merge_leg_cup_apply, sum_cup_cast (c' := N.family.code (Sum.inr zs)) hZ]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [← centreLegMat_col]
  rfl

set_option maxHeartbeats 350000 in
/-- **The value at the unit of a copy of the centre is realized at the member frame placement of the datum with the
wire** (Lemmas 13.19, 15.17 and 17.24): by the copy in the full frame, drawn from the cup of the code of the
centre, its range vectors, the unit head diagram and the merge at the slot, when the sort of the centre sits at the
opened word of the code of the centre by the coordinates of its range. -/
theorem uRealized_centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hw : (Cr).amb (Sum.inr zs) = openedKeptWord D period (keptWord Y U))
    (hχ : HEq ((Cr).codeChart (Sum.inr zs)) (openedKeptChart S (keptWord Y U) * K.embR)) :
    (WFP).URealized R'.ι (RLaws) (centreCopy (Eb) hK hO hF root i) := by
  refine ⟨X.L.complexEmbedding root • centreCopyMat Y N R' X E K zs hZ i,
    (WFP).shapeMem_smul (Or.inr (ResiduePalette.scaledMem_of_mem
      ((Lpal).currentCodeMapBank_recastCuts (centreCopyMat_mem Y N R' X Np E K zs hZ i hw hχ) rfl rfl rfl
        (shores_tensor _ _).symm rfl (currents_tensor _ _).symm (Equiv.refl _) (Equiv.refl _) rfl rfl))) _, ?_⟩
  ext ⟨r, w⟩ y
  rw [unitRead_centreCopy]
  erw [open_smul_sum_apply R'.ι Cd.fullMul _ _ _ _ (centreCopyMat_apply Y N R' X E K zs hZ i)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  erw [recordWordRealizeMatAt_centreCol]

/-- **The values at the unit of a copy of the centre and of its adjoint are realized at the member frame placement of
the bend datum** (Lemmas 13.19, 15.17 and 17.24): the placement has the lines and letters of that of the datum with the
wire, and the copy commutes with the left multiplications. -/
theorem uRealized_centreCopy_bend (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hw : (Cr).amb (Sum.inr zs) = openedKeptWord D period (keptWord Y U))
    (hχ : HEq ((Cr).codeChart (Sum.inr zs)) (openedKeptChart S (keptWord Y U) * K.embR)) :
    (WFPB).URealized R'.ι (lawsb) (centreCopy (Eb) hK hO hF root i) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (centreCopy (Eb) hK hO hF root i)) := by
  have h := uRealized_bend_of Y N R' X Np E (uRealized_centreCopy Y N R' X Np E hK hO K zs hZ hF root i hw hχ)
  exact ⟨h, Np.uRealized_oadj_bendWire R' Y.xfer Y.roots C Y.conj Y.keep X E false
    (leftComm_centreCopy Y N R' K zs hZ X (Eb) hK hO hF root i) h⟩

end RNatCell

/-! ### The copies of the centre at the placement of the cell -/

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))

set_option hygiene false in
local notation "Nc" => openedNewCodes (cellCodes Y Lc) L

set_option hygiene false in
local notation "Npc" => cellPlacement Y (cellCodes Y Lc) L

variable {Cd : (Nc).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (Nc).charged) (Nc).letterSort
    (pointReaders R'.toSlotFrame ((Nc).points R') ((Nc).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (Nc).G (Nc).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {hper : 2 < period} {Hd : CellLetterData Y K Pw}

include K in
/-- **The code of the sort of the centre at the cell is the code of the centre on its range**, when the code of the
centre is the code of the cell given at the left letters. -/
theorem cell_centre_code (hLc : Lc RNatSort.centre = cellLeftOpenedCode Y K Pw hper Hd) :
    (Nc).G.code RNatSort.centre = K.codeR := by
  show (Lc RNatSort.centre).code = K.codeR
  rw [hLc]
  rfl

set_option hygiene false in
local notation "Ebc" => E

set_option hygiene false in
local notation "lawsbc" => X.bendWireDatum_laws (Ebc) false

set_option hygiene false in
local notation "WFPBc" => (Npc).bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

/-- **The values at the unit of the copies of the centre of the cell and of their adjoints are realized at the member
frame placement of the bend datum** (Lemmas 13.19, 15.17 and 17.24), when the code of the centre is the code of
the cell given at the left letters. -/
theorem uRealized_cellCentreCopy (hLc : Lc RNatSort.centre = cellLeftOpenedCode Y K Pw hper Hd)
    (hF : CentreCopyField Y (Nc) R' K RNatSort.centre (cell_centre_code Y Lc L K hLc) X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    (WFPBc).URealized R'.ι (lawsbc) (centreCopy (Ebc) hK hO hF root i) ∧
      (WFPBc).URealized R'.ι (lawsbc) (RecordDatum.oadj (lawsbc) (centreCopy (Ebc) hK hO hF root i)) :=
  uRealized_centreCopy_bend Y (Nc) R' X (Npc) E hK hO K RNatSort.centre (cell_centre_code Y Lc L K hLc) hF root i
    (cell_centre_amb Y Lc L Y.xfer Y.roots Y.conj Y.keep K hLc)
    (cell_centre_codeChart Y Lc L Y.xfer Y.roots Y.conj Y.keep K hLc)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
