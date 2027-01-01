module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNorm
public import SymPlGH.Evaluation.Odd.Record.R.RNatChainUnit
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeftBent
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of the centre is left linear, and its support is central when it is a bimodule map (Lemma 15.17)

Lemma 15.17 (the block fact `η Q η^* = d_B s_i`, `s_i` a central support), Lemma 13.25.

* `leftLinear_add`, `leftComm_ocomp`, …: the left-linear maps and the maps commuting with the left multiplications
  are closed under sums, scalars and composition;
* `isCentral_of_olin_rmulO`: a right multiplication of the empty word passing the right multiplications is by a
  central element;
* `leftLinear_centreCopy`, `leftComm_centreCopy`: the copy of the centre is left linear and commutes with the left
  multiplications, so it is a bimodule map as soon as it passes the right multiplications (`obimod_centreCopy`);
* `centreSuppRaw_central`, `centreSupp_central`: for a bimodule copy and a bimodule unit the support is central.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Left linear maps are closed under addition. -/
theorem leftLinear_add {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.LeftLinear f) (hg : R.LeftLinear g) :
    R.LeftLinear (f + g) := fun x => by rw [Matrix.add_mul, Matrix.mul_add, hf x, hg x]

/-- Left linear maps are closed under scalar multiplication. -/
theorem leftLinear_smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : R.LeftLinear f) :
    R.LeftLinear (c • f) := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, hf x]

/-- Left linear maps are closed under finite sums. -/
theorem leftLinear_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} {f : ι → R.OMap u v}
    (hf : ∀ i ∈ s, R.LeftLinear (f i)) : R.LeftLinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun x => by rw [Finset.sum_empty, Matrix.zero_mul, Matrix.mul_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact leftLinear_add (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Maps commuting with left multiplications are closed under addition. -/
theorem leftComm_add {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.LeftComm laws f)
    (hg : R.LeftComm laws g) : R.LeftComm laws (f + g) := fun x => by
  rw [atUnit_add, Matrix.add_mul, Matrix.mul_add, hf x, hg x]

/-- Maps commuting with left multiplications are closed under scalar multiplication. -/
theorem leftComm_smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : R.LeftComm laws f) :
    R.LeftComm laws (c • f) := fun x => by rw [atUnit_smul, Matrix.smul_mul, Matrix.mul_smul, hf x]

/-- Maps commuting with left multiplications are closed under finite sums. -/
theorem leftComm_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} {f : ι → R.OMap u v}
    (hf : ∀ i ∈ s, R.LeftComm laws (f i)) : R.LeftComm laws (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x
    have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
      ext p q; simp [atUnit]
    rw [Finset.sum_empty, h0, Matrix.zero_mul, Matrix.mul_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact leftComm_add (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Maps commuting with left multiplications are closed under composition. -/
theorem leftComm_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v} (hg : R.LeftComm laws g)
    (hf : R.LeftComm laws f) : R.LeftComm laws (ocomp laws g f) := fun x => by
  rw [atUnit_ocomp, ← Matrix.mul_assoc, hg x, Matrix.mul_assoc, hf x, Matrix.mul_assoc]

/-- A left linear map composed after any map is left linear. -/
theorem leftLinear_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} (hg : R.LeftLinear g) (f : R.OMap u v) :
    R.LeftLinear (ocomp laws g f) := by
  rw [R.eq_leftExtend_atUnit laws hg, ocomp, compNode_leftExtend]
  exact R.leftLinear_leftExtend laws _

/-- **A right multiplication of the empty word passing the right multiplications is by a central element.** -/
theorem isCentral_of_olin_rmulO {k : R.Reg → L.K} (h : R.OLin laws (rmulO laws k)) : R.IsCentral k := by
  rw [PhaseMember.isCentral_iff_prod']
  intro z
  have e := h z
  rw [atUnit_rmulO] at e
  have e2 : R.rightMul k * R.rightMul z = R.rightMul z * R.rightMul k := by
    ext a b
    have e' := congrFun (congrFun e (a, ())) (b, ())
    change (R.rightMul k ⊗ₖ (1 : Matrix Unit Unit L.K) *
        passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) (a, ()) (b, ()) =
      (passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *
        R.rightMul k ⊗ₖ (1 : Matrix Unit Unit L.K)) (a, ()) (b, ()) at e'
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one, RightLinVec.passRightAct_trivial laws] using e'
  rw [R.rightMul_mul_rightMul laws, R.rightMul_mul_rightMul laws] at e2
  have e3 := congrArg (· *ᵥ R.unit) e2
  simp only [SymPlGH.Evaluation.Odd.Record.RightLinVec.rightMul_mulVec_eq_prod, R.prod_unit_left' laws] at e3
  exact e3.symm

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

/-- The realization over the whole old reference commutes with the left multiplications of the record. -/
theorem leftComm_realMat {l l' : List Bool}
    {f : Matrix (Fin Y.O.k × Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      (wireBase Y l)) ℂ} (hf : MatOverL X.L f) :
    (Rn).LeftComm (RLaws) (realMat Y N R' X E hK hO f hf) :=
  RecordDatum.leftComm_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) _ _ hK
    (oldUnitCol_overL Y N R' X hO) hf

/-- The realized map of a matrix with entries in the field of the record is left linear. -/
theorem leftLinear_realMat {l l' : List Bool}
    {f : Matrix (Fin Y.O.k × Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      (wireBase Y l)) ℂ} (hf : MatOverL X.L f) :
    (Rn).LeftLinear (realMat Y N R' X E hK hO f hf) :=
  (Rn).leftLinear_leftExtend (RLaws) _

/-- **The copy of the centre commutes with the left multiplications** (it reads `y ↦ y c_i(1)`). -/
theorem leftComm_centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : (Rn).LeftComm (RLaws) (centreCopy E hK hO hF root i) := by
  unfold centreCopy
  exact RecordDatum.leftComm_smul _ (RecordDatum.leftComm_sum _ fun h _ => RecordDatum.leftComm_sum _
    fun h' _ => RecordDatum.leftComm_smul _ (RecordDatum.leftComm_ocomp (leftComm_realMat Y N R' X E hK hO _)
      (RecordDatum.leftComm_rmulO _)))

/-- **The support of a bimodule copy against a bimodule unit is central** (before the normalization). -/
theorem centreSuppRaw_central (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hc : (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i))
    (hU : (Rn).OBimod (RLaws) (X.ι K.b_field.choose • realNat Y N R' X E hK hO u K.hu)) :
    (Rn).IsCentral (centreSuppRaw E hK hO hF root i (centreNormCol_overL Y N R' K zs hZ X hO hF)) := by
  have h := RecordDatum.obimod_ocomp (RecordDatum.obimod_oadj (RLaws) hU) hc
  rw [centreCopy_norm] at h
  exact RecordDatum.isCentral_of_olin_rmulO h.2.2

/-- **The support of a bimodule copy against a bimodule unit is central.** -/
theorem centreSupp_central (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (b : ℕ)
    (hc : (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i))
    (hU : (Rn).OBimod (RLaws) (X.ι K.b_field.choose • realNat Y N R' X E hK hO u K.hu)) :
    (Rn).IsCentral (centreSupp E hK hO hF root i b) :=
  (Rn).isCentral_smul _ (centreSuppRaw_central Y N R' K zs hZ X E hK hO hF root i hc hU)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
