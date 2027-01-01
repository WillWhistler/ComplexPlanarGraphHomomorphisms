module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized bundle column of the centre is pinned (Lemma 15.17)

Lemma 15.17 (the realization along the frame chain of the old reference), Lemma 15.17 (the copy of
the centre is read through the bundle columns of its range).

The value at the unit of the realized bundle column of a coordinate `a` of the range of the centre is pinned at the
images of the old pins: `Σ_t R(K p_t) ⊗ ζ_(t, a)`, with `ζ_(t, a)` the range vector of `a` at the point pair `t` of
the last two slots, read in the coordinates of the record word (`RNatCell.unitValC_realMat_centreCol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped Notation.LObjY Notation.AlphY Notation.YB

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

set_option maxHeartbeats 800000 in
/-- The value of the bundle column at the unit is the combination of the pins with the range vectors at the point
pairs as coefficients. -/
theorem fcol_centreCol_pins (a : K.codeR.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (y : Fine.wordTy (YB) (wireBase Y [])) :
    fcol Y.O.res.unitCol (centreCol Y K a) z y = ∑ t, K.rangeIso (t, z) a • pairPinCol Y.O.res t := by
  rw [fcol_centreCol]
  ext x w
  simp only [centreColVec, pairPinCol, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, frameUnit, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (Fine.cellTup S.outer Y.O.sort τ) (fun t _ ht => by simp [Ne.symm ht])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- **The realized bundle column is pinned** (Lemma 15.17): its value at the unit is
`Σ_t R(K p_t) ⊗ ζ_(t, a)`, `ζ_(t, a)(z) = rangeIso((t, z), a)` in the coordinates of the record word. -/
theorem unitValC_realMat_centreCol (a : K.codeR.H) (hcol : MatOverL X.L (centreCol Y K a)) :
    (Rn).unitValC (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) hcol) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        Matrix.of fun z _ => K.rangeIso (t, wireEquiv Y N R' X E ((AlphY).rword U) z) a := by
  have hpin : (Cfc).realizeMat (centreCol Y K a) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        (Matrix.of fun z (_ : Fine.wordTy (YB) (wireBase Y [])) => K.rangeIso (t, z) a) :=
    indMat_eq_sum_pins (Cd.compMul R'.ι) Y.O.res.unitCol (Cfc).K (centreCol Y K a) (pairPinCol Y.O.res)
      (fun t => Matrix.of fun z _ => K.rangeIso (t, z) a) (fun z y => fcol_centreCol_pins Y K a z y)
  have h0 := RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (wireEquiv Y N R' X E []) (wireEquiv Y N R' X E ((AlphY).rword U)) hK (oldUnitCol_overL Y N R' X hO) hcol
  refine h0.trans ?_
  refine Matrix.ext fun p r => ?_
  have h1 := RecordDatum.recordWordRealizeMatAt_apply (Cfc) (wireEquiv Y N R' X E [])
    (wireEquiv Y N R' X E ((AlphY).rword U)) (centreCol Y K a) p r
  refine h1.trans ((congrFun (congrFun hpin (p.1, wireEquiv Y N R' X E ((AlphY).rword U) p.2))
    (r.1, wireEquiv Y N R' X E [] r.2)).trans ?_)
  exact sum_kron_submatrix_entry _ _ (wireEquiv Y N R' X E ((AlphY).rword U)) (wireEquiv Y N R' X E []) p r

end SymPlGH.Evaluation.Odd.Record.RNatCell
