module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopySum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bundle columns of a code resolve its projection (Lemma 15.17)

Lemma 15.17 (the bundle columns over the whole old reference), Lemma 15.17
(the centre of the vacuum on its range).

* `RNatCell.sum_centreCol_mul_conjTranspose`: `Σ_a col_a col_a^* = F(e)`: the placed columns are opened by the slots
  before the last two with the diagonal columns of the range vectors, whose products sum to the range projection
  `ι ι^* = P` of the code, diagonal in the points of the last two slots; the compression is that of the transport of
  `e`.
-/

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

open scoped Notation.LObjY Notation.CTY Notation.CRY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- The compression of a product with an adjoint of regular frame matrices is the product of the compressions. -/
theorem cmp_mul_conjTranspose_cell {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    {A B : Matrix (S.outer.Tup Y.O.sort × Yb) (S.outer.Tup Y.O.sort × Ya) ℂ}
    (rA : FrameBank.Regular (R := Y.O.res) A) :
    FrameBank.cmp (R := Y.O.res) A * (FrameBank.cmp (R := Y.O.res) B)ᴴ = FrameBank.cmp (R := Y.O.res) (A * Bᴴ) := by
  unfold FrameBank.cmp
  have hι : Y.O.res.ιᴴ * Y.O.res.ι = 1 := Y.O.res.iso
  have e1 : (Y.O.res.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (Y.O.res.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (Y.O.res.ι * Y.O.res.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (Y.O.res.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((Y.O.res.ι * Y.O.res.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      Y.O.res.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hι, Matrix.one_mul, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]
  calc _ = Y.O.res.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (A * ((Y.O.res.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) *
          (Y.O.res.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))) * Bᴴ * (Y.O.res.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e1, rA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]

set_option maxHeartbeats 510000 in
/-- **The bundle columns of a code resolve the transport of its projection**: `Σ_a col_a col_a^* = F(e)`. -/
theorem sum_centreCol_mul_conjTranspose : ∑ a, centreCol Y K a * (centreCol Y K a)ᴴ = (CTY) e := by
  obtain ⟨Mb, -, -, hpo, -, hCT⟩ := exists_cellTransport_whole Y (CellWordCode.he K)
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have rP : ∀ a, FrameBank.Regular (R := Y.O.res) (Fine.placedColumn Y.O.sort (rangeStates Y K a)) :=
    fun a => Fine.regular_placedColumn Y.O.sort Y.O.res _
  have pP : ∀ a, Fine.PairOpened Y.O.sort (Fine.placedColumn Y.O.sort (rangeStates Y K a))
      (diagCol (fun z t => rangeIsoT Y K (t, z) a)) := fun a =>
    (placedPairColumn_eq_diagCol Y.O.sort hlit (rangeStates Y K a)) ▸ Fine.pairOpened_placedColumn Y.O.sort _
  have hsum := Fine.PairOpened.sum (Finset.univ : Finset K.codeR.H) fun a _ => (pP a).adjoint.mul (pP a)
  have hf : ∑ a, diagCol (fun z t => rangeIsoT Y K (t, z) a) * (diagCol (fun z t => rangeIsoT Y K (t, z) a))ᴴ =
      (CRY) e := by
    ext ⟨t, z⟩ ⟨t', z'⟩
    rw [Matrix.sum_apply]
    have key : ∀ a, (diagCol (fun z t => rangeIsoT Y K (t, z) a) *
        (diagCol (fun z t => rangeIsoT Y K (t, z) a))ᴴ) (t, z) (t', z') =
        if t = t' then K.rangeIso (t, z) a * star (K.rangeIso (t', z') a) else 0 := by
      intro a
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [diagCol, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.univ_unit, Finset.sum_singleton,
        rangeIsoT]
      by_cases h : t = t'
      · subst h
        simp
      · simp only [h, ite_false]
        refine Finset.sum_eq_zero fun t'' _ => ?_
        by_cases h1 : t = t''
        · subst h1
          simp [Ne.symm h]
        · simp [h1]
    simp only [key]
    by_cases htt : t = t'
    · subst htt
      simp only [ite_true]
      have hP := congrFun (congrFun K.rangeIso_range ((t, z) : K.code.H)) ((t, z') : K.code.H)
      exact (show ∑ a, K.rangeIso (t, z) a * star (K.rangeIso (t, z') a) =
        (K.rangeIso * K.rangeIsoᴴ) (t, z) (t, z') from rfl).trans (hP.trans rfl)
    · simp only [htt, ite_false, Finset.sum_const_zero]
      exact (cellLastRead_offDiag Y (CellWordCode.he K) htt z z').symm
  have hPC : ∑ a, Fine.placedColumn Y.O.sort (rangeStates Y K a) *
      (Fine.placedColumn Y.O.sort (rangeStates Y K a))ᴴ = Mb := by
    rw [hsum.eq_lastPairOpen, hpo.eq_lastPairOpen, hf]
  have hterm : ∀ a, centreCol Y K a * (centreCol Y K a)ᴴ = FrameBank.cmp (R := Y.O.res)
      (Fine.placedColumn Y.O.sort (rangeStates Y K a) * (Fine.placedColumn Y.O.sort (rangeStates Y K a))ᴴ) :=
    fun a => by
      rw [centreCol_eq_cmp]
      exact cmp_mul_conjTranspose_cell Y (rP a)
  rw [hCT, ← hPC]
  simp only [hterm, FrameBank.cmp, Matrix.mul_sum, Matrix.sum_mul]

variable (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

variable {Y N R' K zs hZ X}

/-- **The realized bundle columns resolve the realized projection of the code**: `Σ_a F(col_a) F(col_a)^* = F(e)`. -/
theorem sum_realMat_centreCol (hF : CentreCopyField Y N R' K zs hZ X) :
    ∑ a, RecordDatum.ocomp (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a)
        (hF.col a))
      (RecordDatum.oadj (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a)
        (hF.col a))) = cellHostE Y N R' X E hK hO K := by
  have hfa : ∀ a, MatOverL X.L (centreCol Y K a)ᴴ := fun a => (hF.col a).conjTranspose X.conj X.hconj
  have hff : ∀ a, MatOverL X.L (centreCol Y K a * (centreCol Y K a)ᴴ) := fun a => (hF.col a).mul (hfa a)
  have hterm : ∀ a, RecordDatum.ocomp (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U)
        (centreCol Y K a) (hF.col a))
      (RecordDatum.oadj (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a)
        (hF.col a))) = realMat Y N R' X E hK hO (centreCol Y K a * (centreCol Y K a)ᴴ) (hff a) := fun a => by
    rw [oadj_realMat Y N R' X E hK hO (centreCol_leftLin Y K a) (hF.col a) (hfa a)]
    exact ocomp_realMat Y N R' X E hK hO
      (leftLin_conjTranspose_of Y.O.res.specialDaggerFrobenius (centreCol_leftLin Y K a)) (centreCol_leftLin Y K a)
      (hfa a) (hF.col a) (hff a)
  have hs : MatOverL X.L (∑ a, X.L.complexEmbedding (1 : X.L.K) • (centreCol Y K a * (centreCol Y K a)ᴴ)) := by
    simp only [map_one, one_smul]
    exact MatOverL.sum _ fun a _ => hff a
  have e5 := RecordDatum.recordWordRealizeAtL_sum_smul (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wireEquiv Y N R' X E ((AlphY).rword U))
    (wireEquiv Y N R' X E ((AlphY).rword U)) (fun _ => (1 : X.L.K)) hff hs
  simp only [one_smul] at e5
  simp only [hterm]
  refine (e5.symm.trans ?_)
  refine realMat_congr Y N R' X E hK hO ?_ hs (realNat_overL Y N R' X hO (CellWordCode.he K))
  simp only [map_one, one_smul]
  exact sum_centreCol_mul_conjTranspose Y K

end SymPlGH.Evaluation.Odd.Record.RNatCell
