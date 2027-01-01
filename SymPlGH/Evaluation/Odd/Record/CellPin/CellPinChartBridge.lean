module

public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedPins
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned readings of a map of the cell and the chart of its realization (Lemma 15.17)

Lemma 15.17 (in its proof, the base change: the realisation of a lift X at the first pair of slots of K
is X^1 := F_B(U X), and the induced map along the frame chain).

The realization at the record of an actual map `g` over the alphabet of the cell (`realNat`) is the induced map
along the chain of the old reference of the compression of a member `F_B(f)` opened by the slots before the last two,
`f` the reading of `g` at the last two slots, which is the reading `pairReadAll g` at every point pair. A matrix
`1 ⊗ σ` of the word coordinates passes every one of these steps (`PinChartBridge`), so:

* `cellTransport_intertwine`: an intertwining law `(1 ⊗ σ) ρ_g = ρ_g' (1 ⊗ τ)` of the readings at the last two
  slots holds for the transports to the whole old reference;
* `unitValC_realNat_intertwine_of_read`, `unitValC_realNat_intertwine`: and for the values at the unit of the
  realizations, `σ` and `τ` read in the coordinates of the record words, from the readings at the last two slots or
  from the pinned readings `pairReadAll`;
* `wordMatChart_realNat_intertwine`: and for the matrix charts of the realizations, when they are opened bimodule
  maps (`CellNatural`);
* `unitValC_realNat_eq_sum_pins`, `unitValC_realNat_eq_sum_pairReadAll`, `wordMatChart_realNat_eq_sum_pairReadAll`:
  **the realization is pinned**: `∑_s R'_(K p_s) ⊗ P_s(g)`, the sum over the pairs of outer points `s` of the right
  multiplication by the image `K p_s` of the old pin of `s` (`Fine.pairPinCol`) beside the pinned reading
  `P_s(g)` of `g` at `s` (`pairReadAll`), read in the coordinates of the record words (`Fine.fcol_cmp_pairOpened`,
  `Fine.indMat_eq_sum_pins`); `pinBlockAt_cellLastRead`: the block of the reading at a pair is the pinned reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- An entry of a sum of Kronecker products with reindexed second factors. -/
theorem sum_kron_submatrix_entry {A Z Y Z' Y' T : Type} [Fintype T] (ρ : T → Matrix A A ℂ) (C : T → Matrix Z Y ℂ)
    (ey : Z' ≃ Z) (ex : Y' ≃ Y) (p : A × Z') (q : A × Y') :
    (∑ t, ρ t ⊗ₖ C t) (p.1, ey p.2) (q.1, ex q.2) = (∑ t, ρ t ⊗ₖ (C t).submatrix ey ex) p q := by
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.LObjY Notation.EActY Notation.CTY
  Notation.CBaseY Notation.CRY

/-- The value at the unit of a realization is the realization of the transport on the opened words. -/
theorem unitValC_realNat {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    (Rn).unitValC (RLaws) (realNat Y N R' X E hK hO g hg) =
      RecordDatum.recordWordRealizeMatAt (Cfc) (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E W) ((CTY) g) :=
  RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (cellWordEquiv Y N R' X E U)
    (cellWordEquiv Y N R' X E W) hK (oldUnitCol_overL Y N R' X hO) (realNat_overL Y N R' X hO hg)

/-- **The realization of an actual map is pinned at the images of the old pins** (Lemma 15.17): its value
at the unit is the sum over the point pairs `t` of the last two slots of the right multiplication by the image under
the chain of the pin of `t`, beside the block at `t` of the reading at the last two slots, in the coordinates of the
record words. -/
theorem unitValC_realNat_eq_sum_pins {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    (Rn).unitValC (RLaws) (realNat Y N R' X E hK hO g hg) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        (pinBlockAt ((CRY) g) t).submatrix (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E U) := by
  obtain ⟨Mb, -, rMb, hpo, -, hCT⟩ := exists_cellTransport_whole Y hg
  have hdiag : ∀ t t' z y, t ≠ t' → (CRY) g (t, z) (t', y) = 0 := fun t t' z y h => cellLastRead_offDiag Y hg h z y
  have hfc : ∀ z y, fcol Y.O.res.unitCol ((CTY) g) z y = ∑ t, pinBlockAt ((CRY) g) t z y • pairPinCol Y.O.res t := by
    intro z y
    rw [hCT]
    exact fcol_cmp_pairOpened Y.O.res hpo hdiag rMb z y
  have hpin : (Cfc).realizeMat ((CTY) g) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ pinBlockAt ((CRY) g) t :=
    indMat_eq_sum_pins (Cd.compMul R'.ι) Y.O.res.unitCol (Cfc).K ((CTY) g) (pairPinCol Y.O.res)
      (pinBlockAt ((CRY) g)) hfc
  have h0 := unitValC_realNat Y N R' X E hK hO hg
  refine h0.trans ?_
  refine Matrix.ext fun p q => ?_
  have h1 := RecordDatum.recordWordRealizeMatAt_apply (Cfc) (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E W)
    ((CTY) g) p q
  refine h1.trans ((congrFun (congrFun hpin (p.1, cellWordEquiv Y N R' X E W p.2))
    (q.1, cellWordEquiv Y N R' X E U q.2)).trans ?_)
  exact sum_kron_submatrix_entry (fun t => frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t))
    (pinBlockAt ((CRY) g)) (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E U) p q

/-- **The realization of an actual map is pinned with the pinned readings as blocks** (Lemma 15.17): the
sum over the pairs of outer points `s` of the right multiplication by the image of the pin of `s` beside the pinned
reading `pairReadAll g` at `s`. -/
theorem unitValC_realNat_eq_sum_pairReadAll {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    (Rn).unitValC (RLaws) (realNat Y N R' X E hK hO g hg) =
      ∑ s : oneSlotPt S, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y g (s, z) (s, y)).submatrix (cellWordEquiv Y N R' X E W)
          (cellWordEquiv Y N R' X E U) := by
  rw [unitValC_realNat_eq_sum_pins Y N R' X E hK hO hg, ← (cellPairEquiv Y).sum_comp]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
