module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The value of a copy of the centre of the cell as columns times right multiplications (Lemma 15.17)

Lemma 15.17 (the copy `√d_B (γ_i ⊗ 1)(m^* η)` of the centre: the state `y ↦ y c` with
`c = √d_B Σ_(h,h') (m^* η)(h, h') γ_i(e_h) K(col h')`).

The copy of the centre at a slot is `√d_B Σ_(h,h') (m^* η)(h, h') F(col h') ∘ r(γ_i(e_h))`, so its value is
`Σ_(h,h') √d_B (m^* η)(h, h') U(F(col h')) (R(γ_i(e_h)) ⊗ 1)` (`RNatCell.unitValC_centreCopy_rmul`): the premise
`hcf` of the reading of the turned action of a copy through its columns.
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
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

open scoped Notation.ZY Notation.YB Notation.HostY Notation.AlphY


variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws


set_option maxHeartbeats 830000 in
variable {Y N R' K zs hZ X} in
/-- **The value of a copy of the centre of the cell** (Lemma 15.17): `U(c_i) = Σ_(h,h') √d_B (m^* η)(h, h')
U(F(col h')) (R(γ_i(e_h)) ⊗ 1)`. -/
theorem unitValC_centreCopy_rmul (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (centreCopy E hK hO hF root i) =
      ∑ p ∈ (Finset.univ : Finset ((ZY).codeR.H × (ZY).codeR.H)),
        X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
          ((show Matrix
              ((Rn).Reg × WordIdx (Rn).letterDim (((AlphY).rword U).map (ResolvedChargedData.cellWireLetter R' X E)))
              ((Rn).Reg × WordIdx (Rn).letterDim []) ℂ from
            (Rn).unitValC (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K p.2)
              (hF.col p.2))) *
          (((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding ⊗ₖ
            (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ))) := by
  have e : centreCopy E hK hO hF root i =
      ∑ p ∈ (Finset.univ : Finset ((ZY).codeR.H × (ZY).codeR.H)),
        (root * (hF.vec p.1 p.2).choose) • RecordDatum.ocomp (RLaws)
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K p.2) (hF.col p.2))
          (RecordDatum.rmulO (RLaws) (fun t => (hF.image i p.1 t).choose)) := by
    unfold centreCopy
    rw [Finset.smul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [smul_smul]
  rw [e]
  exact RecordDatum.unitValC_sum_ocomp_rmulO _ _ _ _

end SymPlGH.Evaluation.Odd.Record.RNatCell
