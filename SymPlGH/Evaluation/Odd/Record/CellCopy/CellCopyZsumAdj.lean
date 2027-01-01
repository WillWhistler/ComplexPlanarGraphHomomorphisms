module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAdjImage
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreColGram
public import SymPlGH.Evaluation.Odd.Record.Copy.CopySumDecompAdj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copies of the centre resolve the realized projection of its code (Lemma 15.17)

Lemma 15.17 (the centre of the vacuum is spanned by its block units), Lemma 15.17 (the lifted
block units `p̂_i = √d_B (γ_i ⊗ 1)(m^* η)`).

* `RNatCell.centreCopy_eq_adj`: the copy of the centre is `root Σ_(h') F(col h') R_(γ_i(h'))^*`: the coproduct of the
  unit carries the images to their involutions (`sum_vec_centreImageL`);
* `RNatCell.sum_centreCopy_ocomp_oadj`: **`Σ_i c_i c_i^* = (root · conj root) F(e)`**, from the completeness of the
  images over the slots (`sum_prod_centreImageL_star`, `RecordDatum.sum_ocomp_oadj_of_rmulO_adj`) and the
  resolution of the projection by the bundle columns (`sum_realMat_centreCol`).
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


variable (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

variable {Y N R' K zs hZ X}

set_option maxHeartbeats 480000 in
/-- **The copy of the centre in adjoint form**: `c_i = root Σ_(h') F(col h') R_(γ_i(h'))^*`. -/
theorem centreCopy_eq_adj (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    centreCopy E hK hO hF root i = root • ∑ h', RecordDatum.ocomp (RLaws)
      (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h'))
      (RecordDatum.oadj (RLaws) (RecordDatum.rmulO (RLaws) (centreImageL (E := E) hF i h'))) := by
  unfold centreCopy
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [RecordDatum.oadj_rmulO, ← sum_vec_centreImageL (E := E) hF i h', RecordDatum.rmulO_sum,
    RecordDatum.ocomp_sum_right]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [RecordDatum.rmulO_smul, ocomp_smul_right]
  rfl

set_option maxHeartbeats 1170000 in
/-- **The copies of the centre resolve the realized projection of its code**: `Σ_i c_i c_i^* = (root · conj root)
F(e)`. -/
theorem sum_centreCopy_ocomp_oadj (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) :
    ∑ i, RecordDatum.ocomp (RLaws) (centreCopy E hK hO hF root i)
        (RecordDatum.oadj (RLaws) (centreCopy E hK hO hF root i)) =
      (root * (Rn).conj root) • cellHostE Y N R' X E hK hO K := by
  have hterm : ∀ i, RecordDatum.ocomp (RLaws) (centreCopy E hK hO hF root i)
      (RecordDatum.oadj (RLaws) (centreCopy E hK hO hF root i)) = (root * (Rn).conj root) •
      RecordDatum.ocomp (RLaws) (∑ h', RecordDatum.ocomp (RLaws)
        (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h'))
        (RecordDatum.oadj (RLaws) (RecordDatum.rmulO (RLaws) (centreImageL (E := E) hF i h'))))
      (RecordDatum.oadj (RLaws) (∑ h', RecordDatum.ocomp (RLaws)
        (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h'))
        (RecordDatum.oadj (RLaws) (RecordDatum.rmulO (RLaws) (centreImageL (E := E) hF i h'))))) := fun i => by
    rw [centreCopy_eq_adj, oadj_smul, ocomp_smul_left, ocomp_smul_right, smul_smul]
  simp only [hterm]
  rw [← Finset.smul_sum, RecordDatum.sum_ocomp_oadj_of_rmulO_adj (RLaws) (fun i h => centreImageL (E := E) hF i h)
      (sum_prod_centreImageL_star hF)
      (fun h => realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h) (hF.col h))
      (fun h => (Rn).leftLinear_leftExtend (RLaws) _),
    sum_realMat_centreCol E hK hO hF]

end SymPlGH.Evaluation.Odd.Record.RNatCell
