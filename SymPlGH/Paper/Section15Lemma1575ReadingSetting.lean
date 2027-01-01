module


public import SymPlGH.Paper.Section15Lemma1575ReadingSingle
public import SymPlGH.Paper.Section15PiecesT2_1572OnePieceOnto
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordCross
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordProd

/-!
# Lemma 15.75 (T2e): the inverse of the transport is a reading of the calculi, in the setting of (T2)

* `transportReading_of_setting_of_prod`: the reading in the setting of (T2), inverse to the transport on the maps of the
  lifts and on the words and keeping the lifted maps, from the products over `𝒩` under the transport;
* `transportReading_lifted_of_setting`: **the reading in the setting of (T2)**, inverse to the transport on the maps of
  the lifts and on the words, keeping the lifted maps;
* `transportReading_of_setting_proof`: the reading in the setting of (T2), inverse to the transport on the maps of the
  lifts and on the words.

Paper: Lemma 15.75 (T2b), (T2c), (T2e).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The inverse of the transport is a reading of the calculi** in the setting of (T2) ((T2e), the carried
coordinates), inverse to the transport on the maps of the lifts and on the words and keeping the lifted maps, when the
transport respects products over `𝒩`. -/
theorem transportReading_of_setting_of_prod (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (hprod : StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f) :
    ∃ τ : CalcReading (CL e) (CL f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' f * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g := by
  have hone := onePieceAll_of_setting h
  have he := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hf := (isNumCentralProj_end_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h).1
  have hch := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  exact transportReading_of_inputs M xfer roots conj keep positive d lxfer hpc hper R O L h hone
    (onePieceOnto_of_setting h) hprod
    (strRelWCrossLaw_of_chain M xfer roots conj keep positive d lxfer hpc hper R he hch)
    (singleTransportLaw_of_chain M xfer roots conj keep positive d lxfer hpc hper R hone _ he hf hch)

/-- **The inverse of the transport is a reading of the calculi** in the setting of (T2) ((T2e), the carried
coordinates), inverse to the transport on the maps of the lifts and on the words, and keeping the lifted maps: the cut
by `ẽ` of a map of the lifts of words passed by the pieces goes to its cut by `e`. -/
theorem transportReading_lifted_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    ∃ τ : CalcReading (CL e) (CL f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' f * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * g :=
  transportReading_of_setting_of_prod M xfer roots conj keep positive d lxfer hpc hper R O L h
    (strRelWProdLaw_of_chain hper (isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h)
      (wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h))

/-- **The inverse of the transport is a reading of the calculi** in the setting of (T2) ((T2e), the carried
coordinates): a reading of the calculus at `ẽ` in that at `e`, inverse to the transport on the maps of the lifts and on
the words. -/
theorem transportReading_of_setting_proof (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    ∃ τ : CalcReading (CL e) (CL f),
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ ∧
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ := by
  obtain ⟨τ, h1, h2, -⟩ := transportReading_lifted_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  exact ⟨τ, h1, h2⟩

end SymPlGH.Paper.Section15Steps
