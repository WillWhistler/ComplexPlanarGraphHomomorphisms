module

public import SymPlGH.Paper.Section15Lemma1517Printed
public import SymPlGH.Paper.Section15Lemma1568Printed
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesGram
public import SymPlGH.Paper.Section15CentreBundleFirstCount
public import SymPlGH.Paper.Section15Lemma1572Printed
public import SymPlGH.Paper.Section15CountsLemma
public import SymPlGH.Paper.Section15PiecesFurtherCut
public import SymPlGH.Paper.Section15PiecesLabelsPartC
public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15BundlesActionsNatural
public import SymPlGH.Paper.Section15PiecesEndRealisable
public import SymPlGH.Paper.Section15PiecesTransportBridge
public import SymPlGH.Paper.Section15Lemma1572ClauseFourAtCells
public import SymPlGH.Paper.Section15PiecesPtrLeftCell
public import SymPlGH.Paper.Section15PiecesGradeCentreRealisable
public import SymPlGH.Paper.Section15CentreSummandNonempty

/-!
# Lemma 15.17 as printed, at the family of Lemma 15.67(a)

At every cell of every support pair of a two-power cyclic presentation of finite type with conjugation roots, at every
place, at the family `Fp` of the coarse label wires and the bundles of the label wires of the grades of the two sides,
of the centre, of `J` and of `J′` (`jointFamily lxfer (partCFamily …)`), with any numbering `𝒩` of the family adjoined.
The pieces are the ranges of the projections `Θ_x = pieceProj R x` of the numbered labels `x` of `J`.

* `LabelStructureActs`: **a structure of the family acts on the doubled wire as in Lemma 15.17(a)**: a dagger action of
  its code, natural for the passage of every member of the family through the doubled wire, whose numbered labels act
  by orthogonal projections adding up to `1`, commuting with the two actions of `𝒩` (`LabelProjections`) and
  realisable (`DoubledNumberingRealisable`).
* `PiecesTransport`: **the transport of minimal realisable central projections through the pieces** (Lemma 15.17(d)).
* `Lemma1517AtCell`: the four parts at a cell and a place.
* `lemma_15_17_printed`: **Lemma 15.17**.

Paper: Lemma 15.17; Lemmas 15.67, 15.68, 15.69, 15.72; Section 15.4 (pieces, end projections).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Printed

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Str" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "VV" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "υJ" => (labelAction M xfer roots conj keep positive d lxfer hpc :
  Matrix Str ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Str) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρG" b:max => actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (gradeJLift M xfer roots conj keep positive d hpc b) υJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρZ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreJLift M xfer roots conj keep positive d hpc) υJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Θ" x:max => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "spL" x:max => leftEndProj M xfer roots conj keep positive d lxfer hpc R (Θ x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "spR" x:max => rightEndProj M xfer roots conj keep positive d lxfer hpc R (Θ x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cutL" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cutR" => rightCut M xfer roots conj keep positive d lxfer hpc R

/-! ### The structures of the family acting on the doubled wire -/

/-- **A structure of the family acts on the doubled wire as in Lemma 15.17(a)**: `ρ` is a dagger action of the code
of the sort `s` on the doubled wire `Vᵛ V`, natural for the passage of every member of the family through the doubled
wire; and with any numbering `𝒩` of the family adjoined, the numbered labels act on `𝒩 ⊗ Vᵛ V` by orthogonal
projections that add up to the identity and commute with the left and the right action of `𝒩`
(`LabelProjections`), and that are realisable (`DoubledNumberingRealisable`). -/
def LabelStructureActs (s : Bool ⊕ PartCIndex) (ρ : Matrix Str (((Fp).code s).H × Str) ℂ) : Prop :=
  ((Fp).code s).PlaceAction ρ ∧
    (∀ t, SymPlGH.Even.Record.PassReaderNatural ((VV).pass t) ((Fp).T t s) (placeSlice ρ)) ∧
    ∀ (Cs : (Fp).Coords) (k : ℕ) (R : Cs.FrameResolution k),
      SymPlGH.Paper.Section15.LabelProjections R s ρ (VV) ∧
      ∀ x, DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (R.openedProj s ρ x)

/-- **Two minimal realisable central projections linked through a piece** (Lemma 15.17(d)): `k` under the left and
`k'` under the right end projection of a piece `Θ_x` with `kΘ_x = Θ_x k'`. -/
def PieceLinked {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (kk kk' : Fin k → ℂ) : Prop :=
  ∃ x : Cs.X pieceSort, MinR kk ∧ MinR kk' ∧ regAlgProd (frobRegAlg R) kk (spL x) = kk ∧
    regAlgProd (frobRegAlg R) kk' (spR x) = kk' ∧ cutL kk (Θ x) = cutR kk' (Θ x)

/-- **Lemma 15.17(d) at a numbering**: for a piece `Θ_x` and minimal realisable central projections `k` under its left
and `k'` under its right end projection, either `kΘ = Θk' ≠ 0` or `kΘk' = 0`; for every such `k` exactly one such `k'`
with `kΘ = Θk'`, and for every such `k'` exactly one such `k`; and for every class of the equivalence generated by
these equations, the central projection whose cut by every minimal realisable central projection is that projection
in the class and zero outside it passes every piece. -/
def PiecesTransport {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) : Prop :=
  (∀ (x : Cs.X pieceSort) (kk kk' : Fin k → ℂ), MinR kk → regAlgProd (frobRegAlg R) kk (spL x) = kk →
    MinR kk' → regAlgProd (frobRegAlg R) kk' (spR x) = kk' →
    (cutL kk (Θ x) = cutR kk' (Θ x) ∧ cutR kk' (Θ x) ≠ 0) ∨ cutR kk' (cutL kk (Θ x)) = 0) ∧
  (∀ (x : Cs.X pieceSort) (kk : Fin k → ℂ), MinR kk → regAlgProd (frobRegAlg R) kk (spL x) = kk →
    ∃! kk' : Fin k → ℂ, MinR kk' ∧ regAlgProd (frobRegAlg R) kk' (spR x) = kk' ∧ cutL kk (Θ x) = cutR kk' (Θ x)) ∧
  (∀ (x : Cs.X pieceSort) (kk' : Fin k → ℂ), MinR kk' → regAlgProd (frobRegAlg R) kk' (spR x) = kk' →
    ∃! kk : Fin k → ℂ, MinR kk ∧ regAlgProd (frobRegAlg R) kk (spL x) = kk ∧ cutL kk (Θ x) = cutR kk' (Θ x)) ∧
  ∀ k₀ : Fin k → ℂ, MinR k₀ → ∃ e : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e ∧
    (∀ kk, MinR kk → Relation.EqvGen (PieceLinked M xfer roots conj keep positive d lxfer hpc hper R) k₀ kk →
      regAlgProd (frobRegAlg R) kk e = kk) ∧
    (∀ kk, MinR kk → ¬ Relation.EqvGen (PieceLinked M xfer roots conj keep positive d lxfer hpc hper R) k₀ kk →
      regAlgProd (frobRegAlg R) kk e = 0) ∧
    ∀ x : Cs.X pieceSort, cutL e (Θ x) = cutR e (Θ x)

/-- **Lemma 15.17(a)–(b), the parts at the family**: the grades of the two sides, the centre (acting through the lift of
its insertion into `J`) and `J` act on the doubled wire `Vᵛ V`, and `J′ = J̄` acts on `V Vᵛ`, as in (a); their numbered
projections commute (grades with grades and with `J`, the centre with the grades and with `J`); and a further cut of a
piece by a label of the centre agrees with the piece on every simple summand of `𝒩` that it meets (b). -/
def PartsAtFamily : Prop :=
  (∀ b : Bool, LabelStructureActs M xfer roots conj keep positive d lxfer hpc hper (Sum.inr (Sum.inl b)) (ρG b)) ∧
  LabelStructureActs M xfer roots conj keep positive d lxfer hpc hper (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) ∧
  (LabelStructureActs M xfer roots conj keep positive d lxfer hpc hper (labelSort true)
      (labelAction M xfer roots conj keep positive d lxfer hpc) ∧
    Clause1517aDualLeg M xfer roots conj keep positive d lxfer hpc hper) ∧
  ∀ (Cs : (Fp).Coords) (n : ℕ) (R : Cs.FrameResolution n),
    ((∀ (x : Cs.X (Sum.inr (Sum.inl true))) (y : Cs.X (Sum.inr (Sum.inl false))),
      R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y * R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x =
        R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x * R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y) ∧
    (∀ (b : Bool) (x : Cs.X (Sum.inr (Sum.inl b))) (y : Cs.X pieceSort),
      R.openedProj pieceSort υJ y * R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x =
        R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x * R.openedProj pieceSort υJ y) ∧
    (∀ (b : Bool) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X (Sum.inr (Sum.inl b))),
      R.openedProj (Sum.inr (Sum.inl b)) (ρG b) y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
        R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inl b)) (ρG b) y) ∧
    (∀ (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (y : Cs.X pieceSort),
      R.openedProj pieceSort υJ y * R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x =
        R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj pieceSort υJ y)) ∧
    ∀ (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) (j : Cs.X pieceSort) (kk : Fin n → ℂ),
      (frobNumberingAlgebra R).IsCentralProj kk →
      (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' kk → k' = 0 ∨ k' = kk) →
      ((frobNumberingAlgebra R).nlmul kk ⊗ₖ (1 : Matrix Str Str ℂ)) *
          (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj pieceSort υJ j) ≠ 0 →
      ((frobNumberingAlgebra R).nlmul kk ⊗ₖ (1 : Matrix Str Str ℂ)) *
          (R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj pieceSort υJ j) =
        ((frobNumberingAlgebra R).nlmul kk ⊗ₖ (1 : Matrix Str Str ℂ)) * R.openedProj pieceSort υJ j

end Printed

end SymPlGH.Paper.Section15Steps


/-! ### The parts at the family -/

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The shore family has an outer opening** at a place: the full frame of `|X_false|` slots of sort `false`
followed by `|X_true|` slots of sort `true`, with a slot resolution. -/
theorem shoreFamily_outerOpening_nonempty {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    (M : pair.ShoreMatrices C finite S.charts) {pc : (shoreFamily M).Tup bundleSort → ℂ}
    (hpc : IsPlace M bundleSort pc) : Nonempty (SymPlGH.Evaluation.Odd.OuterOpening (shoreFamily M)) := by
  obtain ⟨l0, r0, hl0, hr0, a0, b0, -, -, -⟩ := id hpc
  have : Nonempty ((shoreFamily M).X false) := ⟨cast (congrArg (shoreFamily M).X hl0) a0⟩
  have : Nonempty ((shoreFamily M).X true) := ⟨cast (congrArg (shoreFamily M).X hr0) b0⟩
  have hcount : ∀ (a b : ℕ) (c : Bool),
      SymPlGH.Evaluation.Frames.slotCount (fun i : Fin (a + b) => decide (a ≤ i.val)) c = if c then b else a := by
    intro a b c
    unfold SymPlGH.Evaluation.Frames.slotCount
    cases c
    · have : (Finset.univ.filter fun i : Fin (a + b) => decide (a ≤ i.val) = false) =
          Finset.univ.filter fun i => i.val < a := by
        ext i
        simp
      rw [this, Fin.card_filter_val_lt]
      simp
    · have : (Finset.univ.filter fun i : Fin (a + b) => decide (a ≤ i.val) = true) =
          Finset.univ.filter fun i => a ≤ i.val := by
        ext i
        simp
      rw [this]
      have h := Fin.card_filter_val_lt (n := a + b) (m := a)
      have total := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (a + b)))) (fun i : Fin _ => i.val < a)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at total h
      simp only [ite_true]
      omega
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ((shoreFamily M).X false) + Fintype.card ((shoreFamily M).X true) = n + 2 :=
    ⟨Fintype.card ((shoreFamily M).X false) + Fintype.card ((shoreFamily M).X true) - 2, by
      have := Fintype.card_pos (α := (shoreFamily M).X false)
      have := Fintype.card_pos (α := (shoreFamily M).X true)
      omega⟩
  let srt : Fin (n + 2) → Bool := fun i => decide (Fintype.card ((shoreFamily M).X false) ≤ i.val)
  have full : ∀ b, (shoreFamily M).slotCount srt b = Fintype.card ((shoreFamily M).X b) := by
    intro b
    rw [CodeFamily.slotCount]
    have e := hcount (Fintype.card ((shoreFamily M).X false)) (Fintype.card ((shoreFamily M).X true)) b
    rw [hn] at e
    rw [e]
    cases b <;> rfl
  obtain ⟨k, ⟨res⟩⟩ := (shoreFamily M).slotResolution_exists srt full
  exact ⟨⟨n, _, full, k, res⟩⟩

section PrintedProofs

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
local notation "VV" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "υJ" => (labelAction M xfer roots conj keep positive d lxfer hpc :
  Matrix (strType q [false, true]) ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H ×
    strType q [false, true]) ℂ)

/-- The action of `J` on the doubled wire is a dagger action of the code of `J`. -/
theorem pieceAct_placeAction :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction υJ :=
  labelAction_placeAction M xfer roots conj keep positive d lxfer hpc

/-- The action of `J` on the doubled wire is natural for the passage of every member of the family. -/
theorem pieceAct_natural (t : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural ((VV).pass t)
      ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).T t (Sum.inr (Sum.inr (Sum.inr true))))
      (placeSlice υJ) :=
  labelAction_natural_all M xfer roots conj keep positive d lxfer hpc t

/-- **Lemma 15.17(a)–(b) at the family** (`PartsAtFamily`). -/
theorem partsAtFamily : PartsAtFamily M xfer roots conj keep positive d lxfer hpc hper := by
  have hJ := pieceAct_placeAction M xfer roots conj keep positive d lxfer hpc
  have natJ := pieceAct_natural M xfer roots conj keep positive d lxfer hpc
  refine ⟨fun b => ⟨gradeJLift_placeAction M xfer roots conj keep positive d hpc b hJ, fun t =>
      joint_actionThrough_natural M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) (Sum.inl b) (Sum.inr (Sum.inr true))
        (gradeMap_F0 M xfer roots conj keep positive d hpc b
          (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
        (gradeJLift M xfer roots conj keep positive d hpc b) (gradeJLift_isLift M xfer roots conj keep positive d hpc b)
        (VV) natJ t,
      fun Cs k R => ⟨(partC_labels_project M xfer roots conj keep positive d hpc lxfer (VV) hJ natJ Cs R).2 b,
        Lemma1517Stubs.gradeNumberedLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper b R⟩⟩,
    ⟨bundleCode_placeAction_through hJ (centreJLift_isLift M xfer roots conj keep positive d hpc)
        centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob, fun t => ?_, fun Cs k R =>
      ⟨(partC_centre_project M xfer roots conj keep positive d hpc lxfer (VV) hJ natJ Cs R).2,
        Lemma1517Stubs.centreLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R⟩⟩,
    ⟨⟨labelAction_placeAction M xfer roots conj keep positive d lxfer hpc,
      labelAction_natural_all M xfer roots conj keep positive d lxfer hpc, fun Cs k R =>
        ⟨labelProj_labelProjections M xfer roots conj keep positive d lxfer hpc R,
          labelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R⟩⟩, clause1517aDualLeg hper⟩,
    fun Cs n R => ⟨?_, fun x j kk hk hmin hne =>
      partC_furtherCut M xfer roots conj keep positive d hpc lxfer hJ Cs R x j hk hmin hne⟩⟩
  · exact joint_actionThrough_natural M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
      (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc))
      (centreJLift M xfer roots conj keep positive d hpc) (centreJLift_isLift M xfer roots conj keep positive d hpc)
      (VV) natJ t
  · obtain ⟨c1, c2⟩ := partC_labels_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R
    exact ⟨c1, c2, fun b x y => partC_centre_grade_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R b x y,
      fun x y => partC_centre_J_commute M xfer roots conj keep positive d hpc lxfer hJ Cs R x y⟩

end PrintedProofs

end SymPlGH.Paper.Section15Steps

/-! ### The four parts at a cell -/

namespace SymPlGH.Paper.Section15.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

set_option hygiene false in
local notation "GA" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg

set_option hygiene false in
local notation "Fq" => jointFamily Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option hygiene false in
local notation "Gp" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R x

set_option hygiene false in
local notation "ςB" => centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

set_option hygiene false in
local notation "cPd" => R.carrierPass
  (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)

open Classical in
/-- **Lemma 15.17 at a cell and a place**, at the family of Lemma 15.67(a) (with the fine code data read through the
conjugate mirror), `d = hostDB` the residual dimension:

(a) the grades of the two sides, the centre and the two structures of piece labels act on the doubled wire by dagger
actions natural for every member of the family, their numbered labels by orthogonal realisable projections adding up
to `1` and commuting with the two actions of `𝒩` (`PartsAtFamily`, which also records that these projections
commute);
(b) `d` is the residual dimension (`residualDimension`); the grades permute the summands `p_a` of the grade-zero
algebra, an element of the grade `γ` carrying each summand to one summand; the grades fixing a summand form a group
`Γ₀`, the same for every summand, the grades with a loop there; `|Γ| = s_R s_L`; for every orthonormal basis of the
labels of the bundle of the centre, the matrices `ς_a` by which they act on the leg, the centre acting through its own
product, satisfy `Σ_a |tr ς_a|² = d ct`, `ct = |Γ₀| |S| |T| / (d |Γ|)` (also with the transposed matrices, on the leg
`V`); the Gram matrix of the slices `ρ_λ` of the labels of `J` on the doubled wire is `d` times a projection; both
partial traces of every piece are `d` times its end projections, which are realisable central projections; and a
further cut by a summand agrees with the piece on every simple summand of `𝒩` that it meets (`PartsAtFamily`);
(c) in signed coordinates the algebra of a piece is `End(ℂ^(p|q))`, passages are read as the super flip and the trace
of a projection is its rank (`pieces_c`);
(d) the transport of the minimal realisable central projections through the pieces (`PiecesTransport`). -/
def Lemma1517AtCell (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Prop :=
  PartsAtFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper ∧
  type_of% (residualDimension Yc) ∧
  ((∀ g (x : Matrix _ _ ℂ), x ∈ (GA).part g → ∀ b, x * (ZB).p b = (ZB).p ((ZB).move g b) * x) ∧
    (∀ g, Function.Bijective ((ZB).move g)) ∧
    (∀ a b, summandStabilizer (ZB) b = summandStabilizer (ZB) a) ∧
    (∀ b, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b = summandStabilizer (ZB) b) ∧
    Fintype.card (GA).G = cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false) ∧
  (∀ a : Fin (ZB).r,
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star (∑ z, U z t • ςB hpc z).trace * (∑ z, U z t • ςB hpc z).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GA).G : ℂ)))) ∧
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star ((∑ z, U z t • ςB hpc z)ᵀ).trace * ((∑ z, U z t • ςB hpc z)ᵀ).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GA).G : ℂ))))) ∧
  (∃ Pm : Matrix _ _ ℂ, IsOrthProjection Pm ∧
    famGram (placeSlice (bundlePairAct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true)) =
      (Yc.hostDB : ℂ) • Pm) ∧
  (∀ (Cs : (Fq).Coords) (k : ℕ) (R : Cs.FrameResolution k) (x : Cs.X pieceSort),
    SymPlGH.Evaluation.Odd.Codes.ptrR (Gp) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    SymPlGH.Evaluation.Odd.Codes.ptrL (cPd * Gp * (cPd)ᴴ) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
      (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R
      (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp))) ∧
  type_of% @SymPlGH.Paper.Section15.pieces_c ∧
  ∀ (Cs : (Fq).Coords) (k : ℕ) (R : Cs.FrameResolution k),
    PiecesTransport Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17 at a cell with the data of its codes** (`Lemma1517AtCell`). -/
theorem lemma_15_17_atCell (L : CrossLaws (DtS)) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Lemma1517AtCell Yc hper hpc := by
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty Yc
  obtain ⟨O₀⟩ := shoreFamily_outerOpening_nonempty Yc.M hpc
  refine ⟨partsAtFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper,
    residualDimension Yc,
    ⟨(CentralBlocks.grades_permute (ZB)).1, (CentralBlocks.grades_permute (ZB)).2.2.1,
      fun a b => (pieces_b_grades Yc hper Hg Hz comp kc Dd L a).2.2.1 b,
      centreCut_gradesWithLoop_eq_stabilizer Yc, card_grades_centreCut Yc⟩,
    fun a => centreBundle_firstCount Yc hper Hg Hz comp kc Dd L a hpc,
    pieceAction_gram_projection Yc hper Hg Hz comp kc Dd L a₀ hpc,
    fun Cs k R x => ⟨pieceProj_ptrRight Yc hper Hg Hz comp kc Dd L a₀ hpc R x,
      pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd L a₀ hpc R x,
      leftEndProj_realisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper R x,
      rightEndProj_realisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper R x⟩,
    @SymPlGH.Paper.Section15.pieces_c,
    fun Cs k R => piecesTransport_of_clauseFour Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper R (lemma_15_72_iv_printed Yc hper Hg Hz comp kc Dd L a₀ hpc R O₀)⟩

end SymPlGH.Paper.Section15.RNatCell

/-! ### Lemma 15.17 -/

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17 (pieces)**: at every cell of every support pair of a two-power cyclic presentation of period `2 ^ s`,
`1 < s`, of finite type with conjugation roots, and at every place, the four parts (a)–(d) at the family of Lemma
15.67(a) (`Lemma1517AtCell`). -/
theorem lemma_15_17_printed_core :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc),
      Section15.RNatCell.Lemma1517AtCell cell (two_lt_two_pow hs) hpc := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc
  exact Section15.RNatCell.lemma_15_17_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld
    cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
    (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
    (cellsJ_crossLaws C hs finite roots pair S cell) hpc

end SymPlGH.Paper.Section15Steps
