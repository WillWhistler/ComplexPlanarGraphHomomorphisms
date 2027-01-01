module

public import SymPlGH.Paper.Section15SecondWireConjPlaceAction
public import SymPlGH.Paper.Section15SecondWireConjMember
public import SymPlGH.Paper.Section15SecondWireConjNatural
public import SymPlGH.Paper.Section15PiecesProjRealisableAt
public import SymPlGH.Paper.Section15PiecesJointLabels
public import SymPlGH.Paper.Section15SecondWireConjPsi

/-!
# Lemma 15.17(a): the second structure of piece labels `J′ = J̄` acting on `V ⊗ Vᵛ`

The second structure of piece labels is `J′ = J̄` (Lemma 15.66), the member `inr (inr false)` of the family of Lemma
15.67(a): the conjugate pairs with the inclusion `ῑ`, the product `m′ = conj(m_J)` and the unit `u′ = conj(u_J)`. It
acts on the wire `V ⊗ Vᵛ` through the conjugate chart `χ̄` (the proof of Lemma 15.68): the lift of the bundle carried
past `V` and cut at the place (`psiV`, `bundlePlaceW`), the object acting at the junction by the conjugate hats
(`conjHatAct ῑ`), the lists read by `𝟙^*`, scaled by `c^{-1/2}`, `c` the scale of the product of `J`
(`secondWireActionConj = bundleActConj J′ ῑ c^{-1/2}`).

* `secondWireCarrier`, `SecondWireRealisable`, `LabelStructureActsTF`: the wire `V Vᵛ` as a carrier of the family, the
  realisable maps of `𝒩 ⊗ V Vᵛ`, and a structure acting on `V Vᵛ` as in Lemma 15.17(a);
* `secondWireActionConj`: the action of `J′` on `V Vᵛ`;
* `Clause1517aDualLeg`, `clause1517aDualLeg`: **Lemma 15.17(a) for the second structure of piece labels**.

Paper: Lemma 15.17(a); Lemmas 15.43(iv), 15.66, 15.67 and 15.68.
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
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => conjPairsBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιJ" => ((BJ).X.incl : Matrix (stringWire d (pairWord true)) (BJ).X.Xo ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sJ" => (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))

/-- **The wire `V Vᵛ` as a carrier of the family** (Lemma 15.67): the coarse label wires pass it by their passages
through the legs and the bundles by `R̲_{X, V Vᵛ}`. -/
abbrev secondWireCarrier : (Fp).Carrier (strType q [true, false]) :=
  jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [true, false]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A realisable map of `𝒩 ⊗ V Vᵛ`** (Lemma 13.28; the head of Part D): a realisable map of lifts, at the frame word
of the family with the wire `V Vᵛ` appended. -/
def SecondWireRealisable
    (T : Matrix (Fin k × strType q [true, false]) (Fin k × strType q [true, false]) ℂ) : Prop :=
  LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (secondWireCarrier M xfer roots conj keep positive d lxfer hpc)
    (secondWireCarrier M xfer roots conj keep positive d lxfer hpc) (Ls [true, false]) (Ls [true, false]) T

/-- **A structure of the family acts on the wire `V Vᵛ` as in Lemma 15.17(a)**: `ρ` is a dagger action of the code of
the sort `s` on `V Vᵛ`, natural for the passage of every member of the family through `V Vᵛ`; and with any numbering
`𝒩` of the family adjoined, the numbered labels act on `𝒩 ⊗ V Vᵛ` by orthogonal projections that add up to the
identity and commute with the left and the right action of `𝒩` (`LabelProjections`), and that are realisable
(`SecondWireRealisable`). -/
def LabelStructureActsTF (s : Bool ⊕ PartCIndex)
    (ρ : Matrix (strType q [true, false]) (((Fp).code s).H × strType q [true, false]) ℂ) : Prop :=
  ((Fp).code s).PlaceAction ρ ∧
    (∀ t, SymPlGH.Even.Record.PassReaderNatural ((secondWireCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t s) (placeSlice ρ)) ∧
    ∀ (Cs : (Fp).Coords) (k : ℕ) (R : Cs.FrameResolution k),
      SymPlGH.Paper.Section15.LabelProjections R s ρ (secondWireCarrier M xfer roots conj keep positive d lxfer hpc) ∧
      ∀ x, SecondWireRealisable M xfer roots conj keep positive d lxfer hpc hper R (R.openedProj s ρ x)

/-- **The action of `J′ = J̄` on `V Vᵛ`** (Lemma 15.68 for `J′`): the lift of the bundle carried past `V` and cut at the
place, the object acting at the junction by the conjugate hats `conjHatAct ῑ`, the lists read by `𝟙^*`, scaled by
`c^{-1/2}`. -/
abbrev secondWireActionConj :
    Matrix (strType q [true, false]) (((Fp).code (labelSort false)).H × strType q [true, false]) ℂ :=
  bundleActConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl sJ⁻¹

/-- **Lemma 15.17(a) for the second structure of piece labels**: the bundle of `J′ = J̄` acts on the wire `V ⊗ Vᵛ` by
`secondWireActionConj`, a dagger action of its code natural for the passage of every member of the family; with any
numbering `𝒩` of the family adjoined its labels act on `𝒩 ⊗ V Vᵛ` by orthogonal realisable projections that commute
with the two actions of `𝒩` and add up to the identity. -/
def Clause1517aDualLeg : Prop :=
  LabelStructureActsTF M xfer roots conj keep positive d lxfer hpc hper (labelSort false)
    (secondWireActionConj M xfer roots conj keep positive d lxfer hpc)

/-! ### The proof -/

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **The action of `J′` on `V Vᵛ` is a dagger action of its code** (Lemma 15.68 for `J′`): multiplicative (the pairs
pass the reads of the lift past `V`, `conjPairs_liftReadV_hat`), unital and carrying adjoints to the cup. -/
theorem secondWireActionConj_placeAction :
    ((Fp).code (labelSort false)).PlaceAction (secondWireActionConj M xfer roots conj keep positive d lxfer hpc) := by
  have hs := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hcpos := pairLoopsScale_pos M xfer roots conj keep positive d hpc true
  have hst : star sJ = sJ := Complex.conj_ofReal _
  have hss : sJ * sJ = ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcpos.le]
  refine bundleActConj_placeAction M xfer roots conj keep positive d hpc lxfer
    (conjPairsWithProduct M xfer roots conj keep positive d hpc) (BC).X.incl sJ⁻¹ (inv_ne_zero hs) _ _
    (fun h x x' => conjPairs_liftReadV_hat M xfer roots conj keep positive d lxfer hpc h x x') ?_
    sJ 1 (conjPairsBundleUnit_vec M xfer roots conj keep positive d hpc) hs ?_ ?_
    ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ)
    (conjHatAct_conjPairs_gram M xfer roots conj keep positive d hpc) ?_
  · intro k x'
    rw [inv_inv]
    exact conjHatAct_conjPairs_mul M xfer roots conj keep positive d hpc k x'
  · rw [one_smul]
    exact conjHatAct_conjPairs_unit M xfer roots conj keep positive d hpc
  · rw [mul_one, inv_mul_cancel₀ hs]
  · rw [star_inv₀, hst, ← hss, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hs hs)]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **The action of `J′` on `V Vᵛ` is natural for the passage of every member of the family** through `V Vᵛ` (Lemma
15.68: the coarse label wires by the string form, the bundles by the anchor rule). -/
theorem secondWireActionConj_natural_all (t : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural ((secondWireCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t (labelSort false)) (placeSlice (secondWireActionConj M xfer roots conj keep positive d lxfer hpc)) := by
  rcases t with s | u
  · exact conjPairsActConj_natural_coarse M xfer roots conj keep positive d lxfer hpc sJ⁻¹ s
  · exact conjPairsActConj_natural_bundle M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc u).B sJ⁻¹

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **Lemma 15.17(a) for the second structure of piece labels** (`Clause1517aDualLeg`): the dagger action, its
naturality, the label projections (`joint_labelProjections`) and their realisability (`openedProj_realisable_at` at
the wire `V Vᵛ`, from the coaction of `J′`, a member at its normalized chart). -/
theorem clause1517aDualLeg :
    Clause1517aDualLeg M xfer roots conj keep positive d lxfer hpc hper := by
  have hs := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hρ := secondWireActionConj_placeAction (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)
  have hnat := secondWireActionConj_natural_all (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)
  have hυ := bundleAct_realisable_at M xfer roots conj keep positive d lxfer hpc hper [true, false]
    (Sum.inr (Sum.inr false))
    (secondWireActionConj M xfer roots conj keep positive d lxfer hpc)
    (conjPairsActConj_adj_mem M xfer roots conj keep positive d lxfer hpc sJ⁻¹ (inv_ne_zero hs))
  refine ⟨hρ, hnat, fun Cs k R => ⟨joint_labelProjections M xfer roots conj keep positive d lxfer _ Cs R
    [true, false] (Sum.inr (Sum.inr false)) hρ hnat, fun x => ?_⟩⟩
  exact openedProj_realisable_at M xfer roots conj keep positive d lxfer hpc hper [true, false] R hρ hnat hυ x

end SymPlGH.Paper.Section15Steps
