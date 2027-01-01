module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisable
public import SymPlGH.Paper.Section15StepsShoreChartsKinds

/-!
# Section 15.11, group D8: the readout of a fine letter at a place (Lemma 15.46)

At a place `p_c` and lists of any sort, the unit and the concatenations of the list algebra, the cuts `l(p_c)`,
`r(p_c)` of the legs and the projection `(V Vᵛ)^c` are realisable (`Section15StepsShoreChartsKinds`), so:

* `concatsRealisable_kinds`, `unitRealisable_kinds`, `legMs_realisable`, `legHs_realisable`: the inputs;
* `jmath_realisable_place`: the action `ȷ` of a fine letter, with the lists adjoined and cut by the place;
* `letterReadout_realisable_place`: the readout `J` of a fine letter;
* `letterReadout_rangeProj_realisable`: the range projection `ν⁻¹ ρ ρ^*` of the realisation `ρ = J A` of a
  lift of the letter;
* `letterReadout_passagesRealised`: the passages of the lift read through `ρ = J A` (`PassagesRealised`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
theorem concatsRealisable_kinds (positive : 0 < q) : ConcatsRealisable (M := M) (sort := sort) :=
  fun T T' => kindList_strConcat_realisable M xfer roots conj keep sort positive T T'

include xfer roots in
theorem unitRealisable_kinds : UnitRealisable (M := M) (sort := sort) :=
  kindList_unit_realisable M xfer roots sort

include xfer roots conj keep in
/-- **The cut `l(p_c)` of the leg `M` is realisable** at a place. -/
theorem legMs_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    (K).Realisable sort [true] [true] (legMs (q := q) sort pc) :=
  (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((K).strCarrier [true]) (Ls [true])
    (legString_wire (M := M) C positive [true]) (fun s => strCarrier_pass_mem_side M xfer C positive s [true])).1

include xfer roots conj keep in
/-- **The cut `r(p_c)` of the leg `H` is realisable** at a place. -/
theorem legHs_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    (K).Realisable sort [false] [false] (legHs (K) sort pc) :=
  (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((K).strCarrier [false]) (Ls [false])
    (legString_wire (M := M) C positive [false]) (fun s => strCarrier_pass_mem_side M xfer C positive s [false])).2

include xfer roots conj keep in
/-- **Lemma 15.46, proof: the action `ȷ` of a fine letter at a place is realisable**, from the fine wire of the
letter to `𝒩 ⊗ V Vᵛ`. -/
theorem jmath_realisable_place (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) (l : FineLetter) :
    (fineWord M d l.1).Realisable ((LC).tensor (Ls [true, false])) (jmath M d sort pc l) :=
  jmath_realisable M xfer conj keep d roots positive sort pc (unitRealisable_kinds M xfer roots sort)
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc [true, false]) l

include xfer roots conj keep in
/-- **Lemma 15.46, proof: the readout of a fine letter at a place is realisable**, from `H ⊗ D ⊗ M` to
`𝒩 ⊗ Vᵛ V Vᵛ V`. -/
theorem letterReadout_realisable_place (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) (l : FineLetter) :
    ((((LC).tensor (Ls [false])).tensor ((fineWord M d l.1).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls realString)) (letterReadout M d sort pc l) :=
  letterReadout_realisable M xfer conj keep d roots positive sort pc (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive)
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc [true, false]) l

include xfer roots conj keep in
/-- **Lemma 15.46: the range projection of the realisation read out of a fine letter is realisable**:
for a lift `Y` of the letter at a place with realisable passages through the host, `ν⁻¹ ρ ρ^*`, `ρ = J A`,
is realisable. -/
theorem letterReadout_rangeProj_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    (l : FineLetter)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × fineWire d l.1)
      (fineWire d l.1 × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) (fineWire d l.1) cX)
    (h0 : ((fineWord M d l.1).tensor ((LC).tensor (Ls (padded [])))).Realisable
      (((LC).tensor (Ls (padded []))).tensor (fineWord M d l.1)) (cX []))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (K) sort pc * (legCap (K) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (K) sort pc * legHs (K) sort pc = legHs (K) sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    (K).Realisable sort (realPow 1) (realPow 1)
      (((ν : ℂ)⁻¹) • (((letterReadout M d sort pc l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncoding Y) *
        ((letterReadout M d sort pc l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncoding Y)ᴴ)) :=
  rangeProj_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (fineWord_wire M xfer d l.1) Y 1
    (letterReadout M d sort pc l) (letterReadout_realisable_place M xfer roots conj keep d sort positive hpc l)
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    h0 lam hlam hgram hP hQ ν hν hνK hlamK

include xfer roots conj keep in
/-- **Lemma 15.46: the passages of a lift of a fine letter, read through the realisation read out of the
letter, are realisable** (`PassagesRealised`), when the passages of the letter through the padded strings are. -/
theorem letterReadout_passagesRealised (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    (l : FineLetter)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × fineWire d l.1)
      (fineWire d l.1 × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) (fineWire d l.1) cX)
    (hcX : ∀ T : List Bool, ((fineWord M d l.1).tensor ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (fineWord M d l.1)) (cX T))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (K) sort pc * (legCap (K) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (K) sort pc * legHs (K) sort pc = legHs (K) sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    PassagesRealised Y 1 ((letterReadout M d sort pc l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncoding Y) ν :=
  passagesRealised_of_readout M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (fineWord_wire M xfer d l.1) Y 1
    (letterReadout M d sort pc l) (letterReadout_realisable_place M xfer roots conj keep d sort positive hpc l)
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    hcX lam hlam hgram hP hQ ν hν hνK hlamK

end SymPlGH.Paper.Section15Steps
