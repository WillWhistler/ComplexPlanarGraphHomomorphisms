module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisable
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisableGen
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisableGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace
public import SymPlGH.Paper.Section15StepsLiftsRealisationRealisableGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the readout of a fine letter at a place (Lemma 15.46), for charts with either leg

The declarations of `Section15StepsLiftsLetterReadoutPlace` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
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
local notation "LC" => KindCharts.listChart K sort
local notation "Ls" => KindCharts.legString K

/-- The concatenations of strings with lists adjoined are realisable, for charts with the laws of the legs. -/
theorem concatsRealisable_kindsGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) :
    ConcatsRealisableGen (K := K) (M := M) (sort := sort) :=
  fun T T' => L.strConcat_realisable T T'

/-- The unit of the list algebra is realisable, for charts with the laws of the legs. -/
theorem unitRealisable_kindsGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) :
    UnitRealisableGen (K := K) (M := M) (sort := sort) :=
  L.unit_realisable

/-- **The cut `l(p_c)` of the leg `M` is realisable** at a place. -/
theorem legMs_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) :
    K.Realisable sort [true] [true] (legMs (q := q) sort pc) :=
  L.legMs_realisable

/-- **The cut `r(p_c)` of the leg `H` is realisable** at a place. -/
theorem legHs_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) :
    K.Realisable sort [false] [false] (legHs K sort pc) :=
  L.legHs_realisable

include xfer in
/-- **Lemma 15.46, proof: the action `ȷ` of a fine letter at a place is realisable**, from the fine wire of the
letter to `𝒩 ⊗ V Vᵛ`, when the action `jl` of the fine letters on the leg is. -/
theorem jmath_realisable_placeGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc)
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b)) (l : FineLetter) :
    (fineWord M d l.1).Realisable ((LC).tensor (Ls [true, false])) (jmathGen M K d sort pc jl l) :=
  jmath_realisableGen M K xfer d sort pc L.unit_realisable (L.returning_realisable [true, false]) jl hleg l

include xfer in
/-- **Lemma 15.46, proof: the readout of a fine letter at a place is realisable**, from `H ⊗ D ⊗ M` to
`𝒩 ⊗ Vᵛ V Vᵛ V`, when the action `jl` of the fine letters on the leg is. -/
theorem letterReadout_realisable_placeGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc)
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b)) (l : FineLetter) :
    ((((LC).tensor (Ls [false])).tensor ((fineWord M d l.1).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls realString)) (letterReadoutGen M K d sort pc jl l) :=
  letterReadout_realisableGen M K xfer d sort pc L.listChart_one_realisable L.legString_wire L.unit_realisable
    L.strConcat_realisable (L.returning_realisable [true, false]) jl hleg l

include xfer conj keep in
/-- **Lemma 15.46: the range projection of the realisation read out of a fine letter is realisable**:
for a lift `Y` of the letter at a place with realisable passages through the host, `ν⁻¹ ρ ρ^*`, `ρ = J A`,
is realisable. -/
theorem letterReadout_rangeProj_realisableGen {pc : G → ℂ} (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b)) (l : FineLetter)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × fineWire d l.1)
      (fineWire d l.1 × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (fineWire d l.1) cX)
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
      (((ν : ℂ)⁻¹) • (((letterReadoutGen M K d sort pc jl l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncodingGen (K := K) Y) *
        ((letterReadoutGen M K d sort pc jl l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncodingGen (K := K) Y)ᴴ)) :=
  rangeProj_realisableGen M K conj keep sort L (fineWord_wire M xfer d l.1) Y 1
    (letterReadoutGen M K d sort pc jl l) (letterReadout_realisable_placeGen M K xfer d sort L jl hleg l)
    h0 lam hlam hgram hP hQ ν hν hνK hlamK

include xfer conj keep in
/-- **Lemma 15.46: the passages of a lift of a fine letter, read through the realisation read out of the
letter, are realisable** (`PassagesRealised`), when the passages of the letter through the padded strings are. -/
theorem letterReadout_passagesRealisedGen {pc : G → ℂ} (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
    (hleg : ∀ b, (fineWord M d b).Realisable (K.legString [true, false]) (jl b)) (l : FineLetter)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × fineWire d l.1)
      (fineWire d l.1 × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (fineWire d l.1) cX)
    (hcX : ∀ T : List Bool, ((fineWord M d l.1).tensor ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (fineWord M d l.1)) (cX T))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (K) sort pc * (legCap (K) sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs (K) sort pc * legHs (K) sort pc = legHs (K) sort pc)
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ))
    (hlamK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    PassagesRealisedGen (K := K) Y 1 ((letterReadoutGen M K d sort pc jl l : Matrix (G × strType q (realPow 1)) _ ℂ) * liftEncodingGen (K := K) Y) ν :=
  passagesRealised_of_readoutGen M K conj keep sort L (fineWord_wire M xfer d l.1) Y 1
    (letterReadoutGen M K d sort pc jl l) (letterReadout_realisable_placeGen M K xfer d sort L jl hleg l)
    hcX lam hlam hgram hP hQ ν hν hνK hlamK

end SymPlGH.Paper.Section15Steps
