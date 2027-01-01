module

public import SymPlGH.Paper.Section15DualLegCharts
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlace
public import SymPlGH.Paper.Section15StepsLegCaps

/-!
# Lemma 15.17(a): the laws of the legs at a place, for charts of the shore with either leg

The lemmas on the lifts of Part D use the charts of the shore through a short list of facts on the legs at a
place `p_c`: every place of a list is full with the constant `m = |S| |T| / q`, the cap `ev` of the leg has
`ev ev^* = m`, the cuts of the two legs are self-adjoint idempotents with the traces `m` against the basis of the
list algebra, the caps of `Vᵛ V` and `V Vᵛ` are natural, and the strings, their concatenations and the cuts at the
place are realisable. `LegPlaceLaws K sort pc` collects these facts for charts `K` of the shore.

Paper: Lemma 15.17(a); Lemma 15.40; Lemma 15.45; Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

/-- **The laws of the legs at a place** `p_c`, for charts `K` of the shore `M`: `p_c` is a place, every place of
a list is full with the constant `m = |S| |T| / q`, `ev ev^* = m`, the cuts `M = l(p_c)(𝒩 ⊗ V)` and
`H = r(p_c)(𝒩 ⊗ Vᵛ)` are self-adjoint idempotents with the traces `m` against the basis of `𝒩`, the caps of
`Vᵛ V` and of `V Vᵛ` are natural, and the strings returning to the place, the concatenations and the cuts are
realisable. -/
structure LegPlaceLaws (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
    {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) : Prop where
  isPlace : IsPlace M sort pc
  /-- Every place of a list is full (Lemma 15.40, first part), with the constant `m`, on both legs. -/
  placesFull : placesFull_statement K sort pc ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹)
  /-- `ev ev^* = m`. -/
  legCap_gram : legCap K sort pc * (legCap K sort pc)ᴴ =
    ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) • 1
  legMs_idem : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc
  legMs_herm : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc
  legHs_idem : legHs K sort pc * legHs K sort pc = legHs K sort pc
  legHs_herm : (legHs K sort pc)ᴴ = legHs K sort pc
  /-- `Tr(l(p_c) r(e)) = m` on `𝒩 ⊗ V`, for every basis element `e` of `𝒩`. -/
  legM_trace : ∀ e, (legMs (q := q) sort pc *
    adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single e 1)).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹
  /-- `Tr(l(e) r(p_c)) = m` on `𝒩 ⊗ Vᵛ`, for every basis element `e` of `𝒩`. -/
  legH_trace : ∀ e, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single e 1) *
    legHs K sort pc).trace = (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹
  /-- The cap of `Vᵛ V` is natural. -/
  legCap_hom : Carrier.Hom (K.strCarrier [false, true]) (K.strCarrier []) (legCapVec q)
  /-- The cap of `V Vᵛ` is natural. -/
  legCap'_hom : Carrier.Hom (K.strCarrier [true, false]) (K.strCarrier []) (legCapVec q)
  /-- The strings returning to the place are cut by realisable projections. -/
  returning_realisable : ∀ T, K.Realisable sort T T (returning K sort pc T)
  /-- The caps of `Vᵛ V` and of `V Vᵛ` are realisable. -/
  cap_realisable : K.Realisable sort [false, true] [] (cap M sort) ∧ K.Realisable sort [true, false] [] (cap' M sort)
  /-- The cut `l(p_c)` of the leg `M` is realisable. -/
  legMs_realisable : K.Realisable sort [true] [true] (legMs (q := q) sort pc)
  /-- The cut `r(p_c)` of the leg `H` is realisable. -/
  legHs_realisable : K.Realisable sort [false] [false] (legHs K sort pc)
  /-- The concatenations of strings with lists adjoined are realisable. -/
  strConcat_realisable : ∀ T T' : List Bool, (((K.listChart sort).tensor (K.legString T)).tensor
    ((K.listChart sort).tensor (K.legString T'))).Realisable
      ((K.listChart sort).tensor (K.legString (T ++ T'))) (strConcat K sort T T')
  /-- A realisable map of the second factor, read through the concatenation, is realisable. -/
  concat_one_realisable : ∀ (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ),
    K.Realisable sort T' T' f → K.Realisable sort (T ++ T') (T ++ T')
      (strConcat K sort T T' *
        ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ f) *
        (strConcat K sort T T')ᴴ)
  /-- A realisable map of the first factor, read through the concatenation, is realisable. -/
  concat_realisable_one : ∀ (T T' : List Bool)
    (f : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ),
    K.Realisable sort T T f → K.Realisable sort (T ++ T') (T ++ T')
      (strConcat K sort T T' *
        (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T') ℂ)) *
        (strConcat K sort T T')ᴴ)
  /-- The passage of the coarse label wire `s` through a string of legs is a member of the bank, letter by
  letter. -/
  strCarrier_pass_mem_side : ∀ (s : Bool) (T : List Bool), (K.strCarrier T).pass s ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) (K.legString T).side)
        (Fin.append (K.legString T).side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) (K.legString T).current)
        (Fin.append (K.legString T).current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart charts s) (K.legString T).chart)
        (orderedProductChart (K.legString T).chart (outerCodeChart charts s))
  /-- Every string of legs is a wire: its identity is realisable. -/
  legString_wire : ∀ T : List Bool, (K.legString T).Realisable (K.legString T) 1
  /-- The list wire is a wire: its identity is realisable. -/
  listChart_one_realisable : (K.listChart sort).Realisable (K.listChart sort) 1
  /-- The unit of the list algebra is realisable as a state of the list wire. -/
  unit_realisable : (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable (K.listChart sort)
    (Matrix.of fun z (_ : Unit) => (shoreFamily M).frameUnit sort z)
  /-- **The two actions of a place are realisable** on a wire with a list adjoined, for a carrier whose passages
  are members of the bank. -/
  place_actions_realisable : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y)
    (H : WordChart (FramedCyclicPresentation.localPalette D period) Y), H.Realisable H 1 →
    (∀ s, Pc.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) H.side) (Fin.append H.side (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart charts s) H.chart) (orderedProductChart H.chart (outerCodeChart charts s))) →
    ((K.listChart sort).tensor H).Realisable ((K.listChart sort).tensor H) (adjLeft (shoreFamily M) sort pc) ∧
      ((K.listChart sort).tensor H).Realisable ((K.listChart sort).tensor H) (adjRight (shoreFamily M) sort Pc pc)

/-- **The two actions of a place are realisable on every string with a list adjoined**, at charts with the laws of
the legs at the place. -/
theorem LegPlaceLaws.place_actions_realisable_string
    {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
    {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (L : LegPlaceLaws K sort pc) (T : List Bool) :
    K.Realisable sort T T (adjLeft (shoreFamily M) sort pc) ∧
      K.Realisable sort T T (adjRight (shoreFamily M) sort (K.strCarrier T) pc) :=
  L.place_actions_realisable (K.strCarrier T) (K.legString T) (L.legString_wire T)
    (fun s => L.strCarrier_pass_mem_side s T)

end SymPlGH.Paper.Section15Steps
