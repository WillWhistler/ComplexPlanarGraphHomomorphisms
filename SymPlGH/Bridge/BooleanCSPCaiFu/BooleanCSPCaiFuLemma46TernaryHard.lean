module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryPhase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedCopyTraceNamed
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalActualCopyHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53TwoMarkedDiagonal

/-!
# The paid ternary terminal of Cai–Fu Lemma 4.6

A two-dimensional even support in arity three is the full even
support. The defective phase gives a nonzero nonaffine diagonal.
The temporary unit-normalized ternary signature is removed by the
fixed-signature scalar recovery query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsCFGWBinaryAffine)

/-- An even binary support chart with as many assignments as there
are even words fills the even coset. -/
theorem caiFuActualEvenFull_of_chart_card
    (P : Presentation 2) (m : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (cardinality : 2 ^ chart.dimension =
      (Finset.univ.filter (fun word : Fin m → Fin 2 => booleanHammingWeight word % 2 = 0)).card) :
    ∀ word, source.sourceValue word ≠ 0 ↔ booleanHammingWeight word % 2 = 0 := by
  classical
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  let support := Finset.univ.filter (fun w : Fin m → Fin 2 => f.table w ≠ 0)
  let evenWords := Finset.univ.filter (fun w : Fin m → Fin 2 => booleanHammingWeight w % 2 = 0)
  have subset : support ⊆ evenWords := by
    intro word inside
    have present : f.table word ≠ 0 := (Finset.mem_filter.mp inside).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra odd
    exact ((map_ne_zero emb).mp present) (even word odd)
  have supportCard : support.card = 2 ^ chart.dimension := by
    let e : { w // w ∈ support } ≃ { w : Fin m → Fin 2 // f.table w ≠ 0 } :=
      Equiv.subtypeEquivRight (fun w => by simp [support])
    calc
      _ = Fintype.card ↥support := by rw [Fintype.card_coe]
      _ = _ := Fintype.card_congr e
      _ = Fintype.card (Fin chart.dimension → ZMod 2) :=
        (Fintype.card_congr chart.supportEquiv).symm
      _ = _ := by simp
  have equal : support = evenWords :=
    Finset.eq_of_subset_of_card_le subset (supportCard.symm ▸ cardinality.ge)
  intro word
  have member := congrArg (fun words : Finset (Fin m → Fin 2) => word ∈ words) equal
  have exactSupport : f.table word ≠ 0 ↔ booleanHammingWeight word % 2 = 0 := by
    simpa only [support, evenWords, Finset.mem_filter, Finset.mem_univ, true_and]
      using Iff.of_eq member
  exact (map_ne_zero emb).symm.trans exactSupport

/-- The defective ternary phase also excludes a zero output ratio. -/
theorem caiFuLemma46_defectiveRatio_nonzero (P : Presentation 2) (a b c : P.K)
    (ha : a ^ 4 = 1) (hb : b ^ 4 = 1)
    (hc : c ^ 2 = -((a * b) ^ 2)) : (a + c * b ^ 3) / 2 ≠ 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have aNZ : a ≠ 0 := by
    intro zero
    norm_num [zero] at ha
  have dsquare : (c * b ^ 3) ^ 2 = -(a ^ 2) := by
    calc
      _ = c ^ 2 * b ^ 4 * b ^ 2 := by ring
      _ = -((a * b) ^ 2) * 1 * b ^ 2 := by rw [hc, hb]
      _ = -(a ^ 2) * b ^ 4 := by ring
      _ = -(a ^ 2) := by rw [hb, mul_one]
  apply div_ne_zero _ (by norm_num)
  intro zero
  have value : c * b ^ 3 = -a := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans zero)
  rw [value, neg_sq] at dsquare
  have cancel : (2 : P.K) * a ^ 2 = 0 := by
    linear_combination dsquare
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ aNZ) cancel

/-- The appended fixed right row is a literal named table for the
extended presentation, with its arity and original port order. -/
def caiFuAppendedNamedRightTable
    (P : Presentation 2) (sig : SymPlGH.Statement.Signature P.K 2) :
    CaiFuNamedRightTableResource (P.extend [] [sig]).palette sig.arity sig.table := by
  let Q := P.extend [] [sig]
  let label : Fin Q.palette.right.length :=
    ⟨P.palette.right.length, by simp [Q, Presentation.extend, Palette.extend]⟩
  have lookup : Q.palette.right.get label = sig := by
    simp [Q, label, Presentation.extend, Palette.extend, List.get_eq_getElem, List.getElem_append_right]
  exact ⟨label, congrArg SymPlGH.Statement.Signature.arity lookup,
    fun word => caiFuLemma53MarkedSignature_cast _ _ lookup word⟩

/-- The actual even ternary boundary with two free positions gives
hardness in its original presentation, including scalar recovery at
each occurrence of the temporary normalized ternary. -/
theorem caiFuEvenTernary_structuredHard_of_twoFree
    (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (dimension : chart.dimension = 2)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue ![bit] = if bit = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table) :
    CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have full := caiFuActualEvenFull_of_chart_card P 3 source chart even (by
    rw [dimension]
    decide)
  let scale := source.sourceValue (fun _ => 0)
  let a := source.sourceValue ![0,1,1] / scale
  let b := source.sourceValue ![1,0,1] / scale
  let c := source.sourceValue ![1,1,0] / scale
  have nonzero : scale ≠ 0 := (full _).mpr (by decide)
  have hA : a ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have hB : b ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have square : c ^ 2 = -((a * b) ^ 2) :=
    caiFuEvenTernary_defectiveCrossSquare P source full roots outside
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨3, fun word => source.sourceValue word / scale⟩
  let Q := P.extend [] [sig]
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  let normalRow := caiFuAppendedNamedRightTable P sig
  let actual := normalRow.boundary
  let eqQ := eqFour.extend [] [sig]
  let wireQ := wire.extend [] [sig]
  let pinQ := pin.extend [] [sig]
  let parityQ := parity.extend [] [sig]
  have eqValueQ : eqQ.sourceValue = (caiFuCopySignature (F := Q.K) 4).table := copyValue
  have wireValueQ : ∀ u v : Fin 2, wireQ.sourceValue ![u,v] = if u = v then 1 else 0 := wireValue
  have pinValueQ : ∀ bit : Fin 2, pinQ.sourceValue ![bit] = if bit = 0 then 1 else 0 := pinValue
  have parityValueQ : parityQ.sourceValue = (caiFuEvenParitySignature (F := Q.K) 3).table := parityValue
  let leftPin := caiFuEvenSourceLeftZeroPin eqQ wireQ pinQ
  let resources := caiFuActualLowParityResources eqQ wireQ pinQ parityQ eqValueQ wireValueQ
    pinValueQ parityValueQ
  have leftValue := caiFuEvenSourceLeftZeroPin_value eqQ wireQ pinQ eqValueQ wireValueQ pinValueQ
  have first : actual.sourceValue ![0,0,0] = 1 := by
    rw [normalRow.boundary_table]
    change source.sourceValue ![0,0,0] / scale = 1
    have word : (![0,0,0] : Fin 3 → Fin 2) = fun _ => 0 := by decide
    rw [word, div_self nonzero]
  have actualEven (word : Fin 3 → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      actual.sourceValue word = 0 := by
    rw [normalRow.boundary_table]
    change source.sourceValue word / scale = 0
    rw [even word odd, zero_div]
  let cap := caiFuLemma46TernaryReadout actual leftPin eqQ wireQ eqValueQ wireValueQ resources
  obtain ⟨read, notRoot⟩ := caiFuLemma46TernaryBase_nonFourthDiagonal actual leftPin eqQ wireQ
    eqValueQ wireValueQ resources leftValue a b c first
    (normalRow.boundary_table ![0,1,1]) (normalRow.boundary_table ![1,0,1])
    (normalRow.boundary_table ![1,1,0]) hA hB square actualEven
  let ratio := (a + c * b ^ 3) / 2
  have capFirst : cap.sourceValue ![0,0] = 2 := (read 0 0).trans (by simp)
  have capLast : cap.sourceValue ![1,1] = (2 : P.K) * ratio := by
    have twice : (2 : P.K) * ratio = a + c * b ^ 3 := by
      change 2 * ((a + c * b ^ 3) / 2) = _
      rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    rw [twice]
    exact (read 1 1).trans (by rfl)
  have hard := caiFuEvenDiagonal_of_actualCopyFour_structuredHard Q eqQ cap wireQ parityQ
    eqValueQ parityValueQ wireValueQ 2 ratio (by norm_num) capFirst capLast
    (caiFuLemma46_defectiveRatio_nonzero P a b c hA hB square) notRoot
  exact hard.of_finite_query (caiFuRightSignatureStructuredFiniteQuery P sig source scale nonzero (fun word => by
    change source.sourceValue word = scale * (source.sourceValue word / scale)
    rw [mul_comm, div_mul_cancel₀ _ nonzero]))

end SymPlGH.Bridge
