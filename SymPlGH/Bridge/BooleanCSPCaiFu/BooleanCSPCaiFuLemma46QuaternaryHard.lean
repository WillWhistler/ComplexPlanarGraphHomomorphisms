module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryPhase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryDressing
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSignedHardness
public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport

/-!
# The paid quaternary terminal of Cai–Fu Lemma 4.6

The two inverse face chains normalize the four-port source. The
ordered two-copy contraction and zero cap give a ternary signed
table with nonaffine support. The even real-line reduction applies,
and the normalized source is paid back to its original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine)

private theorem quaternarySignedChild_entries
    {K : Type} [Field K] [CharZero K] {palette : Palette K 2}
    (child : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (e₁ e₂ e₃ e₄ u v alpha : K)
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) (he₃ : e₃ ^ 2 = 1) (he₄ : e₄ ^ 2 = 1)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (halpha : alpha ^ 2 = u * v)
    (h000 : child.sourceValue ![0,0,0] = 2)
    (h011 : child.sourceValue ![0,1,1] = 1 + e₃ * e₄)
    (h101 : child.sourceValue ![1,0,1] = 2 * (e₃ * u * v * alpha) * (e₁ * e₃ * v * alpha))
    (h110 : child.sourceValue ![1,1,0] =
      (e₃ * u * v * alpha) * (e₂ * alpha) + (e₁ * e₃ * v * alpha) * (u * alpha))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) :
    ∀ word, child.sourceValue word = 0 ∨ child.sourceValue word = 2 ∨ child.sourceValue word = -2 := by
  have h101' : child.sourceValue ![1,0,1] = 2 * (e₁ * v) := by
    rw [h101, mul_assoc, caiFuLemma46QuaternaryPair_middleProduct e₁ e₃ u v alpha he₃ hu hv halpha]
  have h110' : child.sourceValue ![1,1,0] = e₃ * (e₁ + e₂) :=
    h110.trans (caiFuLemma46QuaternaryPair_crossSum e₁ e₂ e₃ u v alpha hu hv halpha)
  have words : ∀ w : Fin 3 → Fin 2, booleanHammingWeight w % 2 ≠ 0 ∨
      w = ![0,0,0] ∨ w = ![0,1,1] ∨ w = ![1,0,1] ∨ w = ![1,1,0] := by decide
  intro word
  rcases words word with odd | rfl | rfl | rfl | rfl
  · exact Or.inl (even word odd)
  · exact Or.inr (Or.inl h000)
  · rcases sq_eq_one_iff.mp he₃ with same | same <;> rcases sq_eq_one_iff.mp he₄ with last | last <;>
      norm_num [h011, same, last]
  · rcases sq_eq_one_iff.mp he₁ with same | same <;> rcases sq_eq_one_iff.mp hv with last | last <;>
      norm_num [h101', same, last]
  · rcases sq_eq_one_iff.mp he₁ with f | f <;>
      rcases sq_eq_one_iff.mp he₂ with s | s <;> rcases sq_eq_one_iff.mp he₃ with t | t <;>
      norm_num [h110', f, s, t]

/-- A full even quaternary chart whose literal sections are affine
has the original-palette structured hardness of the three-free-port
case of Cai–Fu Lemma 4.6. -/
theorem caiFuEvenQuaternary_structuredHard_of_threeFree
    (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (dimension : chart.dimension = 3)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P 2 source slot bit))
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
  have full := caiFuActualEvenFull_of_chart_card P 4 source chart even (by rw [dimension]; decide)
  let scale := source.sourceValue (fun _ => 0)
  let a (word : Fin 4 → Fin 2) := source.sourceValue word / scale
  have vacuum : scale ≠ 0 := (full _).mpr (by decide)
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, signs, sourceA, sourceG, sourceC, sourceD⟩ :=
    caiFuEvenQuaternary_phaseSigns P source full roots sections outside
  let b := a ![0,0,1,1]
  let c := a ![1,1,0,0]
  let A := a ![0,1,1,0]
  let B := a ![0,1,0,1]
  let D := a ![1,0,0,1]
  let G := a ![1,0,1,0]
  let d := a ![1,1,1,1]
  let u := b ^ 2
  let v := D ^ 2
  let alpha := b * D
  have bRoot : b ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have cRoot : c ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have BRoot : B ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have DRoot : D ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  obtain ⟨hu, hv, alphaSq, dressedB, dressedA, dressedD, dressedG, dressedd⟩ :=
    caiFuLemma46Quaternary_dressedPhases b c A B G D d e₁ e₂ e₃ e₄
      bRoot BRoot DRoot he₃ sourceA sourceG sourceC sourceD
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, a⟩
  let Q := P.extend [] [sig]
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  let row := caiFuAppendedNamedRightTable P sig
  let actual := row.boundary
  let eqQ := eqFour.extend [] [sig]
  let wireQ := wire.extend [] [sig]
  let pinQ := pin.extend [] [sig]
  let parityQ := parity.extend [] [sig]
  have copyQ : eqQ.sourceValue = (caiFuCopySignature (F := Q.K) 4).table := copyValue
  have wireVQ : ∀ x y : Fin 2, wireQ.sourceValue ![x,y] = if x = y then 1 else 0 := wireValue
  have pinVQ : ∀ x : Fin 2, pinQ.sourceValue ![x] = if x = 0 then 1 else 0 := pinValue
  have parityVQ : parityQ.sourceValue = (caiFuEvenParitySignature (F := Q.K) 3).table := parityValue
  let leftPin := caiFuEvenSourceLeftZeroPin eqQ wireQ pinQ
  have leftPinValue := caiFuEvenSourceLeftZeroPin_value eqQ wireQ pinQ copyQ wireVQ pinVQ
  have unitVacuum : actual.sourceValue ![0,0,0,0] = 1 := by
    rw [row.boundary_table]
    change source.sourceValue ![0,0,0,0] / scale = 1
    have word : (![0,0,0,0] : Fin 4 → Fin 2) = fun _ => 0 := by decide
    rw [word, div_self vacuum]
  have actualEven (word : Fin 4 → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      actual.sourceValue word = 0 := by
    rw [row.boundary_table]
    change source.sourceValue word / scale = 0
    rw [even word odd, zero_div]
  let dressed := caiFuLemma46QuaternaryDress actual leftPin eqQ wireQ copyQ wireVQ
  obtain ⟨q0, qb, qc, qd, qB, qA, qD, qG⟩ :=
    caiFuLemma46QuaternaryDress_evenTable actual leftPin eqQ wireQ copyQ wireVQ leftPinValue
      b c A B G D d unitVacuum (row.boundary_table ![0,0,1,1]) (row.boundary_table ![0,1,0,1])
      (row.boundary_table ![0,1,1,0]) (row.boundary_table ![1,0,0,1]) (row.boundary_table ![1,0,1,0])
      (row.boundary_table ![1,1,0,0]) (row.boundary_table ![1,1,1,1]) actualEven
  have dressedEven := caiFuLemma46QuaternaryDress_oddZero actual leftPin eqQ wireQ copyQ wireVQ
    leftPinValue b c unitVacuum (row.boundary_table ![1,1,0,0]) (row.boundary_table ![0,0,1,1]) actualEven
  let pair := caiFuEvenDiagonalCopyPair eqQ wireQ
  have pairValue (x y : Fin 2) : pair.sourceValue ![x,y] = if x = y then 1 else 0 := by
    change (caiFuEvenDiagonalCopyPair eqQ wireQ).sourceValue ![x,y] = _
    rw [caiFuEvenDiagonalCopyPair_value eqQ wireQ copyQ]
    simp [wireVQ]
  let child := caiFuLemma46QuaternaryZeroChild dressed pair pair leftPin
  have hqB := qB.trans dressedB
  have hqA := qA.trans dressedA
  have hqD := qD.trans dressedD
  have hqG := qG.trans dressedG
  have hqd := qd.trans dressedd
  have outsideSupport : ¬ IsBinaryAffineSupport
      (⟨3, child.sourceValue⟩ : SymPlGH.Statement.Signature Q.K 2) :=
    caiFuLemma46QuaternaryZeroChild_nonaffineSupport dressed pair pair leftPin pairValue pairValue leftPinValue
      e₁ e₂ e₃ e₄ u v alpha he₁ he₂ he₃ he₄ hu hv alphaSq signs q0 (qb.trans bRoot)
      hqB hqA hqD hqG (qc.trans cRoot) hqd dressedEven
  obtain ⟨h000, h011, h101, h110⟩ := caiFuLemma46QuaternaryZeroChild_evenEntries
    dressed pair pair leftPin pairValue pairValue leftPinValue
    (e₃ * u * v * alpha) (e₁ * e₃ * v * alpha) (u * alpha) (e₂ * alpha) (e₃ * e₄)
    q0 (qb.trans bRoot) hqB hqA hqD hqG (qc.trans cRoot) hqd dressedEven
  have childEven (word : Fin 3 → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      child.sourceValue word = 0 := by
    have wordEq : word = ![word 0,word 1,word 2] := by funext i; fin_cases i <;> rfl
    rw [wordEq] at odd ⊢
    exact caiFuLemma46QuaternaryZeroChild_oddZero dressed pair pair leftPin
      pairValue pairValue leftPinValue dressedEven (word 0) (word 1) (word 2) odd
  have sgn := quaternarySignedChild_entries child e₁ e₂ e₃ e₄ u v alpha
    he₁ he₂ he₃ he₄ hu hv alphaSq h000 h011 h101 h110 childEven
  have outsideChild : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature Q child) := by
    intro affine
    apply outsideSupport
    obtain ⟨rows, eqs⟩ := affine.is_binary_affine_support Complex.I Complex.I_sq
      (caiFuComplexBoundarySignature Q child) (by
        refine ⟨![0,0,0], (map_ne_zero (presentationComplexEmbedding Q)).mpr ?_⟩
        exact h000.symm ▸ (by norm_num : (2 : Q.K) ≠ 0))
    exact ⟨rows, fun x => (map_ne_zero (presentationComplexEmbedding Q)).symm.trans (eqs x)⟩
  let R := caiFuLowParityPresentation Q
  let resources := caiFuActualLowParityResources eqQ wireQ pinQ parityQ copyQ wireVQ pinVQ parityVQ
  have hard : CaiFuStructuredPlanarHard R := caiFuEvenReal_of_namedNormalization_structuredHard R
    (caiFuLowParityZeroPin Q) (caiFuLowParityBinaryGate Q) (caiFuLowParityTernaryGate Q)
    (eqQ.toCaiFuLowParity Q) (wireQ.toCaiFuLowParity Q) (pinQ.toCaiFuLowParity Q) (parityQ.toCaiFuLowParity Q)
    copyQ wireVQ pinVQ parityVQ 3 (child.toCaiFuLowParity Q)
    (CaiFuBoundaryRealUpToScale.of_signed Q child 2 (by norm_num) sgn) childEven outsideChild
  let remove := caiFuRightSignatureStructuredFiniteQuery P sig source scale vacuum (fun word => by
    change source.sourceValue word = scale * (source.sourceValue word / scale)
    rw [mul_comm, div_mul_cancel₀ _ vacuum])
  exact (hard.of_finite_query (caiFuActualLowParityStructuredFiniteQuery Q resources)).of_finite_query remove

end SymPlGH.Bridge
