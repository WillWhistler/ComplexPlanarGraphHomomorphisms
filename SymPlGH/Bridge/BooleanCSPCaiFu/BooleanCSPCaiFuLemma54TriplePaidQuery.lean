module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54TriplePhysical

/-!
# Paid all-occurrence Lemma 5.4 triple chain

Two fixed right diagonal labels are appended in source order. Every
new four-port row is replaced by the actual planar three-copy
boundary, and the two diagonal labels are removed by the
nonaffine interpolation query, in reverse append order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact
open SymPlGH.Core.CaiFu

noncomputable section


/-- Both diagonal marks and the triple-chain child are paid for by a
single structured finite query. The source four-port boundary,
equality caps, and interpolation resources are all actual in `Q`;
no numerical table is promoted to actualness without them. -/
theorem cai_fu_lemma54_triple_paid_finite_query
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (u v : Q.K) :
    let sigU := guoWilliamsMarkedDiagonalSignature (1 : Q.K) u
    let sigV := guoWilliamsMarkedDiagonalSignature (1 : Q.K) v
    let childSig := caiFuFourTableSignature
      (caiFuLemma54TripleTable source.sourceValue u v)
    Nonempty (StructuredFiniteQuery
      (planeInputBitEncoding
        (((Q.extend [] [sigU]).extend [] [sigV]).extend [] [childSig]))
      (planeInputBitEncoding Q)
      (valueBitEncoding Q) (valueBitEncoding Q)
      (planarHolantTarget
        (((Q.extend [] [sigU]).extend [] [sigV]).extend [] [childSig]))
      (planarHolantTarget Q)) := by
  let sigU := guoWilliamsMarkedDiagonalSignature (1 : Q.K) u
  let sigV := guoWilliamsMarkedDiagonalSignature (1 : Q.K) v
  let P1 := Q.extend [] [sigU]
  let P2 := P1.extend [] [sigV]
  let childSig := caiFuFourTableSignature
    (caiFuLemma54TripleTable source.sourceValue u v)
  let source2 := (source.extend [] [sigU]).extend [] [sigV]
  let caps2 := (caps.extendRight sigU).extendRight sigV
  let diagU := (caiFuAppendedRightDiagonal Q.palette u).extend [] [sigV]
  let diagV := caiFuAppendedRightDiagonal P1.palette v
  have hU : ∀ a b : Fin 2,
      diagU.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else u) else 0 := by
    intro a b
    rw [PaletteFormalBoundary.extend_sourceValue]
    exact caiFuAppendedRightDiagonal_value Q.palette u a b
  have hV : ∀ a b : Fin 2,
      diagV.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else v) else 0 :=
    caiFuAppendedRightDiagonal_value P1.palette v
  let physical := caiFuLemma54TriplePhysical caps2 source2 diagU diagV
  have hphysical : ∀ bits : Fin childSig.arity → Fin 2,
      physical.sourceValue bits = (1 : Q.K) * childSig.table bits := by
    intro bits
    change Fin 4 → Fin 2 at bits
    change physical.sourceValue bits =
      (1 : Q.K) * caiFuLemma54TripleTable source.sourceValue u v bits
    rw [one_mul, caiFuLemma54TriplePhysical_value
      caps2 source2 diagU diagV u v hU hV]
    simp [source2, PaletteFormalBoundary.extend_sourceValue]
  let removeChild := caiFuRightSignatureStructuredFiniteQuery
    P2 childSig physical 1 one_ne_zero hphysical
  let resources1 := resources.extendRight Q sigU
  obtain ⟨removeV⟩ := cai_fu_parity_diagonal_interpolation_finite_query
    P1 1 v resources1.parity resources1.wire resources1.cap
    resources1.scale resources1.ratio resources1.scaleNonzero
    resources1.ratioNonzero resources1.ratioFourth
    resources1.parityValue resources1.wireValue resources1.capValue
  obtain ⟨removeU⟩ := cai_fu_parity_diagonal_interpolation_finite_query
    Q 1 u resources.parity resources.wire resources.cap
    resources.scale resources.ratio resources.scaleNonzero
    resources.ratioNonzero resources.ratioFourth
    resources.parityValue resources.wireValue resources.capValue
  exact ⟨removeU.comp (removeV.comp removeChild)⟩

/-- The source-facing zero-side branch of Lemma 5.4: an actual even
four-port boundary with `b=0`, vacuum one and opposite nonzero
determinants yields a named cleared triple child with a paid query
back to the original palette. The two diagonals are interpolated;
their values are fixed from the actual top coefficient. -/
theorem caiFuLemma54ZeroB_paidClearedOuter
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (hVac : source.sourceValue ![0,0,0,0] = 1)
    (hB : source.sourceValue ![0,0,1,1] = 0)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      source.sourceValue bits = 0)
    (hd : source.sourceValue ![1,1,1,1] ≠ 0)
    (hInner : caiFuFourInnerDet source.sourceValue =
      -(source.sourceValue ![1,1,1,1])) :
    let d := source.sourceValue ![1,1,1,1]
    let u := d⁻¹
    let v := -(2 : Q.K) * d⁻¹
    let child := caiFuLemma54TripleTable source.sourceValue u v
    let childSig := caiFuFourTableSignature child
    child ![0,0,0,0] = 1 ∧
      child ![0,0,1,1] = 0 ∧
      child ![1,1,0,0] = 0 ∧
      child ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet child = -caiFuFourInnerDet child ∧
      caiFuFourOuterDet child ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 → child bits = 0) ∧
      Nonempty (StructuredFiniteQuery
        (planeInputBitEncoding
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planeInputBitEncoding Q)
        (valueBitEncoding Q) (valueBitEncoding Q)
        (planarHolantTarget
          (((Q.extend [] [guoWilliamsMarkedDiagonalSignature 1 u]).extend []
            [guoWilliamsMarkedDiagonalSignature 1 v]).extend [] [childSig]))
        (planarHolantTarget Q)) := by
  let : CharZero Q.K := Algebra.charZero_of_charZero ℚ Q.K
  let d := source.sourceValue ![1,1,1,1]
  let u := d⁻¹
  let v := -(2 : Q.K) * d⁻¹
  let child := caiFuLemma54TripleTable source.sourceValue u v
  have hblock := caiFuLemma54TripleTable_zeroB_outer
    source.sourceValue hVac hB heven hd
  have h00 : child ![0,0,0,0] = 1 := by
    have h := congrFun (congrFun hblock 0) 0
    change child ![0,0,0,0] = 1 at h
    exact h
  have h01 : child ![0,0,1,1] = 0 := by
    have h := congrFun (congrFun hblock 0) 1
    change child ![0,0,1,1] = 0 at h
    exact h
  have h10 : child ![1,1,0,0] = 0 := by
    have h := congrFun (congrFun hblock 1) 0
    change child ![1,1,0,0] = 0 at h
    exact h
  have h11 : child ![1,1,1,1] = -(2 : Q.K) * d := by
    have h := congrFun (congrFun hblock 1) 1
    change child ![1,1,1,1] = -(2 : Q.K) * d at h
    exact h
  have hOuter : caiFuFourOuterDet child = -(2 : Q.K) * d := by
    rw [caiFuFourOuterDet, h00, h01, h10, h11]
    ring
  have hInnerDet : caiFuFourInnerDet child = (2 : Q.K) * d := by
    have hd' : d ≠ 0 := hd
    rw [caiFuLemma54TripleTable_innerDet source.sourceValue u v heven,
      hInner]
    dsimp [u, v]
    field_simp [hd']
    ring
  have h2 : (2 : Q.K) ≠ 0 := by norm_num
  have htop : child ![1,1,1,1] ≠ 0 := by
    rw [h11]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hd
  have houter : caiFuFourOuterDet child ≠ 0 := by
    rw [hOuter]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hd
  dsimp only
  refine ⟨h00, h01, h10, htop, ?_, houter, ?_, ?_⟩
  · rw [hOuter, hInnerDet]
    ring
  · exact caiFuLemma54TripleTable_even source.sourceValue u v heven
  · exact cai_fu_lemma54_triple_paid_finite_query Q source caps resources u v

/-- The same actual triple chain realizes its vacuum-normalized
table with one nonzero scalar per child occurrence. This is needed
when the exceptional `bc=2d` weights give vacuum `-3`. -/
theorem cai_fu_lemma54_triple_normalized_paid_finite_query
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (u v : Q.K)
    (hVac : caiFuLemma54TripleTable source.sourceValue u v
      ![0,0,0,0] ≠ 0) :
    let sigU := guoWilliamsMarkedDiagonalSignature (1 : Q.K) u
    let sigV := guoWilliamsMarkedDiagonalSignature (1 : Q.K) v
    let child := caiFuLemma54TripleTable source.sourceValue u v
    let childSig := caiFuFourTableSignature (caiFuFourNormalizeVacuum child)
    Nonempty (StructuredFiniteQuery
      (planeInputBitEncoding
        (((Q.extend [] [sigU]).extend [] [sigV]).extend [] [childSig]))
      (planeInputBitEncoding Q)
      (valueBitEncoding Q) (valueBitEncoding Q)
      (planarHolantTarget
        (((Q.extend [] [sigU]).extend [] [sigV]).extend [] [childSig]))
      (planarHolantTarget Q)) := by
  let sigU := guoWilliamsMarkedDiagonalSignature (1 : Q.K) u
  let sigV := guoWilliamsMarkedDiagonalSignature (1 : Q.K) v
  let P1 := Q.extend [] [sigU]
  let P2 := P1.extend [] [sigV]
  let child := caiFuLemma54TripleTable source.sourceValue u v
  let childSig := caiFuFourTableSignature (caiFuFourNormalizeVacuum child)
  let source2 := (source.extend [] [sigU]).extend [] [sigV]
  let caps2 := (caps.extendRight sigU).extendRight sigV
  let diagU := (caiFuAppendedRightDiagonal Q.palette u).extend [] [sigV]
  let diagV := caiFuAppendedRightDiagonal P1.palette v
  have hU : ∀ a b : Fin 2,
      diagU.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else u) else 0 := by
    intro a b
    rw [PaletteFormalBoundary.extend_sourceValue]
    exact caiFuAppendedRightDiagonal_value Q.palette u a b
  have hV : ∀ a b : Fin 2,
      diagV.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else v) else 0 :=
    caiFuAppendedRightDiagonal_value P1.palette v
  let physical := caiFuLemma54TriplePhysical caps2 source2 diagU diagV
  have hphysical : ∀ bits : Fin childSig.arity → Fin 2,
      physical.sourceValue bits =
        child ![0,0,0,0] * childSig.table bits := by
    intro bits
    change Fin 4 → Fin 2 at bits
    change physical.sourceValue bits =
      child ![0,0,0,0] * caiFuFourNormalizeVacuum child bits
    rw [caiFuLemma54TriplePhysical_value
      caps2 source2 diagU diagV u v hU hV]
    simp only [source2, PaletteFormalBoundary.extend_sourceValue]
    change child bits =
      child ![0,0,0,0] * ((child ![0,0,0,0])⁻¹ * child bits)
    rw [← mul_assoc, mul_inv_cancel₀ hVac, one_mul]
  let removeChild := caiFuRightSignatureStructuredFiniteQuery
    P2 childSig physical (child ![0,0,0,0]) hVac hphysical
  let resources1 := resources.extendRight Q sigU
  obtain ⟨removeV⟩ := cai_fu_parity_diagonal_interpolation_finite_query
    P1 1 v resources1.parity resources1.wire resources1.cap
    resources1.scale resources1.ratio resources1.scaleNonzero
    resources1.ratioNonzero resources1.ratioFourth
    resources1.parityValue resources1.wireValue resources1.capValue
  obtain ⟨removeU⟩ := cai_fu_parity_diagonal_interpolation_finite_query
    Q 1 u resources.parity resources.wire resources.cap
    resources.scale resources.ratio resources.scaleNonzero
    resources.ratioNonzero resources.ratioFourth
    resources.parityValue resources.wireValue resources.capValue
  exact ⟨removeU.comp (removeV.comp removeChild)⟩

end

end SymPlGH.Bridge
