module

public import SymPlGH.Bridge.CanonicalActionEntryPacketSize
public import SymPlGH.Bridge.Presented.PresentedMatrixWordCostPolynomial
public import SymPlGH.Bridge.CanonicalFeatureOrderNodup

/-!
# Source-paid polynomial cost of canonical action matrix words

The uniform standard-TM2 builder-packet printer pays for each
bounded-action matrix entry. The number of typed feature coordinates
is polynomial in unary degree. The presented-field finite matrix
word theorem then yields a uniform polynomial cost coefficient for
this changing action palette, with the finite generator family fixed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Typed bounded features have polynomial cardinality because the
canonical printed order lists every feature exactly once. -/
theorem boundedFeature_card_le_grid
    {X : Type} [Fintype X] [DecidableEq X]
    (n : ℕ) :
    Fintype.card (BoundedMonomialExponent (X × X) n) ≤
      (n + 1) ^ Fintype.card (X × X) := by
  classical
  let order := boundedFeatureCoordinateOrder (C := X × X) n
  have hcover :
      (Finset.univ : Finset
        (BoundedMonomialExponent (X × X) n)) ⊆
      order.toFinset := by
    intro i _
    exact List.mem_toFinset.mpr
      (boundedFeatureCoordinateOrder_cover n i)
  have hcard : Fintype.card
      (BoundedMonomialExponent (X × X) n) ≤ order.length := by
    have h := Finset.card_le_card hcover
    rw [Finset.card_univ,
      List.toFinset_card_of_nodup
        (boundedFeatureCoordinateOrder_nodup n)] at h
    exact h
  exact hcard.trans (boundedFeatureCoordinateOrder_length_le n)

/-- The canonical presented-field matrix-word cost coefficient is
uniformly polynomial in the unary degree that feeds the table
printer. No matrix-height hypothesis remains external. -/
theorem canonicalActionMatrixWordCost_polynomial
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    ∃ constant exponent : ℕ,
      ∀ n : ℕ,
        P.matrixWordEntryBitCost
          (fun a : A =>
            (canonicalPrintedActionTable P generators n).entries a) ≤
          constant * (unaryNatBitEncoding.size n + 1) ^ exponent := by
  classical
  obtain ⟨costConstant, costExponent, hcost⟩ :=
    presentedMatrixWordCostBudget_polynomial P (Fintype.card A)
  obtain ⟨packetConstant, packetExponent, hpacket⟩ :=
    canonicalPrintedBuilderInputPacket_polynomialSize
      P aEncoding generators
  let featureExponent := Fintype.card (X × X)
  let totalExponent := packetExponent + featureExponent
  refine ⟨costConstant * (packetConstant + 2) ^ costExponent,
    totalExponent * costExponent, ?_⟩
  intro n
  let I := BoundedMonomialExponent (X × X) n
  let Q := unaryNatBitEncoding.size n + 1
  let packet := (canonicalPrintedBuilderInputPacketProgram P
    aEncoding generators).run n
  let packetSize := (rawBuilderInputPacketEncoding
    aEncoding P.bitEncoding).size packet
  have hQ : 1 ≤ Q := by dsimp [Q]; omega
  have hdegree : n + 1 ≤ Q := by
    dsimp [Q]
    have h := value_le_unaryNatBitEncoding_size n
    omega
  have hfeatures : Fintype.card I ≤ Q ^ featureExponent := by
    calc
      Fintype.card I ≤ (n + 1) ^ featureExponent :=
        boundedFeature_card_le_grid n
      _ ≤ Q ^ featureExponent :=
        Nat.pow_le_pow_left hdegree featureExponent
  have hpacketSize : packetSize ≤
      packetConstant * Q ^ packetExponent :=
    hpacket n
  have hpowFeatures : Q ^ featureExponent ≤
      Q ^ totalExponent :=
    Nat.pow_le_pow_right (by omega) (by
      dsimp [totalExponent]; omega)
  have hpowPacket : Q ^ packetExponent ≤
      Q ^ totalExponent :=
    Nat.pow_le_pow_right (by omega) (by
      dsimp [totalExponent]; omega)
  have hfeatures' : Fintype.card I ≤
      Q ^ totalExponent := hfeatures.trans hpowFeatures
  have hpacketSize' : packetSize ≤
      packetConstant * Q ^ totalExponent :=
    hpacketSize.trans
      (Nat.mul_le_mul_left packetConstant hpowPacket)
  have hone : 1 ≤ Q ^ totalExponent :=
    Nat.one_le_pow totalExponent Q hQ
  have hbase : Fintype.card I + packetSize + 1 ≤
      (packetConstant + 2) * Q ^ totalExponent := by
    calc
      _ ≤ Q ^ totalExponent +
          packetConstant * Q ^ totalExponent +
          Q ^ totalExponent :=
        Nat.add_le_add (Nat.add_le_add hfeatures'
          hpacketSize') hone
      _ = (packetConstant + 2) * Q ^ totalExponent := by ring
  have hpaid := canonicalActionMatrixWordCost_le_builderPacket
    P aEncoding generators n
  have hbudget := hcost (Fintype.card I) packetSize
  calc
    P.matrixWordEntryBitCost
        (fun a : A =>
          (canonicalPrintedActionTable P generators n).entries a) ≤
      presentedMatrixWordCostBudget P (Fintype.card A)
        (Fintype.card I) packetSize := hpaid
    _ ≤ costConstant *
        (Fintype.card I + packetSize + 1) ^ costExponent :=
      hbudget
    _ ≤ costConstant *
        ((packetConstant + 2) * Q ^ totalExponent) ^
          costExponent := by gcongr
    _ = costConstant * (packetConstant + 2) ^ costExponent *
          Q ^ (totalExponent * costExponent) := by
      simp [mul_pow, pow_mul, mul_assoc]

end SymPlGH.Bridge
