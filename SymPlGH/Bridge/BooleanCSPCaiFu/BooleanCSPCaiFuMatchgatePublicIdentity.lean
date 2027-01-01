module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBorderedMatchgatePivot
public import SymPlGH.Problem.PfaffianSupportIdentity

/-!
# Physical charts from the public Boolean Matchgate Identities

The occupied-support equations and the public ordered word equations
use the same ranks. The public convention includes one extra minus
sign on every term.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian SymPlGH.GHStatement
open scoped symmDiff

noncomputable section

private theorem caiFuMatchgateOccupiedTable_binaryOneSupport (P : Statement.Presentation 2)
    (signature : Statement.Signature P.K 2) (word : Fin signature.arity → Fin 2) :
    caiFuMatchgateOccupiedTable P signature (binaryOneSupport word) = signature.table word := by
  have support : binaryOneSupport word = occupiedBooleanPorts word := by
    ext port
    simp [binaryOneSupport, occupiedBooleanPorts]
  rw [support, caiFuMatchgateOccupiedTable_readout]

private theorem caiFuMatchgateIdentitySum_eq_neg_binarySum (P : Statement.Presentation 2)
    (signature : Statement.Signature P.K 2) {m : ℕ}
    (x y : Fin signature.arity → Fin 2) (positions : Fin m → Fin signature.arity)
    (size : (binaryOneSupport x ∆ binaryOneSupport y).card = m)
    (ordered : positions = (binaryOneSupport x ∆ binaryOneSupport y).orderEmbOfFin size) :
    (∑ port ∈ binaryOneSupport x ∆ binaryOneSupport y,
      (-1 : P.K) ^ ((binaryOneSupport x ∆ binaryOneSupport y).filter (· < port)).card *
        caiFuMatchgateOccupiedTable P signature (binaryOneSupport x ∆ {port}) *
        caiFuMatchgateOccupiedTable P signature (binaryOneSupport y ∆ {port})) =
      -∑ t : Fin m, (-1 : P.K) ^ (t.val + 1) *
        signature.table (binaryToggleAt x (positions t)) *
        signature.table (binaryToggleAt y (positions t)) := by
  let difference := binaryOneSupport x ∆ binaryOneSupport y
  let term (port : Fin signature.arity) := (-1 : P.K) ^ (difference.filter (· < port)).card *
    caiFuMatchgateOccupiedTable P signature (binaryOneSupport x ∆ {port}) *
    caiFuMatchgateOccupiedTable P signature (binaryOneSupport y ∆ {port})
  have terms := sum_orderEmbOfFin difference size term
  change positions = difference.orderEmbOfFin size at ordered
  rw [← ordered] at terms
  change (∑ port ∈ difference, term port) = _
  rw [← terms, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have rank : (difference.filter (· < positions t)).card = t.val := by
    rw [ordered]
    exact card_filter_lt_orderEmbOfFin difference size t
  rw [show term (positions t) =
      (-1 : P.K) ^ (difference.filter (· < positions t)).card *
        caiFuMatchgateOccupiedTable P signature (binaryOneSupport x ∆ {positions t}) *
        caiFuMatchgateOccupiedTable P signature (binaryOneSupport y ∆ {positions t}) from rfl,
    rank, ← binaryOneSupport_toggleAt, ← binaryOneSupport_toggleAt,
    caiFuMatchgateOccupiedTable_binaryOneSupport, caiFuMatchgateOccupiedTable_binaryOneSupport, pow_succ]
  ring

/-- The matchgate identities agree with the public binary matchgate identities. -/
theorem caiFuMatchgateIdentities_iff_hasBinaryMatchgateIdentities (P : Statement.Presentation 2)
    (signature : Statement.Signature P.K 2) :
    CaiFuMatchgateIdentities (caiFuMatchgateOccupiedTable P signature) ↔
      HasBinaryMatchgateIdentities signature := by
  constructor
  · intro identity m positions monotone x y cover
    obtain ⟨size, ordered⟩ := differingPositions_orderEmbOfFin positions monotone x y cover
    exact neg_eq_zero.mp ((caiFuMatchgateIdentitySum_eq_neg_binarySum
      P signature x y positions size ordered).symm.trans (identity _ _))
  · intro identity first second
    let x := binaryWordOfSupport first
    let y := binaryWordOfSupport second
    let difference := binaryOneSupport x ∆ binaryOneSupport y
    let positions := difference.orderEmbOfFin (rfl : difference.card = difference.card)
    have cover (port : Fin signature.arity) :
        (∃ t, positions t = port) ↔ x port ≠ y port := by
      rw [← binaryOneSupport_symmDiff_mem]
      constructor
      · rintro ⟨t, rfl⟩
        exact difference.orderEmbOfFin_mem rfl t
      · intro member
        let t := (difference.orderIsoOfFin rfl).symm ⟨port, member⟩
        exact ⟨t, congrArg Subtype.val ((difference.orderIsoOfFin rfl).apply_symm_apply _)⟩
    have sum := caiFuMatchgateIdentitySum_eq_neg_binarySum P signature x y positions rfl rfl
    rw [identity difference.card positions positions.strictMono x y cover, neg_zero] at sum
    simpa only [x, y, binaryOneSupport_wordOfSupport] using sum

/-- The exact polynomial-time chart input is equivalent to
the public ordered word identities at every Boolean arity. -/
theorem caiFuMatchgateChart_iff_hasBinaryMatchgateIdentities (P : Statement.Presentation 2)
    (signature : Statement.Signature P.K 2) :
    Nonempty (OrdinaryBorderedMatchgateChart P signature) ↔
      HasBinaryMatchgateIdentities signature :=
  (caiFuMatchgateChart_iff_MGI P signature).trans
    (caiFuMatchgateIdentities_iff_hasBinaryMatchgateIdentities P signature)

end

end SymPlGH.Bridge
