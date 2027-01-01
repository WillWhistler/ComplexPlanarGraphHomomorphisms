module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductLabels
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition
/-!
# Exact common-modulus rows for physical label pins

A fixed-product presentation represents each edge label by one scaled
coordinate per cyclic factor. A pin to one physical label is equivalent
to a sparse equation for each factor. The equivalence includes a zero
factor product and common modulus one. Source-paid conversion from the
non-affine wire-pin printer is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open FiniteNetworkCyclicSmith
namespace FixedAffineProductPresentation
variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The edge-major encoding is indexed by the standard product
equivalence on the flattened wire-factor dimension. -/
theorem encodeLabelWord_typed_flat {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d) :
    C.encodeLabelWord basis
      (List.ofFn fun edge => (assignment edge).val) =
      List.ofFn (fun k : Fin (edgeCount * C.factorCount) =>
        C.encodedCoordinate (basis (assignment (finProdFinEquiv.symm k).1))
          (finProdFinEquiv.symm k).2) := by
  rw [C.encodeLabelWord_typed]
  let f : Fin (edgeCount * C.factorCount) → ℕ := fun k =>
    C.encodedCoordinate (basis (assignment (finProdFinEquiv.symm k).1))
      (finProdFinEquiv.symm k).2
  change (List.ofFn fun edge : Fin edgeCount =>
    C.stateRow (basis (assignment edge))).flatten = List.ofFn f
  rw [List.ofFn_mul f]
  congr 1
  apply List.ofFn_inj.mpr
  funext edge
  simp only [stateRow]
  apply List.ofFn_inj.mpr
  funext factor
  have hk : (⟨edge.val * C.factorCount + factor.val, by
      calc
        edge.val * C.factorCount + factor.val <
            edge.val * C.factorCount + C.factorCount :=
          Nat.add_lt_add_left factor.isLt _
        _ = (edge.val + 1) * C.factorCount := by ring
        _ ≤ edgeCount * C.factorCount :=
          Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr edge.isLt)⟩ :
          Fin (edgeCount * C.factorCount)) = finProdFinEquiv (edge, factor) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val]
    simp only [Nat.mul_comm, Nat.add_comm]
  change C.encodedCoordinate (basis (assignment edge)) factor =
    f ⟨edge.val * C.factorCount + factor.val, by
      exact C.variableIndex_lt edgeCount edge factor⟩
  rw [hk]
  simp only [f, Equiv.symm_apply_apply]

/-- Reading one flattened wire-factor coordinate returns the
corresponding physical state coordinate. -/
theorem encodeLabelWord_typed_getD {d edgeCount : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d)
    (edge : Fin edgeCount) (factor : Fin C.factorCount) :
    (C.encodeLabelWord basis
      (List.ofFn fun e => (assignment e).val))[C.variableIndex edge.val factor.val]?.getD 0 =
        C.encodedCoordinate (basis (assignment edge)) factor := by
  rw [C.encodeLabelWord_typed_flat basis assignment]
  have hidx : C.variableIndex edge.val factor.val =
      (finProdFinEquiv (edge, factor)).val := by
    simp only [variableIndex, finProdFinEquiv_apply_val]
    simp [Nat.add_comm, Nat.mul_comm]
  rw [hidx]
  simp only [List.getElem?_ofFn]
  simp only [Fin.isLt, ↓reduceDIte, Option.getD_some]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- One source edge-label pin, expressed in one product factor. -/
def pinFactorRow {d edgeCount : ℕ} (basis : Fin d ≃ G)
    (edge : Fin edgeCount) (label : Fin d)
    (factor : Fin C.factorCount) : NumericRow :=
  ([(C.variableIndex edge.val factor.val, 1 % C.commonModulus)],
    C.encodedCoordinate (basis label) factor)

/-- Sparse common-modulus rows for a list of typed physical pins. -/
def pinRows {d edgeCount : ℕ} (basis : Fin d ≃ G)
    (pins : List (Fin edgeCount × Fin d)) : List NumericRow :=
  (pins.map fun pin => List.ofFn fun factor : Fin C.factorCount =>
    C.pinFactorRow basis pin.1 pin.2 factor).flatten

end FixedAffineProductPresentation
end SymPlGH.Bridge
