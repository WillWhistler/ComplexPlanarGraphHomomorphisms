module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapNumericProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFiniteGraphCode

/-! The paid cap printer's exact local vertex and edge numbering. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.Complexity

/-- Four ordered corners followed by the main chain's internal vertices. -/
def xzzFig3MainVertexIndex (n : ℕ) :
    ((Bool × Fin 2) ⊕ XZZFig3MainInternal n) ≃ Fin (14 + 12 * n) :=
  ((Equiv.sumCongr
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 2))).trans
      finProdFinEquiv)
    (xzzFig3MainInternalIndex n)).trans finSumFinEquiv).trans
      (finCongr (by omega))

/-- The corner vertex `(side, port)` of the main block has index `2 * side + port`. -/
theorem xzzFig3MainVertexIndex_corner (n : ℕ)
    (side : Bool) (port : Fin 2) :
    (xzzFig3MainVertexIndex n (.inl (side, port))).val =
      2 * (finTwoEquiv.symm side).val + port.val := by
  change ((finSumFinEquiv : Fin 4 ⊕ Fin (10 + 12 * n) ≃
    Fin (4 + (10 + 12 * n)))
      (Sum.inl (finProdFinEquiv (finTwoEquiv.symm side, port)))).val = _
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]
  rw [finProdFinEquiv_apply_val]
  dsimp
  omega

/-- An internal vertex of the main block has index `4` plus its internal index. -/
theorem xzzFig3MainVertexIndex_internal (n : ℕ)
    (inside : XZZFig3MainInternal n) :
    (xzzFig3MainVertexIndex n (.inr inside)).val =
      4 + (xzzFig3MainInternalIndex n inside).val := by
  simp [xzzFig3MainVertexIndex]

/-- Every old block vertex shifts by two in the capped code. -/
theorem xzzFig3CapVertexIndex_old (n : ℕ)
    (vertex : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    (xzzFig3SBlockVertexIndex n (.inr (.inl vertex))).val =
      2 + (xzzFig3MainVertexIndex n vertex).val := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      rw [xzzFig3SBlockVertexIndex_corner,
        xzzFig3MainVertexIndex_corner]
      omega
  | inr inside =>
      rw [xzzFig3SBlockVertexIndex_internal,
        xzzFig3MainVertexIndex_internal]
      omega

/-- The main four-terminal graph under its deterministic local index. -/
def xzzFig3MainNumericCode (n : ℕ) : GraphCode where
  vertices := 14 + 12 * n
  edges := List.ofFn fun ordinal : Fin (19 + 18 * n) =>
    let e := (xzzFig3MainEdgeIndex n).symm ordinal
    ((xzzFig3MainVertexIndex n ((xzzFig3MainPart n).src e)).val,
      (xzzFig3MainVertexIndex n ((xzzFig3MainPart n).dst e)).val)

/-- The numeric code of the main block is valid. -/
theorem xzzFig3MainNumericCode_valid (n : ℕ) :
    (xzzFig3MainNumericCode n).Valid := by
  intro pair hpair
  obtain ⟨ordinal, rfl⟩ := List.mem_ofFn.mp hpair
  exact ⟨(xzzFig3MainVertexIndex n _).isLt,
    (xzzFig3MainVertexIndex n _).isLt⟩

end SymPlGH.Bridge
