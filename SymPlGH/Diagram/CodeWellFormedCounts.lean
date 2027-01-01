module

public import SymPlGH.Diagram.Code

/-!
# Table counts of well-formed numeric shapes

Every ordered vertex port occupies a distinct flag. This elementary
incidence bound lets output-size proofs use flag counts without tracking
dependent port tables through every code operation.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The map from all vertex ports to flags is injective in a well-formed
shape, even when vertices have different arities. -/
theorem portFlag_sigma_injective
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    Function.Injective
      (fun position : Σ vertex : Fin code.vertexCount,
          Fin (code.arity vertex) =>
        code.portFlag position.1 position.2) := by
  rintro ⟨first_vertex, firstPort⟩
    ⟨second_vertex, secondPort⟩ heq
  have hvertex : first_vertex = second_vertex := by
    have hattach := congrArg code.attach heq
    rw [hwellFormed.attach_portFlag,
      hwellFormed.attach_portFlag] at hattach
    exact Sum.inl.inj hattach
  subst second_vertex
  have hport := hwellFormed.portFlag_injective first_vertex heq
  cases hport
  rfl

/-- The canonical map from a vertex port or boundary position to its flag. -/
def positionFlag (code : ShapeCode) :
    (Σ vertex : Fin code.vertexCount, Fin (code.arity vertex)) ⊕
      Fin code.boundaryCount → Fin code.flag_count
  | Sum.inl position => code.portFlag position.1 position.2
  | Sum.inr boundary => code.boundaryFlag boundary

/-- The port/boundary incidence map is a bijection exactly when the shape
tables satisfy their well-formedness invariant. -/
theorem positionFlag_bijective
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    Function.Bijective code.positionFlag := by
  constructor
  · intro first second heq
    cases first with
    | inl first =>
        cases second with
        | inl second =>
            exact congrArg Sum.inl
              (portFlag_sigma_injective code hwellFormed heq)
        | inr second =>
            have hattach := congrArg code.attach heq
            rw [positionFlag, positionFlag,
              hwellFormed.attach_portFlag,
              hwellFormed.attach_boundaryFlag] at hattach
            exact (Sum.inl_ne_inr hattach).elim
    | inr first =>
        cases second with
        | inl second =>
            have hattach := congrArg code.attach heq
            rw [positionFlag, positionFlag,
              hwellFormed.attach_boundaryFlag,
              hwellFormed.attach_portFlag] at hattach
            exact (Sum.inr_ne_inl hattach).elim
        | inr second =>
            have hattach := congrArg code.attach heq
            rw [positionFlag, positionFlag,
              hwellFormed.attach_boundaryFlag,
              hwellFormed.attach_boundaryFlag] at hattach
            exact congrArg Sum.inr (Sum.inr.inj hattach)
  · intro flag
    cases hattach : code.attach flag with
    | inl vertex =>
        obtain ⟨port, hport⟩ :=
          hwellFormed.portFlag_complete vertex flag hattach
        exact ⟨Sum.inl ⟨vertex, port⟩, hport⟩
    | inr boundary =>
        have hboundary :=
          hwellFormed.boundaryFlag_complete boundary flag hattach
        exact ⟨Sum.inr boundary, hboundary.symm⟩

/-- Every flag occurs exactly once as either a vertex port or a boundary
position. -/
theorem portCount_add_boundaryCount_eq_flagCount
    (code : ShapeCode) (hwellFormed : code.WellFormed) :
    code.portCount + code.boundaryCount = code.flag_count := by
  have hcard := Fintype.card_congr
    (Equiv.ofBijective code.positionFlag
      (positionFlag_bijective code hwellFormed))
  simpa only [portCount, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin] using hcard

end SymPlGH.Diagram.ShapeCode
