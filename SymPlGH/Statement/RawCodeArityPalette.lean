module

public import SymPlGH.Statement.RawCodeRowwiseLabelPlane
public import SymPlGH.Statement.EncodingSize

/-!
# A palette for the geometry of an incidence code

Every complete bipartite incidence code can be relabeled by its row
arities. The resulting code is palette-valid over a finite synthetic
palette, while its port order and planar embedding are identical to
the original code.
-/

@[expose] public section

namespace SymPlGH.Statement

private theorem row_ports_length_le_sidePorts
    {e : ℕ} (rows : List (Row e)) (row : Row e)
    (hrow : row ∈ rows) :
    row.ports.length ≤ (sidePorts rows).length := by
  induction rows with
  | nil => simp at hrow
  | cons head tail ih =>
      rcases List.mem_cons.mp hrow with heq | htail
      · subst row
        simp [sidePorts]
      · have hbound := ih htail
        simp only [sidePorts, List.flatMap_cons,
          List.length_append] at hbound ⊢
        omega

/-- In a complete incidence code, each row degree is at most the
number of physical edges. -/
theorem RawCode.row_degree_le_edgeCount
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (∀ row ∈ code.left, row.ports.length ≤ code.edgeCount) ∧
      (∀ row ∈ code.right, row.ports.length ≤ code.edgeCount) := by
  constructor
  · intro row hrow
    calc
      row.ports.length ≤ (sidePorts code.left).length :=
        row_ports_length_le_sidePorts code.left row hrow
      _ = code.edgeCount := sidePorts_length_of_count_one
        code.left hleft
  · intro row hrow
    calc
      row.ports.length ≤ (sidePorts code.right).length :=
        row_ports_length_le_sidePorts code.right row hrow
      _ = code.edgeCount := sidePorts_length_of_count_one
        code.right hright

end SymPlGH.Statement
