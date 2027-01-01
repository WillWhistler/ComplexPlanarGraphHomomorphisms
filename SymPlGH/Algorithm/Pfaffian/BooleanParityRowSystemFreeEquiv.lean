module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeParameters

/-!
# All solutions of a Boolean row system after elimination

The Gaussian elimination theorem shows that a successful triangular
basis has exactly the solutions of the input row list. Combining that
result with free-column back substitution gives a bijection from a
fixed-length Boolean parameter row to every satisfying assignment.
The row list is required to have the declared width; this is the same
physical width certificate used by the costed solver.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

private theorem emptyBasis_wellShaped (width : ℕ) :
    boolBasisWellShaped (List.replicate width none) := by
  induction width with
  | zero => trivial
  | succ width ih =>
      change boolBasisWellShaped (none :: List.replicate width none)
      exact ih

private theorem emptyBasis_satisfied
    (width : ℕ) (values : List Bool)
    (hwidth : values.length = width) :
    boolBasisSatisfied (List.replicate width none) values := by
  induction width generalizing values with
  | zero =>
      cases values with
      | nil => trivial
      | cons bit bits => simp at hwidth
  | succ width ih =>
      cases values with
      | nil => simp at hwidth
      | cons bit bits =>
          have htail : bits.length = width := by simpa using hwidth
          exact ih bits htail

theorem boolBasisAddRows_solution_spec
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis) :
    basis.length = width ∧
      ∀ values : List Bool, values.length = width →
        (boolBasisSatisfied basis values ↔
          ∀ row ∈ rows, BoolParityRow.Satisfied row values) := by
  have hrowWidth : ∀ row ∈ rows,
      row.1.length =
        (List.replicate width (none : Option BoolParityRow)).length := by
    intro row hrow
    simpa using hwidth row hrow
  have hspec := boolBasisAddRows_spec
    (List.replicate width none) rows
    (emptyBasis_wellShaped width) hrowWidth
  rw [hresult] at hspec
  obtain ⟨hlen, _, hiff⟩ := hspec
  have hlen' : basis.length = width := by simpa using hlen
  have hiff' (values : List Bool)
      (hvalues : values.length = width) :
      boolBasisSatisfied basis values ↔
        ∀ row ∈ rows, BoolParityRow.Satisfied row values := by
    have hbase := emptyBasis_satisfied width values hvalues
    simpa [hbase] using hiff values (by simpa using hvalues)
  exact ⟨hlen', hiff'⟩

/-- A successful elimination result is a complete, multiplicity-free
parameterization of the input row system's solutions. Its forward
map is the actual back-substitution function. -/
def boolBasisAddRowsFreeEquiv
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis) :
    {free : List Bool // free.length = boolBasisFreeCount basis} ≃
      {values : List Bool //
        values.length = width ∧
          ∀ row ∈ rows, BoolParityRow.Satisfied row values} where
  toFun free :=
    ⟨boolBasisBackSubstituteFree basis free.val, by
      obtain ⟨hlen, hiff⟩ := boolBasisAddRows_solution_spec
        width rows hwidth basis hresult
      have hv :
          (boolBasisBackSubstituteFree basis free.val).length =
            width := by
        rw [boolBasisBackSubstituteFree_length, hlen]
      exact ⟨hv, (hiff _ hv).mp
        (boolBasisBackSubstituteFree_satisfied basis free.val)⟩⟩
  invFun values :=
    ⟨boolBasisFreeParameters basis values.val, by
      obtain ⟨_, hiff⟩ := boolBasisAddRows_solution_spec
        width rows hwidth basis hresult
      exact boolBasisFreeParameters_length basis values.val
        ((hiff values.val values.property.1).mpr
          values.property.2)⟩
  left_inv free := by
    apply Subtype.ext
    exact boolBasisFreeParameters_backSubstitute basis free.val
      free.property
  right_inv values := by
    apply Subtype.ext
    obtain ⟨_, hiff⟩ := boolBasisAddRows_solution_spec
      width rows hwidth basis hresult
    exact boolBasisBackSubstituteFree_extract basis values.val
      ((hiff values.val values.property.1).mpr
        values.property.2)

/-- A successful basis has exactly the declared source width. -/
theorem boolBasisAddRows_result_length
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis) :
    basis.length = width := by
  let free : {bits : List Bool //
      bits.length = boolBasisFreeCount basis} :=
    ⟨List.replicate (boolBasisFreeCount basis) false, by simp⟩
  have hlength :=
    ((boolBasisAddRowsFreeEquiv width rows hwidth basis hresult)
      free).property.1
  change (boolBasisBackSubstituteFree basis free.val).length =
    width at hlength
  simpa only [boolBasisBackSubstituteFree_length] using hlength

end SymPlGH.Algorithm.Pfaffian
