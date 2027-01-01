module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableSemantic
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithTotalGramProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurRow
public import SymPlGH.Bridge.Presented.PresentedGroupCopySmithNumericPhasePacketProgram
public import SymPlGH.Core.Finite.FinitePrimaryMaxOrderPairing
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction

/-!
# Polarization torsion and successful fixed-root indexing

If the Smith generator lifts are annihilated by a fixed modulus,
every field polarization printed by the official phase table has
that order. A primitive root already in the fixed coefficient field
therefore makes the guarded numeric conversion succeed, with every
numeric residue interpreting to its source field value. The root can
be obtained from a nondegenerate maximal-order pairing by
`exists_same_layer_root_power_catalog`.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core

variable {d : ℕ} (P : Presentation d)

/-- Pull a polarization torsion equation back through the presented
field embedding. The row order and redundancy are inherited from
the source list, so no independence of the generators is assumed. -/
theorem Presentation.polarRows_pow_of_embedded_generators
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m : ℕ) (rows : List (List P.K))
    (generators : List L)
    (hrows : rows.map (List.map embedding) =
      generators.map fun x =>
        generators.map fun y =>
          groupCopyPolarization L phase x y)
    (hkill : ∀ generator ∈ generators,
      m • generator = 0) :
    ∀ row ∈ rows, ∀ value ∈ row,
      value ^ m = 1 := by
  intro row hrow value hvalue
  have hrowMem : row.map embedding ∈
      generators.map (fun x =>
        generators.map fun y =>
          groupCopyPolarization L phase x y) := by
    rw [← hrows]
    exact List.mem_map.mpr ⟨row, hrow, rfl⟩
  obtain ⟨x, hx, hrowEq⟩ := List.mem_map.mp hrowMem
  have hvalueMem : embedding value ∈
      generators.map fun y =>
        groupCopyPolarization L phase x y := by
    rw [hrowEq]
    exact List.mem_map.mpr ⟨value, hvalue, rfl⟩
  obtain ⟨y, hy, hvalueEq⟩ :=
    List.mem_map.mp hvalueMem
  have hpolar :
      groupCopyPolarization L phase x y ^ m = 1 := by
    rw [← hphase.polar_nsmul_left, hkill x hx]
    simp [groupCopyPolarization, hphase.at_zero,
      hphase.ne_zero y]
  apply (RingHom.injective embedding)
  rw [map_pow, map_one, ← hvalueEq]
  exact hpolar

private theorem rootPowers_list
    (m : ℕ) (root : P.K)
    (hm : 0 < m)
    (hroot : IsPrimitiveRoot root m)
    (values : List P.K)
    (hvalues : ∀ value ∈ values,
      value ^ m = 1) :
    ∃ indices : List (Fin m),
      values = indices.map fun index =>
        root ^ index.val := by
  induction values with
  | nil => exact ⟨[], rfl⟩
  | cons value rest ih =>
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      obtain ⟨index, hindex, heq⟩ :=
        hroot.eq_pow_of_pow_eq_one
          (hvalues value (by simp))
      obtain ⟨indices, hrest⟩ :=
        ih (by
          intro v hv
          exact hvalues v (by simp [hv]))
      refine ⟨⟨index, hindex⟩ :: indices, ?_⟩
      simp only [List.map_cons, ← heq, ← hrest]

variable [BEq P.K] [LawfulBEq P.K]

/-- Every physically printed field matrix whose entries have the
root order is accepted by the paid numeric converter. The result is
exactly a square of canonical natural residues. -/
theorem Presentation.quadraticPolarRootRows_accept_of_torsion
    (m : ℕ) (root : P.K)
    (hm : 0 < m)
    (hroot : IsPrimitiveRoot root m)
    (rows : List (List P.K))
    (hrows : ∀ row ∈ rows, ∀ value ∈ row,
      value ^ m = 1) :
    ∃ exponents : List (List (Fin m)),
      rows = exponents.map (fun row =>
        row.map fun index => root ^ index.val) ∧
      (quadraticAcceptPolarRootRowsProgram m).run
        ((P.quadraticPolarRootRowsProgram m root).run
          rows) =
        some (exponents.map fun row =>
          row.map Fin.val) := by
  induction rows with
  | nil =>
      refine ⟨[], rfl, ?_⟩
      exact P.quadraticPolarRootRows_accept_canonical
        m root hroot ([] : List (List (Fin m)))
  | cons row rest ih =>
      obtain ⟨indices, hrow⟩ :=
        rootPowers_list P m root hm hroot row
          (hrows row (by simp))
      obtain ⟨matrix, hrest, -⟩ :=
        ih (by
          intro r hr
          exact hrows r (by simp [hr]))
      refine ⟨indices :: matrix, ?_, ?_⟩
      · simp only [List.map_cons, ← hrow, ← hrest]
      · rw [show row :: rest =
          (indices :: matrix).map (fun r =>
            r.map fun index => root ^ index.val) by
              simp only [List.map_cons, ← hrow, ← hrest]]
        exact P.quadraticPolarRootRows_accept_canonical
          m root hroot (indices :: matrix)

/-- The official field table's semantic row equality and the
pointwise Smith annihilator equation discharge the guarded lookup
success premise. Numeric output is the canonical residue matrix. -/
theorem Presentation.quadraticPolarRootRows_accept_of_embedded_generators
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (m : ℕ) (root : P.K)
    (hm : 0 < m)
    (hroot : IsPrimitiveRoot root m)
    (rows : List (List P.K))
    (generators : List L)
    (hrows : rows.map (List.map embedding) =
      generators.map fun x =>
        generators.map fun y =>
          groupCopyPolarization L phase x y)
    (hkill : ∀ generator ∈ generators,
      m • generator = 0) :
    ∃ exponents : List (List (Fin m)),
      rows = exponents.map (fun row =>
        row.map fun index => root ^ index.val) ∧
      (quadraticAcceptPolarRootRowsProgram m).run
        ((P.quadraticPolarRootRowsProgram m root).run
          rows) =
        some (exponents.map fun row =>
          row.map Fin.val) := by
  exact P.quadraticPolarRootRows_accept_of_torsion
    m root hm hroot rows
      (P.polarRows_pow_of_embedded_generators
        phase hphase embedding m rows generators
        hrows hkill)

end SymPlGH.Statement

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
variable {G : Type*} [AddCommGroup G] [Fintype G]

end SymPlGH.Bridge
