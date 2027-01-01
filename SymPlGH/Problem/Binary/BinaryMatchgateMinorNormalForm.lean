module

public import SymPlGH.Problem.Binary.BinaryMatchgateLastSpike

/-!
# Symmetric parity-minor normal form

Vanishing adjacent minors on the occupied parity sequence imply one
of the four explicit symmetric matchgate tables in CFGW Proposition
2.10. This theorem is algebraic: applying it to an actual matchgate
chart requires the chart-to-minor Pfaffian identity.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Problem.Holographic

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

/-- The parity and adjacent-minor equations imply the four displayed
normal forms for every positive-arity symmetric Boolean signature. -/
theorem HasBinaryMatchgateAdjacentMinors.isFourForm
    (g : Statement.Signature K 2) (hn : 0 < g.arity)
    (h : HasBinaryMatchgateAdjacentMinors g) :
    IsBinaryMatchgateFourForm g := by
  obtain ⟨p, hgeom | hlast⟩ :=
    h.table_geometric_or_last g hn
  · obtain ⟨c, r, htable⟩ := hgeom
    have hp : p = 0 ∨ p = 1 := by
      have hall : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
        rw [Fin.forall_fin_two]
        constructor <;> simp
      exact hall p
    rcases hp with rfl | rfl
    · obtain ⟨q, scale, heq⟩ :=
        binary_evenGeometric_eq_pairedPower g c r
          (by simpa using htable)
      exact Or.inl ⟨1, q, scale, 1, Or.inl rfl, heq⟩
    · by_cases hr : r = 0
      · exact Or.inr (Or.inl ⟨c,
          binary_oddGeometric_zero_eq_exactOne g c
            (by simpa [hr] using htable)⟩)
      · obtain ⟨q, scale, heq⟩ :=
          binary_oddGeometric_nonzero_eq_pairedPower g c r hr
            (by simpa using htable)
        exact Or.inl ⟨1, q, scale, -1, Or.inr rfl, heq⟩
  · obtain ⟨c, htable⟩ := hlast
    have hpbound : p.val < 2 := p.isLt
    have hlastWeight :
        p.val + 2 * ((g.arity - p.val) / 2) = g.arity ∨
        p.val + 2 * ((g.arity - p.val) / 2) = g.arity - 1 := by
      omega
    rcases hlastWeight with hfull | halmost
    · have heq : g.table =
          (binaryPairedPowerSignature
            0 1 (c / 2) ((-1 : K) ^ g.arity) g.arity).table := by
        apply binary_lastWeight_eq_pairedPower g c
        intro x
        simpa [hfull] using htable x
      exact Or.inl ⟨0, 1, c / 2, (-1 : K) ^ g.arity,
        binary_lastWeight_sign_admissible g.arity, heq⟩
    · exact Or.inr (Or.inr ⟨c, by
        funext x
        rw [htable x, binaryAllButOneSignature_weight
          g.arity hn x]
        simp [halmost]
        ⟩)

/-- The first-order recurrence of Cai–Gorenstein Theorem 9 gives the
four CFGW symmetric matchgate normal forms. -/
theorem HasBinaryMatchgateFirstOrder.isFourForm
    (g : Statement.Signature K 2) (hn : 0 < g.arity)
    (h : HasBinaryMatchgateFirstOrder g) :
    IsBinaryMatchgateFourForm g :=
  (binaryMatchgate_firstOrder_iff_adjacentMinors g).mp h
    |>.isFourForm g hn

end SymPlGH.GHStatement
