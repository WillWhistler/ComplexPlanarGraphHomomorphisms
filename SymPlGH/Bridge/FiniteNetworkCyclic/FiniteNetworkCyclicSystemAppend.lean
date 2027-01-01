module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition

/-!
# Appending physical cyclic equations to a solved system

The shared numeric solver contract treats extra rows as conjunctions.
This lemma keeps their validity obligations explicit, including
malformed indices or targets. It is used for hosted readout equations
appended to an official affine coupon system.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Additive cyclic rows restrict a system to solutions satisfying each
new valid physical row. No consistency or nonemptiness is assumed. -/
theorem systemSolution_appendRows
    (modulus : ℕ) (base : SystemWord)
    (extra : List NumericRow) (labels : List ℕ) :
    SystemSolution modulus (base.1, base.2 ++ extra) labels ↔
      SystemSolution modulus base labels ∧
      ∀ row ∈ extra,
        RowValid modulus base.1 row ∧
        linearRowValue modulus labels row.1 =
          (row.2 : ZMod modulus) := by
  rw [systemSolution_iff_linearRows,
    systemSolution_iff_linearRows]
  constructor
  · rintro ⟨hvalid, hlength, hlabels, hrows⟩
    have hbaseValid : SystemValid modulus base := by
      refine ⟨hvalid.1, ?_⟩
      intro row hrow
      exact hvalid.2 row (List.mem_append.mpr (Or.inl hrow))
    refine ⟨⟨hbaseValid, hlength, hlabels, ?_⟩, ?_⟩
    · intro row hrow
      exact hrows row (List.mem_append.mpr (Or.inl hrow))
    · intro row hrow
      exact ⟨hvalid.2 row (List.mem_append.mpr (Or.inr hrow)),
        hrows row (List.mem_append.mpr (Or.inr hrow))⟩
  · rintro ⟨⟨hbaseValid, hlength, hlabels, hbaseRows⟩,
      hextra⟩
    refine ⟨⟨hbaseValid.1, ?_⟩,
      hlength, hlabels, ?_⟩
    · intro row hrow
      rcases List.mem_append.mp hrow with hrow | hrow
      · exact hbaseValid.2 row hrow
      · exact (hextra row hrow).1
    · intro row hrow
      rcases List.mem_append.mp hrow with hrow | hrow
      · exact hbaseRows row hrow
      · exact (hextra row hrow).2

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
