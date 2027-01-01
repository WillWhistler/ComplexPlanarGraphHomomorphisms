module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeOrDiscreteExtraction

/-!
# Extracting an outside assignment from pair-support failure

When the first factor has an antipodal two-point anchor, its two
nonzero assignments fix any shared support pair. Failure of shared
pair support therefore supplies a nonzero assignment of the second
factor outside that pair, with one matching and one differing port.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Pair-support failure against an antipodal anchored first factor
provides the outside assignment and the two physical witness ports
used by Cai–Fu's whole-versus-singletons deletion case. -/
theorem caiFuPairSupport_failure_extractOutside
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hanchor : CaiFuAntipodalTwoPointAnchor first)
    (hfailure : ¬ CaiFuPairSupport first second) :
    ∃ alpha antipode outside : Port → Fin 2,
      (∀ port, alpha port ≠ antipode port) ∧
      (∀ bits, first bits ≠ 0 →
        bits = alpha ∨ bits = antipode) ∧
      second outside ≠ 0 ∧
      ∃ same different : Port,
        same ≠ different ∧
        alpha same = outside same ∧
        alpha different ≠ outside different := by
  classical
  obtain ⟨alpha, antipode, hantipodal, _, _, _,
    hsupport⟩ := hanchor
  have houtside : ∃ outside : Port → Fin 2,
      second outside ≠ 0 ∧
      outside ≠ alpha ∧ outside ≠ antipode := by
    by_contra hnone
    apply hfailure
    refine ⟨alpha, antipode, hsupport, ?_⟩
    intro bits hvalue
    by_cases halpha : bits = alpha
    · exact Or.inl halpha
    by_cases hantipode : bits = antipode
    · exact Or.inr hantipode
    exact False.elim (hnone
      ⟨bits, hvalue, halpha, hantipode⟩)
  obtain ⟨outside, hvalue, hnotAlpha,
    hnotAntipode⟩ := houtside
  obtain ⟨same, different, hdistinct,
    hsame, hdifferent⟩ :=
    caiFuOutsideAntipodalPair_witnessPorts
      alpha antipode outside hantipodal
      hnotAlpha hnotAntipode
  exact ⟨alpha, antipode, outside,
    hantipodal, hsupport, hvalue,
    same, different, hdistinct, hsame, hdifferent⟩

end SymPlGH.Bridge
