module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenCopyBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLeftSignatureSubstitution

/-!
# The even-diagonal terminal from actual EQ₄ and right parity gates

The higher even copies needed by the doubled source are actual
boundaries generated from EQ₄ and a right equality wire. Appending
a copy as a virtual row and eliminating it uses the same paid
substitution machinery as the dressed right boundary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

/-- Exact structured oracle reductions for every counting problem
with one fixed planar presentation. -/
abbrev CaiFuStructuredPlanarHard (P : Presentation 2) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P) problem.count (planarHolantTarget P))

/-- Substitute a paid planar query into every batch of the structured
hardness reduction. -/
theorem CaiFuStructuredPlanarHard.of_finite_query {P Q : Presentation 2}
    (hard : CaiFuStructuredPlanarHard Q)
    (transfer : StructuredFiniteQuery
      (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P)
      (planarHolantTarget Q) (planarHolantTarget P)) : CaiFuStructuredPlanarHard P := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize transfer [] (planarHolantTarget_polynomialOutputSize P)⟩

/-- A doubled fixed binary signature together with an actual copy gadget gives structured planar
    hardness. -/
theorem caiFuDoubledFixedBinary_of_actualCopy_structuredHard (P : Presentation 2)
    (M : Matrix (Fin 2) (Fin 2) P.K) (degree : ℕ)
    (eq : PaletteFormalBoundary P.palette (fun _ : Fin (2 * degree) => true))
    (copy : eq.sourceValue = (caiFuCopySignature (F := P.K) (2 * degree)).table)
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (scale : P.K) (nonzero : scale ≠ 0)
    (hvalue : ∀ u v : Fin 2, actual.sourceValue ![u,u,v,v] = scale * M u v)
    (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard (caiFuGWBinarySinglePresentation P M) degree) : CaiFuStructuredPlanarHard P := by
  let sig := caiFuCopySignature (F := P.K) (2 * degree)
  let extended := P.extend [sig] []
  let label : Fin extended.palette.left.length :=
    ⟨P.palette.left.length, by simp [extended, Presentation.extend, Palette.extend]⟩
  have lookup : extended.palette.left.get label = sig := by
    simp [extended, label, Presentation.extend, Palette.extend, List.get_eq_getElem, List.getElem_append_right]
  let doubled := caiFuDoubledFixedBinaryStructuredFiniteQuery extended M degree label lookup
    (actual.extend [sig] []) scale nonzero (fun u v => hvalue u v)
  let remove := caiFuLeftSignatureStructuredFiniteQuery P sig eq 1 one_ne_zero (by
    intro p
    rw [one_mul]
    exact congrFun copy p)
  let inner := remove.comp doubled
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize inner [] (planarHolantTarget_polynomialOutputSize P)⟩

/-- The nonaffine diagonal terminal of Cai–Fu Theorem 4.9, with the
larger even copies constructed from the actual EQ₄ resource. -/
theorem caiFuEvenDiagonal_of_actualCopyFour_structuredHard (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (cap wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (scale x : P.K) (scaleNonzero : scale ≠ 0)
    (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (nonzero : x ≠ 0) (fourth : x ^ 4 ≠ 1) : CaiFuStructuredPlanarHard P := by
  let M := caiFuSymmetricBinaryMatrix (1 : P.K) (x ^ 2) (x ^ 2)
  let actual := caiFuEvenDiagonalDressedEdge eqFour cap wire parity
  have value : ∀ u v : Fin 2, actual.sourceValue ![u,u,v,v] = scale ^ 3 * M u v :=
    caiFuEvenDiagonalDressedEdge_value eqFour cap wire parity eqValue parityValue wireValue scale x first last
  have outside := caiFuEvenDiagonalDressedEdge_outsideEasy x nonzero fourth
  let six := caiFuEvenCopyStep 3 eqFour wire eqFour
  have sixValue := caiFuEvenCopyStep_value 3 eqFour wire eqFour eqValue wireValue eqValue
  rcases guoWilliams_outsideEasy_select_degree_three_or_four _ _ _ outside with three | four
  · exact caiFuDoubledFixedBinary_of_actualCopy_structuredHard P M 3 six sixValue actual (scale ^ 3)
      (pow_ne_zero _ scaleNonzero) value (guoWilliamsThree_fixedDegreeHard P _ _ _ three)
  · let eight := caiFuEvenCopyStep 5 eqFour wire six
    have eightValue := caiFuEvenCopyStep_value 5 eqFour wire six eqValue wireValue sixValue
    exact caiFuDoubledFixedBinary_of_actualCopy_structuredHard P M 4 eight eightValue actual (scale ^ 3)
      (pow_ne_zero _ scaleNonzero) value (guoWilliamsFour_fixedDegreeHard P _ _ _ four)

end SymPlGH.Bridge
