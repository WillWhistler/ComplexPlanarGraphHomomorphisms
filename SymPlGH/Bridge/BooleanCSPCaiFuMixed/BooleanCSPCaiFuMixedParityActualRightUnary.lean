module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalRightUnary

/-!
# The direct right-shore second branch of Cai–Fu Lemma 3.1

The closest opposite-parity supported pair has an actual two-point
antipodal face after zero/one pinning. Odd-pair traces reduce that face
to one right port without introducing a left parity readout vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

private theorem unaryWord_eq_single
    (bits : Fin 1 → Fin 2) : bits = ![bits 0] := by
  funext port
  fin_cases port
  rfl

private theorem finTwo_zero_or_one (state : Fin 2) :
    state = 0 ∨ state = 1 := by
  refine Fin.cases ?_ (fun rest => ?_) state
  · exact Or.inl rfl
  · fin_cases rest
    exact Or.inr rfl

/-- An actual one-port right boundary with both entries nonzero has
the same projective unary table form as its left-shore counterpart. -/
theorem caiFuActualRightUnary_projective
    (right : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (hzero : right.sourceValue ![(0 : Fin 2)] ≠ 0)
    (hone : right.sourceValue ![(1 : Fin 2)] ≠ 0) :
    CaiFuProjectiveMixedUnaryTable right.sourceValue := by
  let a := right.sourceValue ![(0 : Fin 2)]
  let w := right.sourceValue ![(1 : Fin 2)] / a
  have ha : a ≠ 0 := hzero
  have hw : w ≠ 0 := div_ne_zero hone ha
  have hproduct : right.sourceValue ![(1 : Fin 2)] =
      a * w := by
    dsimp [w]
    field_simp [ha]
  refine ⟨a, w, ha, hw, ?_⟩
  intro state
  fin_cases state
  · rfl
  · simpa using hproduct

/-- In the second branch, the equality resources give an actual right unary. -/
theorem CaiFuEQcResourcesUpTo.actualSecondBranch_rightUnary
    {arity : ℕ}
    (resources : CaiFuEQcResourcesUpTo palette arity)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (hmixed : MixedParitySupport right.sourceValue)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F) (hscalar : scalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0) :
    ∃ unary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => false),
      CaiFuProjectiveMixedUnaryTable unary.sourceValue := by
  obtain ⟨first, second, hfirst, hsecond, hodd, hminimal⟩ :=
    exists_minimal_mixedParity_pair right.sourceValue hmixed
  obtain ⟨residualArity, residual, first', second',
      _, hfirst', hsecond', hodd', hfull', hsupport'⟩ :=
    caiFuActual_closestMixedPair_antipodalFace palette
      resources.zero_pin onePin scalar hscalar hpin
      arity right first second hfirst hsecond hodd hminimal
  have harity : 1 ≤ arity := by
    cases arity with
    | zero =>
        simp [booleanHammingDistance] at hodd
    | succ _ => omega
  let gate := resources.evenParity 1 harity
  obtain ⟨unary, u, v, hu, hv, huNonzero,
      hvNonzero, huv, _⟩ :=
    caiFuActualAntipodal_toRightUnary gate
      residualArity residual first' second'
      hfirst' hsecond' hodd' hfull' hsupport'
  have hboth : unary.sourceValue ![(0 : Fin 2)] ≠ 0 ∧
      unary.sourceValue ![(1 : Fin 2)] ≠ 0 := by
    rcases finTwo_zero_or_one (u 0) with hu0 | hu1
    · rcases finTwo_zero_or_one (v 0) with hv0 | hv1
      · exact False.elim ((huv 0) (hu0.trans hv0.symm))
      · have huWord : u = ![(0 : Fin 2)] := by
          simpa only [hu0] using unaryWord_eq_single u
        have hvWord : v = ![(1 : Fin 2)] := by
          simpa only [hv1] using unaryWord_eq_single v
        exact ⟨by simpa only [huWord] using huNonzero,
          by simpa only [hvWord] using hvNonzero⟩
    · rcases finTwo_zero_or_one (v 0) with hv0 | hv1
      · have huWord : u = ![(1 : Fin 2)] := by
          simpa only [hu1] using unaryWord_eq_single u
        have hvWord : v = ![(0 : Fin 2)] := by
          simpa only [hv0] using unaryWord_eq_single v
        exact ⟨by simpa only [hvWord] using hvNonzero,
          by simpa only [huWord] using huNonzero⟩
      · exact False.elim ((huv 0) (hu1.trans hv1.symm))
  exact ⟨unary,
    caiFuActualRightUnary_projective unary hboth.1 hboth.2⟩

end SymPlGH.Bridge
