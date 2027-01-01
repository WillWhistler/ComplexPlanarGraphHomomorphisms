module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreeZeroReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution
public import SymPlGH.Bridge.Palette.PaletteOnePortInversionTurn

/-!
# Right-shore return for the nonzero-vacuum zero-pin readout

The one-pin face and equality fan of Cai–Fu Lemma 3.9 leave a left
unary. An actual right binary equality turns it back to the right
shore, preserving both entries. This resource is stated explicitly:
the fixed bounded-copy palette does not name right EQ₂ automatically.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F]

/-- An actual right EQ₂ returns a left unary to the right shore
without changing its two ordered entries. -/
theorem caiFuLeftUnary_throughRightEquality_value
    (palette : Palette F 2)
    (left : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (rightEquality : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (state : Fin 2) :
    (turnOnePositivePort palette left rightEquality).sourceValue
        ![state] = left.sourceValue ![state] := by
  rw [turnOnePositivePort_value]
  have hword (x : Fin 2) :
      Fin.cons x ![state] = ![x, state] := by
    funext i
    fin_cases i <;> rfl
  simp only [hword, hequality]
  fin_cases state <;> simp
  all_goals
    congr 1
    funext i
    fin_cases i
    rfl

/-- The nonzero-vacuum readout has a paid original-palette right
unary query once the equality fan and right EQ₂ are actual. Its
projective ratio is exactly the selected source-entry ratio. -/
theorem caiFuActualFree_zeroFace_rightUnary_originalQuery
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2)
    (positive : 0 < booleanHammingWeight point)
    (gate : CaiFuCopyReadoutGateResource P.palette
      (booleanHammingWeight point))
    (rightEquality : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (hzero : right.sourceValue (fun _ => 0) ≠ 0)
    (hone : right.sourceValue point ≠ 0)
    (hdiff : right.sourceValue (fun _ => 0) ≠
      right.sourceValue point) :
    let w := right.sourceValue point /
      right.sourceValue (fun _ => 0)
    ∃ (unary : PaletteFormalBoundary P.palette
        (fun _ : Fin 1 => false)) (a : P.K)
      (query : StructuredFiniteQuery
        (planeInputBitEncoding
          (P.extend [] [caiFuProjectiveUnarySignature w]))
        (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P)
        (planarHolantTarget
          (P.extend [] [caiFuProjectiveUnarySignature w]))
        (planarHolantTarget P)),
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      (∀ state : Fin 2,
        unary.sourceValue ![state] =
          a * (if state = 0 then 1 else w)) ∧
      (∀ input : PlaneInput
          (P.extend [] [caiFuProjectiveUnarySignature w]),
        (query.queries input).length = 1) := by
  let w := right.sourceValue point /
    right.sourceValue (fun _ => 0)
  obtain ⟨left, scale, hscale, hreadZero, hreadOne⟩ :=
    caiFuActualFree_zeroFace_copyReadout P.palette zero_pin
      zeroScalar hzeroScalar hzeroPin arity right point
      positive gate
  let unary := turnOnePositivePort P.palette left rightEquality
  let a := right.sourceValue (fun _ => 0) * scale
  have ha : a ≠ 0 := mul_ne_zero hzero hscale
  have htable (state : Fin 2) :
      unary.sourceValue ![state] =
        a * (if state = 0 then 1 else w) := by
    rw [caiFuLeftUnary_throughRightEquality_value
      P.palette left rightEquality hequality state]
    fin_cases state
    · simpa [a] using hreadZero
    · change left.sourceValue ![(1 : Fin 2)] =
          a * (if (1 : Fin 2) = 0 then 1 else w)
      rw [hreadOne]
      dsimp [a, w]
      field_simp [hzero]
  have hwzero : w ≠ 0 := div_ne_zero hone hzero
  have hwone : w ≠ 1 := by
    intro h
    exact hdiff ((div_eq_one_iff_eq hzero).mp h).symm
  let query := caiFuScaledRightUnaryStructuredFiniteQuery
    P unary a w ha htable
  exact ⟨unary, a, query, ha, hwzero, hwone, htable,
    fun input => caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
      P unary a w ha htable input⟩

/-- A word distinct from the all-zero word has a positive number of
one ports, so its physical zero-coordinate face leaves a port. -/
theorem booleanHammingWeight_pos_of_ne_zeroWord
    {arity : ℕ} (point : Fin arity → Fin 2)
    (hne : point ≠ fun _ => 0) :
    0 < booleanHammingWeight point := by
  by_contra hnot
  have hzero : booleanHammingWeight point = 0 :=
    Nat.eq_zero_of_not_pos hnot
  apply hne
  funext port
  have hterm :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (Fin arity)))
      (f := fun i => (point i).val)
      (by simp)).mp hzero port (Finset.mem_univ port)
  exact Fin.ext hterm

/-- A fixed direct-copy palette wide enough for the source arity
contains every equality fan needed by the selected zero face. -/
def caiFuBoundedCopyReadoutGateAtEveryPoint
    (right : List (Statement.Signature F 2)) (bound arity : ℕ)
    (hbound : arity ≤ bound)
    (point : Fin arity → Fin 2) :
    CaiFuCopyReadoutGateResource
      (caiFuBoundedCopyPalette right bound)
      (booleanHammingWeight point) :=
  caiFuBoundedCopyReadoutGate right bound _
    ((booleanHammingWeight_le_arity point).trans hbound)

/-- A nonzero vacuum and two distinct nonzero table values select a
positive-weight face with a different nonzero endpoint. The full
literal one-query right-unary reduction then uses only the stated
actual zero pin, equality fan and right EQ₂. -/
theorem caiFuActualFree_distinctValues_rightUnary_originalQuery
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (gate : ∀ point : Fin arity → Fin 2,
      CaiFuCopyReadoutGateResource P.palette
        (booleanHammingWeight point))
    (rightEquality : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (hzero : right.sourceValue (fun _ => 0) ≠ 0)
    (hpair : DistinctNonzeroValueSupport right.sourceValue) :
    ∃ point : Fin arity → Fin 2,
      0 < booleanHammingWeight point ∧
      right.sourceValue point ≠ 0 ∧
      right.sourceValue point ≠ right.sourceValue (fun _ => 0) ∧
      (let w := right.sourceValue point /
          right.sourceValue (fun _ => 0)
       ∃ (unary : PaletteFormalBoundary P.palette
          (fun _ : Fin 1 => false)) (a : P.K)
        (query : StructuredFiniteQuery
          (planeInputBitEncoding
            (P.extend [] [caiFuProjectiveUnarySignature w]))
          (planeInputBitEncoding P)
          (valueBitEncoding P) (valueBitEncoding P)
          (planarHolantTarget
            (P.extend [] [caiFuProjectiveUnarySignature w]))
          (planarHolantTarget P)),
        a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧
        (∀ state : Fin 2,
          unary.sourceValue ![state] =
            a * (if state = 0 then 1 else w)) ∧
        (∀ input : PlaneInput
            (P.extend [] [caiFuProjectiveUnarySignature w]),
          (query.queries input).length = 1)) := by
  obtain ⟨first, second, hfirst, hsecond, hdistinct⟩ := hpair
  have hchoice : ∃ point : Fin arity → Fin 2,
      right.sourceValue point ≠ 0 ∧
      right.sourceValue point ≠ right.sourceValue (fun _ => 0) := by
    by_cases hfirstVacuum :
        right.sourceValue first = right.sourceValue (fun _ => 0)
    · refine ⟨second, hsecond, ?_⟩
      intro hsecondVacuum
      exact hdistinct (hfirstVacuum.trans hsecondVacuum.symm)
    · exact ⟨first, hfirst, hfirstVacuum⟩
  obtain ⟨point, hone, hdiff⟩ := hchoice
  have hpoint : point ≠ fun _ => 0 := by
    intro heq
    exact hdiff (by rw [heq])
  have hpositive := booleanHammingWeight_pos_of_ne_zeroWord point hpoint
  obtain ⟨unary, a, query, ha, hwzero, hwone,
      htable, hqueries⟩ :=
    caiFuActualFree_zeroFace_rightUnary_originalQuery
      P zero_pin zeroScalar hzeroScalar hzeroPin arity right
      point hpositive (gate point) rightEquality hequality
      hzero hone hdiff.symm
  exact ⟨point, hpositive, hone, hdiff,
    unary, a, query, ha, hwzero, hwone, htable, hqueries⟩

end SymPlGH.Bridge
