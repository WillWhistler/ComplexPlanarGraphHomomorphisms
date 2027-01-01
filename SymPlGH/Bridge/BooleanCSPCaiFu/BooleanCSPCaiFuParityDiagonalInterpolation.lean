module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalRatio
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Paid right diagonal interpolation from the nonaffine resource

The original right diagonal and the left equality may carry free
circles. Removing them changes the two diagonal entries by known
scalars and preserves the ratio. The circle-free chains supply
the exact homogeneous samples.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (targetZero targetOne : P.K)

abbrev targetPresentation := caiFuMarkedRightDiagonalPresentation P targetZero targetOne

/-- Any actual right projective diagonal whose ratio has infinite
multiplicative order supplies every marked right diagonal. -/
def caiFuRightDiagonalFiniteQueryOfActual
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (scale x : P.K) (scaleNonzero : scale ≠ 0) (xNonzero : x ≠ 0)
    (noPower : ∀ n : ℕ, 0 < n → x ^ n ≠ 1)
    (actualValue : ∀ u v : Fin 2, actual.sourceValue ![u,v] =
      if u = v then (if u = 0 then scale else scale * x) else 0)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0) :
    StructuredFiniteQuery
      (planeInputBitEncoding (targetPresentation P targetZero targetOne)) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget (targetPresentation P targetZero targetOne))
      (planarHolantTarget P) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let actualCircles : P.K := (2 : P.K) ^ actual.gadget.shape.circles
  let wireCircles : P.K := (2 : P.K) ^ wire.gadget.shape.circles
  have actualCirclesNonzero : actualCircles ≠ 0 := pow_ne_zero _ (by norm_num)
  have wireCirclesNonzero : wireCircles ≠ 0 := pow_ne_zero _ (by norm_num)
  let a := scale / actualCircles
  let b := (scale * x) / actualCircles
  let weight := 1 / wireCircles
  have ratio : b / a = x := by
    dsimp [a,b]
    field_simp
  refine caiFuRightDiagonalFiniteQuery P targetZero targetOne actual.withoutCircles wire.withoutCircles
    weight a b (div_ne_zero scaleNonzero actualCirclesNonzero)
    (div_ne_zero (mul_ne_zero scaleNonzero xNonzero) actualCirclesNonzero)
    (div_ne_zero one_ne_zero wireCirclesNonzero) (by rw [ratio]; exact noPower) ?_ ?_
    actual.withoutCircles_circles wire.withoutCircles_circles
  · intro u v
    have h := caiFuWithoutCircles_diagonal P actual
      (fun bit => if bit = 0 then scale else scale * x) actualValue u v
    fin_cases u <;> fin_cases v <;> simpa [a,b,actualCircles] using h
  · intro u v
    exact caiFuWithoutCircles_diagonal P wire (fun _ => 1) wireValue u v

/-- The nonaffine diagonal and left parity gates in Cai–Fu Lemma 4.1
suffice for a paid planar query family for every prescribed
right diagonal in the original number field. -/
theorem cai_fu_parity_diagonal_interpolation_finite_query
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale x : P.K) (scaleNonzero : scale ≠ 0) (xNonzero : x ≠ 0) (fourth : x ^ 4 ≠ 1)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (capValue : ∀ u v : Fin 2, cap.sourceValue ![u,v] =
      if u = v then (if u = 0 then scale else scale * x) else 0) :
    Nonempty (StructuredFiniteQuery
      (planeInputBitEncoding (targetPresentation P targetZero targetOne)) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget (targetPresentation P targetZero targetOne))
      (planarHolantTarget P)) := by
  obtain ⟨actual, s, y, sNonzero, yNonzero, noPower, value⟩ :=
    exists_caiFuActualDiagonal_noPositivePower (qbarComplexEmbedding.comp P.intoQbar)
      parity cap parityValue scale x scaleNonzero xNonzero fourth capValue
  exact ⟨caiFuRightDiagonalFiniteQueryOfActual P targetZero targetOne actual wire
    s y sNonzero yNonzero noPower value wireValue⟩

end

end SymPlGH.Bridge
