module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualParityReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTwoPinDoubleDisequality
public import SymPlGH.Bridge.Palette.PaletteUnaryRetainedPrefixSum

/-!
# Two imaginary right unaries on one left parity corolla

The same actual right unary is attached to the final two ports of
one named left parity corolla. EQc₃ leaves a left one-pin; EQc₄
leaves a left binary disequality. Both boundaries are physically
left-coloured. No right one-pin follows from this construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

def imaginaryUnaryPairValue (keep : ℕ)
    (gate : PaletteFormalBoundary palette
      (fun _ : Fin (keep + 2) => true))
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    (Fin keep → Fin 2) → K :=
  fun boundary =>
    ∑ internal : Fin 2 → Fin 2,
      (∏ j : Fin 2, unary.sourceValue ![internal j]) *
        gate.sourceValue (Fin.append boundary internal)

private theorem imaginaryUnaryPairValue_actual
    (keep : ℕ)
    (gate : PaletteFormalBoundary palette
      (fun _ : Fin (keep + 2) => true))
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    imaginaryUnaryPairValue keep gate unary ∈
      actualBoundaryValues palette keep (fun _ => true) := by
  let probes : Fin 2 → Fin 2 → K :=
    fun _ state => unary.sourceValue ![state]
  have hprobes : ∀ j : Fin 2,
      unaryBoundaryValue (probes j) ∈
        actualBoundaryValues palette 1
          ![!(fun _ : Fin (keep + 2) => true)
            (retainedSuffixPort keep 2 j)] := by
    intro j
    have heq : unaryBoundaryValue (probes j) =
        unary.sourceValue := by
      funext bits
      have hbits : bits = ![bits 0] := by
        funext i
        fin_cases i
        rfl
      rw [hbits]
      rfl
    have hword :
        (![!(fun _ : Fin (keep + 2) => true)
          (retainedSuffixPort keep 2 j)] : Fin 1 → Bool) =
          (fun _ => false) := by
      funext i
      fin_cases i
      rfl
    rw [hword, heq]
    exact unary.sourceValue_mem
  have hphysical := actualBoundaryValues_retainedPrefixSum
    palette keep 2 (fun _ : Fin (keep + 2) => true)
    gate.sourceValue probes gate.sourceValue_mem hprobes
  convert hphysical using 1
  funext boundary
  rfl

theorem imaginaryUnaryPairValue_exists
    (keep : ℕ)
    (gate : PaletteFormalBoundary palette
      (fun _ : Fin (keep + 2) => true))
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    ∃ target : PaletteFormalBoundary palette
        (fun _ : Fin keep => true),
      target.sourceValue = imaginaryUnaryPairValue keep gate unary := by
  have h := imaginaryUnaryPairValue_actual keep gate unary
  rw [← PaletteFormalBoundary.range_sourceValue] at h
  exact h

/-- The two caps are one genuine planar boundary with its original
retained prefix order. The value theorem below records every
contracted assignment. -/
noncomputable def caiFuTwoImaginaryUnaryLeftBoundary
    (keep : ℕ)
    (gate : PaletteFormalBoundary palette
      (fun _ : Fin (keep + 2) => true))
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin keep => true) :=
  Classical.choose (imaginaryUnaryPairValue_exists keep gate unary)

/-- Capping two internal ports of a gate by a unary sums the gate values against the product of the
    unary values. -/
theorem caiFuTwoImaginaryUnaryLeftBoundary_value
    (keep : ℕ)
    (gate : PaletteFormalBoundary palette
      (fun _ : Fin (keep + 2) => true))
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (boundary : Fin keep → Fin 2) :
    (caiFuTwoImaginaryUnaryLeftBoundary keep gate unary).sourceValue
        boundary =
      ∑ internal : Fin 2 → Fin 2,
        (∏ j : Fin 2, unary.sourceValue ![internal j]) *
          gate.sourceValue (Fin.append boundary internal) := by
  have h := Classical.choose_spec
    (imaginaryUnaryPairValue_exists keep gate unary)
  exact congrFun h boundary

/-- Two right unaries on the last two ports of the named left EQc₃
produce an actual one-port left boundary. -/
noncomputable def caiFuImaginaryLeftOneProbe
    (gate : CaiFuEvenParityGateResource palette 2)
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => true) :=
  caiFuTwoImaginaryUnaryLeftBoundary 1 gate.boundary unary

/-- The same two right unaries on named left EQc₄ leave two ordered
left ports. -/
noncomputable def caiFuImaginaryLeftDisequality
    (gate : CaiFuEvenParityGateResource palette 3)
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  caiFuTwoImaginaryUnaryLeftBoundary 2 gate.boundary unary

private theorem sum_fin_two_assignment
    (f : (Fin 2 → Fin 2) → K) :
    (∑ bits : Fin 2 → Fin 2, f bits) =
      ∑ u : Fin 2, ∑ v : Fin 2, f ![u,v] := by
  let e := finTwoArrowEquiv (Fin 2)
  calc
    _ = ∑ pair : Fin 2 × Fin 2, f (e.symm pair) := by
      apply Fintype.sum_equiv e
      intro bits
      simp
    _ = _ := by simp [e, Fintype.sum_prod_type]

/-- The exact left one-probe is scaled delta-one, with one scalar
2·s²·w for the physical two-unary insertion. -/
theorem caiFuImaginaryLeftOneProbe_table
    [CharZero K]
    (gate : CaiFuEvenParityGateResource palette 2)
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (s w : K) (hsquare : w ^ 2 = -1)
    (htable : ∀ state : Fin 2,
      unary.sourceValue ![state] =
        s * (if state = 0 then 1 else w))
    (x : Fin 2) :
    (caiFuImaginaryLeftOneProbe gate unary).sourceValue ![x] =
      (2 * s ^ 2 * w) * (if x = 1 then 1 else 0) := by
  unfold caiFuImaginaryLeftOneProbe
  rw [caiFuTwoImaginaryUnaryLeftBoundary_value]
  rw [sum_fin_two_assignment]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two]
  have hword (u v : Fin 2) :
      Fin.append ![x] ![u,v] = ![x,u,v] := by
    funext i
    fin_cases i <;> rfl
  simp only [hword]
  simp_rw [caiFuEqcThree_boundary_table, htable]
  fin_cases x <;> norm_num
  · calc
      s * s + s * w * (s * w) = s ^ 2 * (1 + w ^ 2) := by ring
      _ = 0 := by rw [hsquare]; ring
  · ring

/-- The named left EQc₄ table in the physical four-port order. -/
theorem caiFuEqcFour_boundary_table
    (gate : CaiFuEvenParityGateResource palette 3)
    (x y u v : Fin 2) :
    gate.boundary.sourceValue ![x,y,u,v] =
      if (x.val + y.val + u.val + v.val) % 2 = 0
        then 1 else 0 := by
  have hword :
      Fin.append ![x] (![v,u,y] ∘ Fin.revPerm) =
        ![x,y,u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [← hword, gate.boundary_table]
  fin_cases x <;> fin_cases y <;>
    fin_cases u <;> fin_cases v <;>
    simp [Core.CaiFu.booleanHammingWeight, Fin.sum_univ_succ]

/-- EQc₄ and two imaginary right unaries give an actual left
binary disequality with the same nonzero scalar 2·s²·w. -/
theorem caiFuImaginaryLeftDisequality_table
    [CharZero K]
    (gate : CaiFuEvenParityGateResource palette 3)
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (s w : K) (hsquare : w ^ 2 = -1)
    (htable : ∀ state : Fin 2,
      unary.sourceValue ![state] =
        s * (if state = 0 then 1 else w))
    (x y : Fin 2) :
    (caiFuImaginaryLeftDisequality gate unary).sourceValue ![x,y] =
      (2 * s ^ 2 * w) * (if x ≠ y then 1 else 0) := by
  unfold caiFuImaginaryLeftDisequality
  rw [caiFuTwoImaginaryUnaryLeftBoundary_value]
  rw [sum_fin_two_assignment]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two]
  have hword (u v : Fin 2) :
      Fin.append ![x,y] ![u,v] = ![x,y,u,v] := by
    funext i
    fin_cases i <;> rfl
  simp only [hword]
  simp_rw [caiFuEqcFour_boundary_table, htable]
  fin_cases x <;> fin_cases y <;> norm_num
  · calc
      s * s + s * w * (s * w) = s ^ 2 * (1 + w ^ 2) := by ring
      _ = 0 := by rw [hsquare]; ring
  · ring
  · ring
  · calc
      s * s + s * w * (s * w) = s ^ 2 * (1 + w ^ 2) := by ring
      _ = 0 := by rw [hsquare]; ring

/-- The scalar paid by either imaginary two-cap construction is
nonzero whenever the original unary has nonzero vacuum. -/
theorem caiFuImaginaryTwoCaps_scale_ne_zero
    [CharZero K] (s w : K) (hs : s ≠ 0)
    (hsquare : w ^ 2 = -1) :
    2 * s ^ 2 * w ≠ 0 := by
  have hw : w ≠ 0 := by
    intro h
    rw [h] at hsquare
    norm_num at hsquare
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) hw

/-- The left one-probe in the conditional form used by the ordered
pin reader. -/
theorem caiFuImaginaryLeftOneProbe_readOne
    [CharZero K]
    (gate : CaiFuEvenParityGateResource palette 2)
    (unary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (s w : K) (hsquare : w ^ 2 = -1)
    (htable : ∀ state : Fin 2,
      unary.sourceValue ![state] =
        s * (if state = 0 then 1 else w))
    (x : Fin 2) :
    (caiFuImaginaryLeftOneProbe gate unary).sourceValue ![x] =
      if x = 1 then 2 * s ^ 2 * w else 0 := by
  rw [caiFuImaginaryLeftOneProbe_table gate unary s w hsquare htable]
  fin_cases x <;> norm_num

end SymPlGH.Bridge
