module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenParityGrowth
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleExplicitSum

/-!
# Physical even-vacuum readout for Cai–Fu Lemma 4.8

An actual left even-parity gate is joined along all but the first
port of a right even-support tensor. A right unit equality turns its
remaining left output to the right shore. The resulting ordered binary
table is diagonal, with entries the exact first-bit fibre sums.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem caiFuEvenVacuum_sourceWeight
    (m : ℕ) (x : Fin 2) (middle : Fin m → Fin 2) :
    booleanHammingWeight
        (Fin.append ![x] (middle ∘ Fin.revPerm)) =
      x.val + booleanHammingWeight middle := by
  unfold booleanHammingWeight
  rw [Fin.sum_univ_add]
  simp [Fin.append]
  exact Equiv.sum_comp Fin.revPerm (fun i => (middle i).val)

private theorem caiFuEvenVacuum_gateWeight
    (m : ℕ) (y : Fin 2) (middle : Fin m → Fin 2) :
    booleanHammingWeight
        (Fin.append middle ![y] ∘
          Fin.cast (by omega : 1 + m = m + 1)) =
      booleanHammingWeight middle + y.val := by
  rw [caiFuHammingWeight_cast]
  unfold booleanHammingWeight
  rw [Fin.sum_univ_add]
  simp [Fin.append]

private theorem caiFuEvenVacuum_term
    (m : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (1 + m) => false))
    (hsource : ∀ bits : Fin (1 + m) → Fin 2,
      booleanHammingWeight bits % 2 ≠ 0 →
        source.sourceValue bits = 0)
    (x y : Fin 2) (middle : Fin m → Fin 2) :
    source.sourceValue
        (Fin.append ![x] (middle ∘ Fin.revPerm)) *
      (if (booleanHammingWeight middle + y.val) % 2 = 0
        then (1 : K) else 0) =
      if x = y then source.sourceValue
        (Fin.append ![x] (middle ∘ Fin.revPerm)) else 0 := by
  let w := booleanHammingWeight middle
  have hw := caiFuEvenVacuum_sourceWeight m x middle
  by_cases hxy : x = y
  · subst y
    by_cases hparity : (w + x.val) % 2 = 0
    · change (booleanHammingWeight middle + x.val) % 2 = 0 at hparity
      simp [hparity]
    · have hzero : source.sourceValue
          (Fin.append ![x] (middle ∘ Fin.revPerm)) = 0 :=
        hsource _ (by rw [hw]; omega)
      simp [hzero]
  · have hval : x.val ≠ y.val := by
      intro heq
      exact hxy (Fin.ext heq)
    by_cases hparity : (w + y.val) % 2 = 0
    · have hzero : source.sourceValue
          (Fin.append ![x] (middle ∘ Fin.revPerm)) = 0 :=
        hsource _ (by rw [hw]; omega)
      simp [hxy, hzero]
    · change (booleanHammingWeight middle + y.val) % 2 ≠ 0 at hparity
      simp [hxy, hparity]

/-- Join all but the first source port to an actual left even-parity
gate. The first source port and the last gate port survive in order. -/
noncomputable def caiFuActualEvenVacuumMixed
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (m : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (1 + m) => false)) :
    PaletteFormalBoundary palette (oppositeParallelWord 1 1) :=
  joinNegativePositiveBundle palette 1 1 m (by decide) source
    (resources.evenGate rightEq hright (1 + m) (by omega))

private theorem caiFuEvenVacuum_pairAssignment (x y : Fin 2) :
    Fin.append ![x] ![y] = ![x,y] := by
  funext i
  fin_cases i <;> rfl

/-- The mixed two-port tensor is diagonal on an even-support right
source, with exact first-bit fibre sum on the diagonal. -/
theorem caiFuActualEvenVacuumMixed_diagonal
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (m : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (1 + m) => false))
    (hsource : ∀ bits : Fin (1 + m) → Fin 2,
      booleanHammingWeight bits % 2 ≠ 0 →
        source.sourceValue bits = 0)
    (x y : Fin 2) :
    (caiFuActualEvenVacuumMixed resources rightEq hright m source).sourceValue
        ![x,y] =
      if x = y then
        ∑ tail : Fin m → Fin 2,
          source.sourceValue
            (Fin.cons x tail ∘
              Fin.cast (by omega : 1 + m = m + 1))
      else 0 := by
  unfold caiFuActualEvenVacuumMixed
  rw [← caiFuEvenVacuum_pairAssignment x y]
  rw [joinNegativePositiveBundle_explicit_sum]
  simp only [resources.evenGate_table rightEq hright (1 + m) (by omega),
    caiFuEvenParitySignature, caiFuEvenVacuum_gateWeight]
  by_cases hxy : x = y
  · subst y
    simp only
    have hterms :
        (∑ middle : Fin m → Fin 2,
          source.sourceValue
              (Fin.append ![x] (middle ∘ Fin.revPerm)) *
            (if (booleanHammingWeight middle + x.val) % 2 = 0
              then (1 : K) else 0)) =
          ∑ middle : Fin m → Fin 2,
            source.sourceValue
              (Fin.append ![x] (middle ∘ Fin.revPerm)) := by
      apply Finset.sum_congr rfl
      intro middle _
      simpa using caiFuEvenVacuum_term m source hsource x x middle
    rw [hterms]
    let reverse : (Fin m → Fin 2) ≃ (Fin m → Fin 2) := {
      toFun := fun f => f ∘ Fin.revPerm
      invFun := fun f => f ∘ Fin.revPerm
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp
    }
    apply Fintype.sum_equiv reverse
    intro middle
    change source.sourceValue
        (Fin.append ![x] (middle ∘ Fin.revPerm)) =
      source.sourceValue
        (Fin.cons x (middle ∘ Fin.revPerm) ∘
          Fin.cast (by omega : 1 + m = m + 1))
    congr 1
    simpa using Fin.append_left_eq_cons ![x]
      (middle ∘ Fin.revPerm)
  · simp only [ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro middle _
    simpa [hxy] using
      caiFuEvenVacuum_term m source hsource x y middle

theorem caiFuEvenVacuum_allRightWord :
    Fin.snoc (Fin.init (oppositeParallelWord 1 1)) false =
      (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

/-- A final actual right equality wire transfers the gate's free
left leg to the right shore, leaving the source bit first and the
parity readout second. -/
noncomputable def caiFuActualEvenVacuumRight
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (m : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (1 + m) => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  ((caiFuActualEvenVacuumMixed resources rightEq hright m source).turnLastByCap
    rightEq).relabelColour caiFuEvenVacuum_allRightWord

/-- Exact ordered all-right binary diagonal table obtained from an
actual even-support right boundary. The two diagonal entries are the
unscaled sums over source words with first bit zero and one. -/
theorem caiFuActualEvenVacuumRight_diagonal
    (resources : CaiFuActualLowParityResources palette)
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (m : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (1 + m) => false))
    (hsource : ∀ bits : Fin (1 + m) → Fin 2,
      booleanHammingWeight bits % 2 ≠ 0 →
        source.sourceValue bits = 0)
    (x y : Fin 2) :
    (caiFuActualEvenVacuumRight resources rightEq hright m source).sourceValue
        ![x,y] =
      if x = y then
        ∑ tail : Fin m → Fin 2,
          source.sourceValue
            (Fin.cons x tail ∘
              Fin.cast (by omega : 1 + m = m + 1))
      else 0 := by
  have hcap : rightEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (1 : K) else 0 := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hbits]
    exact hright _ _
  have hturn := PaletteFormalBoundary.sourceValue_turnLastByEqualityCap
    (caiFuActualEvenVacuumMixed resources rightEq hright m source)
    rightEq hcap
  have hraw := caiFuActualEvenVacuumMixed_diagonal
    resources rightEq hright m source hsource x y
  have hvalue :
      (caiFuActualEvenVacuumRight resources rightEq hright m source).sourceValue =
        (caiFuActualEvenVacuumMixed resources rightEq hright m source).sourceValue := by
    exact (PaletteFormalBoundary.sourceValue_relabelColour
      caiFuEvenVacuum_allRightWord
      ((caiFuActualEvenVacuumMixed resources rightEq hright m source).turnLastByCap
        rightEq)).trans hturn
  rw [congrFun hvalue ![x,y]]
  exact hraw

end SymPlGH.Bridge
