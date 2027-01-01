module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseAtProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseStrictEventSum
public import SymPlGH.Core.Boolean.BooleanModFourSelectedPortExpansion
public import Mathlib.Algebra.Module.Pi

/-!
# Exact phase represented by a physical full-phase packet

For a packet whose matrix and unary tags represent a mod-four
quadratic phase on the canonical Boolean coordinate basis, the
source-paid phase-at-word program computes that phase exactly. The
strict-pair terms count each ordered pair once.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) representedPhaseFieldGroup : AddCommGroup (ZMod 2) :=
  (inferInstance : Field (ZMod 2)).toDivisionRing.toRing.toAddCommGroup
local instance (priority := high) representedPhasePiAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  Pi.addCommMonoid
local instance (priority := high) representedPhasePiModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

private theorem represented_selected_unary
    {n : ℕ}
    {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C)
    (phases : Fin n → Fin 4)
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (bits : Fin n → Bool) :
    (∑ p ∈ Finset.range n,
      Q (selectedPortVector bits p)) =
    ∑ i : Fin n,
      if bits i then ((phases i).val : ZMod 4) else 0 := by
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [selectedPortVector_phase, ← hphases i]

private theorem represented_selected_pairs
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (matrix : Fin n → Fin n → Bool)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (bits : Fin n → Bool) :
    (∑ pair ∈
        (Finset.univ.filter
          (fun pair : Fin n × Fin n => pair.1 < pair.2)),
        if bits pair.1 && bits pair.2 && matrix pair.1 pair.2
        then (2 : ZMod 4) else 0) =
      ∑ q ∈ Finset.range n,
        ∑ p ∈ Finset.range q,
          evenLift
            (C (selectedPortVector bits p)
              (selectedPortVector bits q)) := by
  rw [← affine_strict_pair_fin_sum
    (n := n) (fun p q =>
      evenLift (C (selectedPortVector bits p)
        (selectedPortVector bits q)))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  by_cases hlt : first < second
  · have hltVal : first.val < second.val := hlt
    simp only [hlt, hltVal, ite_true]
    rw [selectedPortVector_polar]
    rw [← hmatrix first second]
    cases bits first <;> cases bits second <;>
      cases matrix first second <;> decide
  · have hnotVal : ¬ first.val < second.val := hlt
    simp [hlt, hnotVal]

/-- The physical evaluator computes the represented mod-four
quadratic phase on every canonical Boolean assignment. -/
theorem booleanFullPhaseAtProgram_represented
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (Q : BooleanModFourQuadratic C)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (bits : Fin n → Bool) :
    ((booleanFullPhaseAtProgram.run
      ((booleanMatrixOfFn matrix, List.ofFn phases),
        List.ofFn bits)).val : ZMod 4) =
      Q (fun i => if bits i then 1 else 0) := by
  rw [booleanFullPhaseAtProgram_ofFn]
  rw [Q.selected_port_expansion bits]
  rw [represented_selected_unary Q phases hphases bits,
    ← represented_selected_pairs C matrix hmatrix bits]

/-- The represented phase theorem for a physically framed Boolean
word of the correct width. -/
theorem booleanFullPhaseAtProgram_represented_list
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (Q : BooleanModFourQuadratic C)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (bits : List Bool)
    (hbits : bits.length = n) :
    ((booleanFullPhaseAtProgram.run
      ((booleanMatrixOfFn matrix, List.ofFn phases), bits)).val :
        ZMod 4) =
      Q (fun i => if bits[i.val]?.getD false then 1 else 0) := by
  let selected : Fin n → Bool := fun i => bits[i.val]?.getD false
  have hlist : List.ofFn selected = bits := by
    apply List.ext_getElem
    · simpa [selected] using hbits.symm
    · intro index hleft hright
      simp [selected, List.getElem?_eq_getElem hright]
  have h := booleanFullPhaseAtProgram_represented
    C Q matrix phases hmatrix hphases selected
  rw [hlist] at h
  exact h

end SymPlGH.Bridge
