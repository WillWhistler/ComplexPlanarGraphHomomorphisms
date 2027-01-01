module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKernels
/-!
# Rotations by letters on strand lists

See Lemmas 12.7, 17.26 and 17.27: the dual basis serves as the basis on a reversed wire, the squared norm closes a
prefix against its mirror, and the code legs are tied only within the two copies of each prefix, leaving `z,w`
independent.

* An expression inserted in the middle of a word, beside identities, sums over the strand lists of its input word
  (`kval_comp_mid`); an expression applied to the front of a word likewise (`kval_comp_front`).
* **A rotation by a letter** moves the strand list of the first letter of a state to the end, restricted to the
  condition of the cup (`kval_rotLetterE`), when the cup of every letter pairs the reversed letter half with the dual
  half after an involution `j` of the strand coordinates, over a condition on the letter half, and its reflected copy
  is the conjugate. A rotation by a word moves the strand lists of all its letters (`kval_rotWordE`). The identity cups
  are the case of the identity map and the condition of the strand count; the pure cups over a support are the case
  of the transition inversion and the support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Insert

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ)

/-- A sum over strand lists against the indicator of one list picks that list. -/
theorem sum_ofFn_ind (m : ℕ) (v : List (Fin d)) (hv : v.length = m) (g : List (Fin d) → K) :
    ∑ z : Fin m → Fin d, (if v = List.ofFn z then (1 : K) else 0) * g (List.ofFn z) = g v := by
  have e : ∀ z : Fin m → Fin d, (if v = List.ofFn z then (1 : K) else 0) * g (List.ofFn z) =
      if List.ofFn z = v then g (List.ofFn z) else 0 := fun z => by
    by_cases h : List.ofFn z = v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h), one_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)), ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
  rw [Finset.sum_congr rfl fun z _ => e z, sum_ofFn_ite v m g, ite_eq_left_of_eq_true _ _ (eq_true hv)]

end Insert

/-! ## Rotations by letters -/

section Rotations

variable {n : ℕ} {N : ℕ} {A : Type} {inp out : A → List (Fin n)} (letter : CompiledLetter N → Fin n)
  (cup : CompiledLetter N → A) (hin : ∀ x, inp (cup x) = [])
  (hout : ∀ x, out (cup x) = [letter (CompiledLetter.dualL x), letter x])
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : K →+* K)
  (f : A → List (Fin sd) → List (Fin sd) → K) (j : Fin sd → Fin sd) (P : CompiledLetter N → List (Fin sd) → Prop)

/-- For an involution `j`, `a.map j = c.reverse` iff `a = c.reverse.map j`. -/
theorem map_eq_reverse_iff (hj : Function.Involutive j) (a c : List (Fin sd)) :
    a.map j = c.reverse ↔ a = c.reverse.map j := by
  constructor
  · intro h
    rw [← h, List.map_map]
    conv_lhs => rw [← List.map_id a]
    exact List.map_congr_left fun z _ => (hj z).symm
  · intro h
    rw [h, List.map_map]
    conv_rhs => rw [← List.map_id c.reverse]
    exact List.map_congr_left fun z _ => hj z

open Classical in
/-- The indicator of a cup pair. -/
theorem cup_pair_ind (hj : Function.Involutive j) (X c a : List (Fin sd)) (PX Pc : Prop) (hPX : X = c → (PX ↔ Pc))
    (e : K) :
    (if PX ∧ a.map j = X.reverse then (1 : K) else 0) * (e * if Pc ∧ a.map j = c.reverse then 1 else 0) =
      (if c.reverse.map j = a then (1 : K) else 0) * ((if c = X then (1 : K) else 0) * ((if Pc then 1 else 0) * e)) := by
  by_cases ha : c.reverse.map j = a
  · have ha' : a.map j = c.reverse := (map_eq_reverse_iff j hj a c).2 ha.symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    by_cases hX : c = X
    · subst hX
      have hP := hPX rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      by_cases hc : Pc
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.2 hc, ha'⟩), ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, ha'⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hc)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (hP.1 h.1)), ite_eq_right_of_eq_false _ _ (eq_false hc)]
        ring
    · have hne : ¬ a.map j = X.reverse := fun h => hX (List.reverse_injective (ha'.symm.trans h))
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.2), ite_eq_right_of_eq_false _ _ (eq_false hX)]
      ring
  · have hne : ¬ a.map j = c.reverse := fun h => ha ((map_eq_reverse_iff j hj a c).1 h).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h : Pc ∧ a.map j = c.reverse => hne h.2),
      ite_eq_right_of_eq_false _ _ (eq_false ha)]
    ring

end Rotations

end SymPlGH.Evaluation.Ordinary.TypedRecord
