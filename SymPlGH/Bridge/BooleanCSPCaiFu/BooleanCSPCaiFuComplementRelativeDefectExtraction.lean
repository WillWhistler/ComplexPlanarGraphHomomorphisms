module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativeMinor

/-!
# Extracting a relative Boolean first-difference defect

A full-support table with vacuum value nonzero factors as unary ratios
if every first difference is independent of the other coordinates.
The contrapositive prints an explicit pivot and a mask, exactly the
physical three-port minor input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open scoped Classical BigOperators

/-- Boolean word with one precisely on a selected finite set. -/
def caiFuRelativeSetWord {arity : ℕ} (selected : Finset (Fin arity)) :
    Fin arity → Fin 2 :=
  fun port => if port ∈ selected then 1 else 0

/-- The word of the empty set is zero. -/
@[simp] theorem caiFuRelativeSetWord_empty {arity : ℕ} :
    caiFuRelativeSetWord (∅ : Finset (Fin arity)) = fun _ => 0 := by
  funext port
  simp [caiFuRelativeSetWord]

/-- Inserting a pivot into a set sets the word to one at the pivot. -/
theorem caiFuRelativeSetWord_insert {arity : ℕ}
    (selected : Finset (Fin arity)) (pivot : Fin arity)
    (_hpivot : pivot ∉ selected) :
    caiFuRelativeSetWord (insert pivot selected) =
      fun port => if port = pivot then 1 else caiFuRelativeSetWord selected port := by
  funext port
  by_cases h : port = pivot
  · subst port
    simp [caiFuRelativeSetWord]
  · simp [caiFuRelativeSetWord, h]

/-- The word of the support of a word is the word itself. -/
theorem caiFuRelativeSetWord_support {arity : ℕ}
    (word : Fin arity → Fin 2) :
    caiFuRelativeSetWord
      (Finset.univ.filter (fun port => word port = 1)) = word := by
  funext port
  have hbit : word port = 0 ∨ word port = 1 := by omega
  rcases hbit with h | h <;>
    simp [caiFuRelativeSetWord, h]

/-- If every relative first derivative vanishes, the table factors
as its vacuum times one unary ratio per selected bit. -/
theorem caiFuRelativeNoDefect_factor
    {K : Type} [Field K] {arity : ℕ}
    (f : (Fin arity → Fin 2) → K)
    (hzero : f (fun _ => 0) ≠ 0)
    (hnodefect : ∀ (pivot : Fin arity) (mask : Fin arity → Fin 2),
      mask pivot = 0 →
      f (fun _ => 0) *
          f (fun port => if port = pivot then 1 else mask port) =
        f mask * f (fun port => if port = pivot then 1 else 0))
    (word : Fin arity → Fin 2) :
    f word = f (fun _ => 0) *
      ∏ port ∈ Finset.univ.filter (fun port => word port = 1),
        f (fun site => if site = port then 1 else 0) / f (fun _ => 0) := by
  classical
  have hset (selected : Finset (Fin arity)) :
      f (caiFuRelativeSetWord selected) = f (fun _ => 0) *
        ∏ port ∈ selected,
          f (fun site => if site = port then 1 else 0) / f (fun _ => 0) := by
    induction selected using Finset.induction_on with
    | empty => simp
    | @insert pivot selected hpivot ih =>
        have hmask : caiFuRelativeSetWord selected pivot = 0 := by
          simp [caiFuRelativeSetWord, hpivot]
        have hlaw := hnodefect pivot (caiFuRelativeSetWord selected) hmask
        rw [← caiFuRelativeSetWord_insert selected pivot hpivot] at hlaw
        rw [Finset.prod_insert hpivot]
        calc
          f (caiFuRelativeSetWord (insert pivot selected)) =
              f (caiFuRelativeSetWord selected) *
                f (fun port => if port = pivot then 1 else 0) /
                  f (fun _ => 0) := by
            apply (eq_div_iff hzero).2
            simpa [mul_comm] using hlaw
          _ = f (fun _ => 0) *
              (f (fun site => if site = pivot then 1 else 0) /
                f (fun _ => 0) *
                ∏ port ∈ selected,
                  f (fun site => if site = port then 1 else 0) /
                    f (fun _ => 0)) := by
              rw [ih]
              field_simp
  simpa only [caiFuRelativeSetWord_support word] using
    hset (Finset.univ.filter (fun port => word port = 1))

/-- Under the uniform-square phase law, every unary ratio in the
factorization is a literal sign. -/
theorem caiFuRelativeUnaryRatio_sign
    {K : Type} [Field K] {arity : ℕ}
    (f : (Fin arity → Fin 2) → K)
    (hzero : f (fun _ => 0) ≠ 0)
    (hsquares : ∀ word : Fin arity → Fin 2,
      f word ^ 2 = f (fun _ => 0) ^ 2)
    (port : Fin arity) :
    f (fun site => if site = port then 1 else 0) /
        f (fun _ => 0) = 1 ∨
      f (fun site => if site = port then 1 else 0) /
        f (fun _ => 0) = -1 := by
  apply sq_eq_one_iff.mp
  rw [div_pow, hsquares]
  exact div_self (pow_ne_zero _ hzero)

/-- With uniform squares, a no-defect table has an explicit linear
Boolean sign phase. The selected port set consists exactly of the
negative unary ratios. -/
theorem caiFuRelativeNoDefect_signFormula
    {K : Type} [Field K] {arity : ℕ}
    (f : (Fin arity → Fin 2) → K)
    (hzero : f (fun _ => 0) ≠ 0)
    (hsquares : ∀ word : Fin arity → Fin 2,
      f word ^ 2 = f (fun _ => 0) ^ 2)
    (hnodefect : ∀ (pivot : Fin arity) (mask : Fin arity → Fin 2),
      mask pivot = 0 →
      f (fun _ => 0) *
          f (fun port => if port = pivot then 1 else mask port) =
        f mask * f (fun port => if port = pivot then 1 else 0)) :
    ∃ negativePorts : Finset (Fin arity),
      ∀ word : Fin arity → Fin 2,
      f word = f (fun _ => 0) *
        (-1 : K) ^
          ((Finset.univ.filter (fun port => word port = 1)).filter
            (fun port => port ∈ negativePorts)).card := by
  classical
  let ratio : Fin arity → K := fun port =>
    f (fun site => if site = port then 1 else 0) / f (fun _ => 0)
  let negativePorts := Finset.univ.filter (fun port => ratio port = -1)
  have hratio (port : Fin arity) :
      ratio port = 1 ∨ ratio port = -1 :=
    caiFuRelativeUnaryRatio_sign f hzero hsquares port
  have hprod (selected : Finset (Fin arity)) :
      (∏ port ∈ selected, ratio port) =
        (-1 : K) ^ (selected.filter (fun port => port ∈ negativePorts)).card := by
    induction selected using Finset.induction_on with
    | empty => simp
    | @insert port selected hnot ih =>
        by_cases hneg : ratio port = -1
        · have hmem : port ∈ negativePorts := by
            simp [negativePorts, hneg]
          have hfilter :
              (insert port selected).filter (fun site => site ∈ negativePorts) =
                insert port (selected.filter (fun site => site ∈ negativePorts)) := by
            simp [Finset.filter_insert, hmem]
          have hnotFilter :
              port ∉ selected.filter (fun site => site ∈ negativePorts) := by
            simp [hnot]
          rw [Finset.prod_insert hnot, ih, hneg, hfilter,
            Finset.card_insert_of_notMem hnotFilter, pow_succ]
          ring
        · have hpos : ratio port = 1 := (hratio port).resolve_right hneg
          have hmem : port ∉ negativePorts := by
            simp [negativePorts, hneg]
          have hfilter :
              (insert port selected).filter (fun site => site ∈ negativePorts) =
                selected.filter (fun site => site ∈ negativePorts) := by
            simp [Finset.filter_insert, hmem]
          rw [Finset.prod_insert hnot, ih, hpos, hfilter]
          simp
  refine ⟨negativePorts, ?_⟩
  intro word
  rw [caiFuRelativeNoDefect_factor f hzero hnodefect word]
  exact congrArg (fun value : K => f (fun _ => 0) * value)
    (hprod (Finset.univ.filter (fun port => word port = 1)))

/-- Failure of every unary sign representation gives the physical
derivative defect required by `caiFuComplementInvariant_derivativeDefect_paid`.
This statement keeps the affine-class exclusion at its exact source
boundary. -/
theorem caiFuRelativeDefect_of_not_signFormula
    {K : Type} [Field K] {arity : ℕ}
    (f : (Fin arity → Fin 2) → K)
    (hzero : f (fun _ => 0) ≠ 0)
    (hsquares : ∀ word : Fin arity → Fin 2,
      f word ^ 2 = f (fun _ => 0) ^ 2)
    (hnotSign : ∀ negativePorts : Finset (Fin arity),
      ∃ word : Fin arity → Fin 2,
        f word ≠ f (fun _ => 0) *
          (-1 : K) ^
            ((Finset.univ.filter (fun port => word port = 1)).filter
              (fun port => port ∈ negativePorts)).card) :
    ∃ (pivot : Fin arity) (mask : Fin arity → Fin 2),
      mask pivot = 0 ∧
      f (fun _ => 0) *
          f (fun port => if port = pivot then 1 else mask port) ≠
        f mask * f (fun port => if port = pivot then 1 else 0) := by
  classical
  by_contra hnone
  have hnodefect : ∀ (pivot : Fin arity) (mask : Fin arity → Fin 2),
      mask pivot = 0 →
      f (fun _ => 0) *
          f (fun port => if port = pivot then 1 else mask port) =
        f mask * f (fun port => if port = pivot then 1 else 0) := by
    intro pivot mask hmask
    by_contra hne
    exact hnone ⟨pivot, mask, hmask, hne⟩
  obtain ⟨negativePorts, hsign⟩ :=
    caiFuRelativeNoDefect_signFormula f hzero hsquares hnodefect
  obtain ⟨word, hbad⟩ := hnotSign negativePorts
  exact hbad (hsign word)

end SymPlGH.Bridge
