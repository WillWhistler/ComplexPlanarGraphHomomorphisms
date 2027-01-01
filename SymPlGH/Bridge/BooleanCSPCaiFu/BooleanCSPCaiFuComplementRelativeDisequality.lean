module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinValue
public import SymPlGH.Problem.Nonplanar.NonplanarSumFirst

/-!
# Relative fourth-root phase gives a binary disequality

A complement-covariant right table can have full support, so its
two-class binary readout need not have a zero diagonal. When the
relative phase between its vacuum and one other entry squares to
minus one, two copies of that binary readout in series have zero
diagonal and equal off-diagonal entries. The intermediate Boolean
state is summed exactly once; no pin is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

/-- The two-class readout has a literal complement-covariant matrix,
regardless of whether the zero word is supported. -/
theorem caiFuComplementCovariant_binaryEntries
    {arity : ℕ} (f : (Fin arity → Fin 2) → K)
    (sign : K)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2) (u v : Fin 2) :
    f (![u,v] ∘ point) =
      if u = 0 then
        if v = 0 then f (fun _ => 0) else f point
      else if v = 0 then sign * f point
      else sign * f (fun _ => 0) := by
  fin_cases u <;> fin_cases v
  · change f (![0,0] ∘ point) = f (fun _ => 0)
    have heq : (![(0 : Fin 2),0] ∘ point) = (fun _ => 0) := by
      funext port
      have hbit : point port = 0 ∨ point port = 1 := by omega
      rcases hbit with h | h <;> simp [h]
    rw [heq]
  · change f (![0,1] ∘ point) = f point
    have heq : (![0,1] ∘ point) = point := by
      funext port
      have hbit : point port = 0 ∨ point port = 1 := by omega
      rcases hbit with h | h <;> simp [h]
    rw [heq]
  · change f (![1,0] ∘ point) = sign * f point
    have heq : (![1,0] ∘ point) = (fun port => point port + 1) := by
      funext port
      have hbit : point port = 0 ∨ point port = 1 := by omega
      rcases hbit with h | h <;> simp [h]
    rw [heq, hcomplement]
  · change f (![1,1] ∘ point) = sign * f (fun _ => 0)
    have heq : (![(1 : Fin 2),1] ∘ point) = (fun _ => 1) := by
      funext port
      have hbit : point port = 0 ∨ point port = 1 := by omega
      rcases hbit with h | h <;> simp [h]
    have h := hcomplement (fun _ : Fin arity => 0)
    rw [heq]
    simpa using h

/-- Series composition uses the same orientation of the intermediate
variable in both copies. Under a relative square-minus-one phase its
diagonal cancels and its two off-diagonal entries agree exactly. -/
theorem caiFuComplementCovariant_binarySeries_disequality
    {arity : ℕ} (f : (Fin arity → Fin 2) → K)
    (sign : K) (hsign : sign ^ 2 = 1)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2)
    (hphase : f point ^ 2 = -(f (fun _ => 0)) ^ 2)
    (u v : Fin 2) :
    (∑ middle : Fin 2,
      f ((![middle,u] : Fin 2 → Fin 2) ∘ point) *
        f ((![middle,v] : Fin 2 → Fin 2) ∘ point)) =
      if u = v then 0 else
        (2 : K) * f (fun _ => 0) * f point := by
  fin_cases u <;> fin_cases v
  all_goals
    rw [Fin.sum_univ_two]
    simp [caiFuComplementCovariant_binaryEntries
      f sign hcomplement point]
    ring_nf
    simp [hsign, hphase, mul_two]

/-- Equal fourth powers and unequal squares force the relative
square-minus-one branch used by the series construction. -/
theorem caiFuRelativeFourthPower_square_negative
    (a b : K) (hfourth : b ^ 4 = a ^ 4)
    (hsquare : b ^ 2 ≠ a ^ 2) :
    b ^ 2 = -(a ^ 2) := by
  have hproduct : (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) = 0 := by
    calc
      _ = b ^ 4 - a ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr hfourth
  rcases mul_eq_zero.mp hproduct with hequal | hnegative
  · exact False.elim (hsquare (sub_eq_zero.mp hequal))
  · exact add_eq_zero_iff_eq_neg.mp hnegative

/-- The off-diagonal scalar is nonzero when the vacuum and selected
entry are nonzero in a characteristic different from two. -/
theorem caiFuRelativeDisequality_scale_ne_zero
    (a b : K) (htwo : (2 : K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 : K) * a * b ≠ 0 :=
  mul_ne_zero (mul_ne_zero htwo ha) hb

/-- The series construction belongs to the exact nonplanar closure:
first identify ports by the selected word, then use two copies and
sum their shared Boolean coordinate. -/
theorem caiFuComplementCovariant_binarySeries_realizable
    {arity : ℕ} (L : WeightedLanguage K 2)
    (f : (Fin arity → Fin 2) → K)
    (hreal : NonplanarRealizable L arity f)
    (sign : K) (hsign : sign ^ 2 = 1)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2)
    (hphase : f point ^ 2 = -(f (fun _ => 0)) ^ 2) :
    NonplanarRealizable L 2
      (fun bits => if bits 0 = bits 1 then 0 else
        (2 : K) * f (fun _ => 0) * f point) := by
  let binary : (Fin 2 → Fin 2) → K := fun bits => f (bits ∘ point)
  have hb : NonplanarRealizable L 2 binary := hreal.reindex point
  let first : Fin 2 → Fin 3 := ![0,1]
  let second : Fin 2 → Fin 3 := ![0,2]
  have hpair : NonplanarRealizable L 3
      (fun bits => binary (bits ∘ first) * binary (bits ∘ second)) :=
    (hb.reindex first).mul (hb.reindex second)
  have hsum := hpair.sum_first L
  convert hsum using 1
  funext bits
  change (if bits 0 = bits 1 then 0 else
      (2 : K) * f (fun _ => 0) * f point) =
    ∑ middle : Fin 2,
      binary (Fin.cons middle bits ∘ first) *
        binary (Fin.cons middle bits ∘ second)
  symm
  calc
    _ = ∑ middle : Fin 2,
        f ((![middle,bits 0] : Fin 2 → Fin 2) ∘ point) *
          f ((![middle,bits 1] : Fin 2 → Fin 2) ∘ point) := by
      apply Finset.sum_congr rfl
      intro middle _
      have hfirst : Fin.cons middle bits ∘ first = ![middle,bits 0] := by
        funext port
        fin_cases port <;> rfl
      have hsecond : Fin.cons middle bits ∘ second = ![middle,bits 1] := by
        funext port
        fin_cases port <;> rfl
      simp only [binary, hfirst, hsecond]
    _ = _ := caiFuComplementCovariant_binarySeries_disequality
      f sign hsign hcomplement point hphase (bits 0) (bits 1)

end SymPlGH.Bridge
