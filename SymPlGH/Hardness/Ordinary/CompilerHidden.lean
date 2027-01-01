module

public import SymPlGH.Hardness.Ordinary.CompilerClass
public import SymPlGH.Hardness.Ordinary.MomentNetworks

/-!
# The hidden sums of the separated chart (Lemma 38.1)

Lemmas 38.1 and 35.5
(the hidden law).

The group law `j *_i k` on outer labels is a commutative monoid with
identity `i` (`outerMonoid`), every row of `U_i` is a character of it
(`u_outerProd`), the columns of `U_i` are orthogonal
(`sum_U_eq`: `Σ_a U_i(a, g) = h [g = i]`), and the hidden sum at a vertex is
`Σ_a Π_t U_i(a, c_t) = h [Π_t c_t = i]` (`hidden_sum`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The group law `*_i` with identity `i`. -/
@[reducible] def outerMonoid (i : Fin C.h) : CommMonoid (Fin C.h) where
  mul := C.mul i
  one := i
  mul_assoc a b c := C.mul_assoc i a b c
  one_mul a := (C.mul_comm i i a).trans (C.mul_one i a)
  mul_one a := C.mul_one i a
  mul_comm a b := C.mul_comm i a b
  npow n a := Nat.rec (motive := fun _ => Fin C.h) i (fun _ b => C.mul i b a) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

/-- The `*_i`-product of a family of outer labels. -/
def outerProd (i : Fin C.h) {ι : Type} (s : Finset ι) (c : ι → Fin C.h) : Fin C.h :=
  @Finset.prod ι (Fin C.h) (outerMonoid C i) s c

/-- Every row of `U_i` is a character of `(O, *_i)`. -/
theorem u_outerProd (i a : Fin C.h) {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → Fin C.h) :
    C.U i a (outerProd C i s c) = ∏ t ∈ s, C.U i a (c t) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact C.U_one i a
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, ← ih]
    have : outerProd C i (insert t s) c = C.mul i (c t) (outerProd C i s c) := by
      unfold outerProd
      exact @Finset.prod_insert ι (Fin C.h) s t (outerMonoid C i) c _ ht
    rw [this, C.U_mul]

/-- The columns of `U_i` are orthogonal: `Σ_a U_i(a, g) = h [g = i]`. -/
alias sum_U_eq := SymPlGH.Hardness.Ordinary.Moments.sum_U

/-- **The hidden sum** (Lemma 38.1): `Σ_a Π_t U_i(a, c_t) = h [Π_t c_t = i]`. -/
theorem hidden_sum (i : Fin C.h) {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → Fin C.h) :
    ∑ a, ∏ t ∈ s, C.U i a (c t) = if outerProd C i s c = i then (C.h : ℂ) else 0 := by
  simp_rw [← u_outerProd C i]
  exact sum_U_eq C i _

end SymPlGH.Hardness.Ordinary
