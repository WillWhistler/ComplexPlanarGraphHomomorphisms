module

public import SymPlGH.Statement.ExplicitSigmaFinRows

/-!
# Numeric row-major slot tables

The type-free list implementation of the finite-fibre enumeration uses
a list of fibre sizes, each paired with its numeric row index.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The row-major list of pairs `(i, t)` with `t` below the `i`-th size. -/
def numericFibreRows (sizes : List ℕ) : List (ℕ × ℕ) :=
  sizes.zipIdx.flatMap (fun p =>
    (List.range p.1).map (fun t => (p.2, t)))

private theorem zipIdx_ofFn {A : Type} {n : ℕ}
    (f : Fin n → A) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i, i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem range_eq_ofFn_val (n : ℕ) :
    List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The numeric fibre rows have the total size. -/
@[simp] theorem numericFibreRows_length (sizes : List ℕ) :
    (numericFibreRows sizes).length = sizes.sum := by
  simp [numericFibreRows, List.length_flatMap]

/-- Mapping a list by an injective function preserves the index of each element. -/
theorem idxOf_map_of_injective
    {A B : Type} [BEq A] [LawfulBEq A]
    [BEq B] [LawfulBEq B]
    (f : A → B) (hf : Function.Injective f)
    (xs : List A) (a : A) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : x = a
      · subst x
        simp
      · have h' : f x ≠ f a := fun he => h (hf he)
        simp [h, h', ih]

end PlanarCounting.Statement
