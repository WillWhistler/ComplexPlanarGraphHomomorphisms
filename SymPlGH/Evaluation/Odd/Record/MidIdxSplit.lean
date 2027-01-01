module

public import SymPlGH.Evaluation.Odd.Record.FusionTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# The coordinates of a state inserted in the middle of a pair, split along the pair (Section 15)

The coordinate of `d ((x y) e)` at `(a, ((w), v))`, read in `(d x) (y e)`, is `((a, w₁), (w₂, v))` with
`(w₁, w₂)` the split of `w` (`appendEquiv_midIns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} (dim : Fin n → ℕ)

/-- Splitting an index of `(x ++ y) ++ e`, transported to `x ++ (y ++ e)`, at `x` gives the first
part of the split of `w` and the pair of the second part with `v`. -/
theorem appendEquiv_assoc_symm_apply (x y e : List (Fin n)) (h : (x ++ y) ++ e = x ++ (y ++ e))
    (w : WordIdx dim (x ++ y)) (v : WordIdx dim e) :
    appendEquiv dim x (y ++ e) (cast (congrArg (WordIdx dim) h) ((appendEquiv dim (x ++ y) e).symm (w, v))) =
      ((appendEquiv dim x y w).1, (appendEquiv dim y e).symm ((appendEquiv dim x y w).2, v)) := by
  have k := appendEquiv_cast_assoc dim x y e (appendEquiv dim x y w).1
    ((appendEquiv dim y e).symm ((appendEquiv dim x y w).2, v))
  simp only [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply] at k
  have k2 := congrArg (appendEquiv dim (x ++ y) e).symm k
  rw [Equiv.symm_apply_apply] at k2
  rw [← k2, cast_cast, cast_eq, Equiv.apply_symm_apply]

/-- **The coordinates of a state inserted in the middle of a pair, split along the pair.** -/
theorem appendEquiv_midIns : ∀ (d x y e : List (Fin n)) (h : d ++ ((x ++ y) ++ e) = (d ++ x) ++ (y ++ e))
    (a : WordIdx dim d) (w : WordIdx dim (x ++ y)) (v : WordIdx dim e),
    appendEquiv dim (d ++ x) (y ++ e) (cast (congrArg (WordIdx dim) h)
        ((appendEquiv dim d ((x ++ y) ++ e)).symm (a, (appendEquiv dim (x ++ y) e).symm (w, v)))) =
      ((appendEquiv dim d x).symm (a, (appendEquiv dim x y w).1),
        (appendEquiv dim y e).symm ((appendEquiv dim x y w).2, v))
  | [], x, y, e, h, a, w, v => appendEquiv_assoc_symm_apply dim x y e h w v
  | c :: d, x, y, e, h, a, w, v => by
    obtain ⟨i, a⟩ := a
    have ih := appendEquiv_midIns d x y e (List.cons.inj h).2 a w v
    change appendEquiv dim (c :: (d ++ x)) (y ++ e) (cast (congrArg (WordIdx dim) h)
      ((i, (appendEquiv dim d ((x ++ y) ++ e)).symm (a, (appendEquiv dim (x ++ y) e).symm (w, v))) :
        WordIdx dim (c :: (d ++ ((x ++ y) ++ e))))) = _
    rw [wordIdx_cast_cons dim c h i, appendEquiv_cons_apply, ih]
    rfl

end SymPlGH.Evaluation.Odd.Record
