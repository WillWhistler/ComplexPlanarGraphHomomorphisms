module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# The codes of the directions of the entries of Rule 3 of the fold (proof of Lemma 14.36)

The entries of Rule 3 (Lemma 14.52) have two shapes for the code table of the query of the directions
(`PlusC3Code`): the disc of a bend, whose code is its choice (the direction of its value, read by the program of the
choices), and the entries whose value is a nonzero multiple of the value of one disc inside (a pairing, a bend into
the front), whose code is the code of that disc, the one member of the row at the choice (`plusC3Out`). The table
vanishes on the lists of more than one code (`plusC3Out_long`), and the direction step of the rule holds at both
shapes (`plusC3_step_bend`, `plusC3_step_head`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The shapes of the entries of Rule 3** for the code table: the disc of a bend, and an entry whose code is that of
the one disc of its row. -/
inductive PlusC3Code
  | bend
  | head
  deriving DecidableEq, Fintype

/-- **The code table of the entries of Rule 3**: at a bend the choice (no row), at the other entries the code of the
one disc of the row. -/
def plusC3Out {r : ℕ} [NeZero r] : PlusC3Code → Fin r → List (Fin r) → Fin r
  | .bend, v, cs => if cs = [] then v else 0
  | .head, _, cs => if cs.length = 1 then cs.getD 0 0 else 0

theorem plusC3Out_long {r : ℕ} [NeZero r] (c : PlusC3Code) (v : Fin r) (cs : List (Fin r)) (h : 1 < cs.length) :
    plusC3Out c v cs = 0 := by
  cases c with
  | bend =>
    have hc : cs ≠ [] := by rintro rfl; simp at h
    simp [plusC3Out, hc]
  | head => simp [plusC3Out, show cs.length ≠ 1 by omega]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r] (dir : Fin r → V)

/-- **The direction step at the disc of a bend**: with no row, a nonzero multiple of the direction of the choice. -/
theorem plusC3_step_bend (v : Fin r) (row : List ℕ) (hrow : row = []) (cd : ℕ → Fin r) (x : V)
    (hval : ∃ c : K, c ≠ 0 ∧ x = c • dir v) :
    ∃ c : K, c ≠ 0 ∧ x = c • dir (plusC3Out .bend v (row.map cd)) := by
  subst hrow
  simpa [plusC3Out] using hval

/-- **The direction step at an entry whose value is a multiple of that of one disc inside**: the row at the choice is
that disc `t'`, the value a nonzero multiple of its value, and its nonzero value a nonzero multiple of the direction
of its code. -/
theorem plusC3_step_head (v : Fin r) (row : List ℕ) (t' : ℕ) (hrow : row = [t']) (cd : ℕ → Fin r) (x x' : V)
    (hval : ∃ c : K, c ≠ 0 ∧ x = c • x') (hx : x ≠ 0)
    (ih : x' ≠ 0 → ∃ c : K, c ≠ 0 ∧ x' = c • dir (cd t')) :
    ∃ c : K, c ≠ 0 ∧ x = c • dir (plusC3Out .head v (row.map cd)) := by
  subst hrow
  obtain ⟨c, hc, e⟩ := hval
  have hx' : x' ≠ 0 := fun h0 => hx (by rw [e, h0, smul_zero])
  obtain ⟨c', hc', e'⟩ := ih hx'
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  simp only [plusC3Out, List.map_cons, List.map_nil, List.length_singleton, ite_true, List.getD_cons_zero]
  rw [e, e', smul_smul]

end SymPlGH.Paper.Section14Record
