module

public import Mathlib.Tactic

/-!
# The interval rule at one node

At a node whose two children carry signed intervals of imbalances `a` and `b`
(Section 48): for like signs or an empty child the two intervals are
concatenated in child order; for opposite signs the equal ranks below
`m = min (|a|, |b|)` are paired, and the tail of the larger interval goes up with
its ranks reduced by `m`. The survivors are exactly the signed interval of
`a + b`, and `down` inverts the rule on the surviving ranks.

The side `false` is the first child (imbalance `a`), `true` the second (`b`).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

/-- What happens to a rank of a child at its parent: it survives with a new
rank, or it is paired with the same rank of the other child. -/
inductive StepOutcome
  | up (r : ℕ)
  | pair (r : ℕ)
  deriving DecidableEq

/-- The imbalance of the child on side `s`. -/
def childOf (a b : ℤ) (s : Bool) : ℤ := if s then b else a

/-- The two children have opposite signs. -/
def Opposite (a b : ℤ) : Prop := (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)

instance (a b : ℤ) : Decidable (Opposite a b) := by unfold Opposite; infer_instance

/-- **The interval rule**: the fate at the parent of rank `r` of the child on
side `s`. -/
def step (a b : ℤ) (s : Bool) (r : ℕ) : StepOutcome :=
  if Opposite a b then
    if r < min a.natAbs b.natAbs then .pair r else .up (r - min a.natAbs b.natAbs)
  else .up (if s then a.natAbs + r else r)

/-- The inverse of the interval rule on the surviving ranks: the child side and
child rank of the rank `r` of the parent. -/
def down (a b : ℤ) (r : ℕ) : Bool × ℕ :=
  if Opposite a b then
    (decide (a.natAbs < b.natAbs), r + min a.natAbs b.natAbs)
  else if r < a.natAbs then (false, r) else (true, r - a.natAbs)

theorem opposite_natAbs_add {a b : ℤ} (h : Opposite a b) :
    (a + b).natAbs + min a.natAbs b.natAbs = max a.natAbs b.natAbs := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

theorem not_opposite_natAbs_add {a b : ℤ} (h : ¬ Opposite a b) :
    (a + b).natAbs = a.natAbs + b.natAbs := by
  unfold Opposite at h; omega

/-- **The survivors of the rule.** A rank that goes up lands in the signed
interval of `a + b`, keeps its sign, and `down` returns it. -/
theorem step_up {a b : ℤ} {s : Bool} {r r' : ℕ} (hr : r < (childOf a b s).natAbs)
    (h : step a b s r = .up r') :
    r' < (a + b).natAbs ∧ down a b r' = (s, r) ∧
      (0 < childOf a b s ↔ 0 < a + b) ∧ (childOf a b s < 0 ↔ a + b < 0) := by
  unfold step down childOf Opposite at *
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    cases s <;> split_ifs at h ⊢ <;> simp_all <;> omega

/-- **The pairs of the rule.** A rank that is paired is paired with the same
rank of the other child, which is paired back, and the two children have
opposite signs. -/
theorem step_pair {a b : ℤ} {s : Bool} {r k : ℕ} (hr : r < (childOf a b s).natAbs)
    (h : step a b s r = .pair k) :
    k = r ∧ r < (childOf a b (!s)).natAbs ∧ step a b (!s) r = .pair r ∧
      (0 < childOf a b s ↔ childOf a b (!s) < 0) := by
  unfold step childOf Opposite at *
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    cases s <;> split_ifs at h ⊢ <;> simp_all <;> omega

/-- **`down` lands on survivors.** Every label of the signed interval of `a + b`
comes from a surviving rank of a child. -/
theorem down_spec {a b : ℤ} {r' : ℕ} (hr : r' < (a + b).natAbs) :
    (down a b r').2 < (childOf a b (down a b r').1).natAbs ∧
      step a b (down a b r').1 (down a b r').2 = .up r' := by
  unfold step down childOf Opposite at *
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    split_ifs <;> simp_all <;> omega

end SymPlGH.Paper.Witnesses
