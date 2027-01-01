module

public import PlanarHom.FiniteRotateCycleWord
public import PlanarHom.PlaneDrawingTwoPrivateBoundaryGluing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Annular rails for an Ising fan

Each leg has a spoke from the host disk. A row of the annulus has
a complete circular rail, except that the outer row omits the
return arc between the two terminal spokes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom PlanarHom.MultiGraph PlanarHom.FinitePermutationCycles unitInterval
open scoped «Real»

variable {n h : ℕ}

/-- The columns of the fan: `n + 2`. -/
abbrev Column (n : ℕ) := Fin (n + 2)
/-- The sites of the fan: rows `0, …, h` and columns. -/
abbrev Site (n h : ℕ) := Fin (h + 1) × Column n

/-- The left column. -/
def leftColumn (n : ℕ) : Column n := 0

/-- The right column. -/
def rightColumn (n : ℕ) : Column n := (Fin.last n).succ

/-- The column of a leg. -/
def legColumn (j : Fin n) : Column n := j.castSucc.succ

/-- The edges of the annular fan: arms, spokes and rails. -/
inductive Edge (n h : ℕ)
  | arm (leg : Fin n)
  | spoke (row : Fin h) (column : Column n)
  | rail (row : Fin (h + 1)) (column : Column n)
      (available : row.val < h ∨ column.val + 1 < n + 2)

/-- The sites from which a rail starts. -/
abbrev RailIndex (n h : ℕ) := {v : Site n h // v.1.val < h ∨ v.2.val + 1 < n+2}

/-- Enumerate the arm, spoke and rail edge occurrences separately. -/
def edgeIndexEquiv (n h : ℕ) : Edge n h ≃ Fin n ⊕ ((Fin h × Column n) ⊕ RailIndex n h) where
  toFun
    | .arm j => .inl j
    | .spoke r j => .inr (.inl (r,j))
    | .rail r j ok => .inr (.inr ⟨(r,j),ok⟩)
  invFun
    | .inl j => .arm j
    | .inr (.inl (r,j)) => .spoke r j
    | .inr (.inr ⟨(r,j),ok⟩) => .rail r j ok
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with j | (⟨r,j⟩ | ⟨⟨r,j⟩,ok⟩) <;> rfl

instance (n h : ℕ) : Fintype (Edge n h) :=
  Fintype.ofEquiv _ (edgeIndexEquiv n h).symm

/-- The annular fan graph. -/
def graph (n h : ℕ) : MultiGraph (Fin n ⊕ Site n h) (Edge n h) where
  src
    | .arm j => .inl j
    | .spoke r j => .inr (r.castSucc, j)
    | .rail r j _ => .inr (r, j)
  dst
    | .arm j => .inr (0, legColumn j)
    | .spoke r j => .inr (r.succ, j)
    | .rail r j _ => .inr (r, finRotate (n+2) j)

/-- The terminal spokes bound the ordered angles of the host ports. -/
def angle (xs : Fin n → ℝ) : Column n → ℝ :=
  Fin.cases (-(π / 2)) (Fin.lastCases (π / 2) (Real.arctan ∘ xs))

/-- The left column sits at angle `-π / 2`. -/
@[simp] theorem angle_left (xs : Fin n → ℝ) :
    angle xs (leftColumn n) = -(π / 2) := rfl

/-- The right column sits at angle `π / 2`. -/
@[simp] theorem angle_right (xs : Fin n → ℝ) :
    angle xs (rightColumn n) = π / 2 := by
  rw [rightColumn,angle,Fin.cases_succ,Fin.lastCases_last]

/-- The angle of the `j`-th leg column is `arctan (xs j)`. -/
@[simp] theorem angle_leg (xs : Fin n → ℝ) (j : Fin n) :
    angle xs (legColumn j) = Real.arctan (xs j) := by
  simp [angle,legColumn]

/-- The angles lie in a half-turn. -/
theorem angle_bounds (xs : Fin n → ℝ) (j : Column n) :
    -(π / 2) ≤ angle xs j ∧ angle xs j ≤ π / 2 := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ ?_ j) j
  · exact ⟨by rfl, by dsimp [angle]; linarith [Real.pi_pos]⟩
  · change -(π / 2) ≤ angle xs (rightColumn n) ∧ angle xs (rightColumn n) ≤ π / 2
    rw [angle_right]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · intro j
    change -(π / 2) ≤ angle xs (legColumn j) ∧ angle xs (legColumn j) ≤ π / 2
    rw [angle_leg]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- The angles are ordered. -/
theorem angle_ordered (xs : Fin n → ℝ) (sorted : StrictMono xs) : StrictMono (angle xs) := by
  intro i j before
  revert before
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ ?_ i) i
  · refine Fin.cases ?_ (fun j => Fin.lastCases ?_ ?_ j) j
    · exact fun impossible => (lt_irrefl _ impossible).elim
    · intro _
      change angle xs (leftColumn n) < angle xs (rightColumn n)
      simp only [angle_left,angle_right]
      linarith [Real.pi_pos]
    · intro j _
      change angle xs (leftColumn n) < angle xs (legColumn j)
      simpa using Real.neg_pi_div_two_lt_arctan (xs j)
  · intro impossible
    have b := j.isLt
    change n + 1 < j.val at impossible
    omega
  · intro i
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ ?_ j) j
    · intro impossible
      have h : (legColumn i).val < (leftColumn n).val := impossible
      simp [leftColumn,legColumn] at h
    · intro _
      change angle xs (legColumn i) < angle xs (rightColumn n)
      simpa using Real.arctan_lt_pi_div_two (xs i)
    · intro j before
      change angle xs (legColumn i) < angle xs (legColumn j)
      rw [angle_leg,angle_leg]
      exact Real.arctan_strictMono (sorted (by exact Nat.lt_of_succ_lt_succ before))

/-- The final arc runs to the next representative of the first angle. -/
def railEnd (xs : Fin n → ℝ) (j : Column n) : ℝ :=
  if j.val + 1 < n + 2 then angle xs (finRotate (n+2) j) else -(π / 2) + 2*π

/-- Every rail end is at most `-(π / 2) + 2π`. -/
theorem railEnd_lt_or_eq (xs : Fin n → ℝ) (j : Column n) :
    railEnd xs j ≤ -(π / 2) + 2*π := by
  unfold railEnd
  split
  · linarith [(angle_bounds xs (finRotate (n+2) j)).2,Real.pi_pos]
  · exact le_rfl

/-- The angle is below the rail end. -/
theorem angle_lt_railEnd (xs : Fin n → ℝ) (sorted : StrictMono xs) (j : Column n) :
    angle xs j < railEnd xs j := by
  unfold railEnd
  by_cases next : j.val + 1 < n + 2
  · rw [ite_eq_left next]
    apply angle_ordered xs sorted
    change j.val < (finRotate (n+2) j).val
    rw [finRotate_val,Nat.mod_eq_of_lt next]
    omega
  · rw [ite_eq_right next]
    linarith [(angle_bounds xs j).2,Real.pi_pos]

/-- The rail end is below the later angle. -/
theorem railEnd_le_angle {i j : Column n} (xs : Fin n → ℝ) (sorted : StrictMono xs)
    (before : i < j) : railEnd xs i ≤ angle xs j := by
  have step : i.val + 1 ≤ j.val := before
  have next : i.val + 1 < n + 2 := step.trans_lt j.isLt
  rw [railEnd,ite_eq_left next]
  apply (angle_ordered xs sorted).monotone
  change (finRotate (n+2) i).val ≤ j.val
  rwa [finRotate_val,Nat.mod_eq_of_lt next]

/-- The point at radius `r` and angle `theta`, measured from the downward direction. -/
def polarPoint (r theta : ℝ) : Plane :=
  (r * Real.sin theta, -(r * Real.cos theta))

/-- The squared norm of a polar point is the squared radius. -/
@[simp] theorem polarPoint_sq (r theta : ℝ) :
    (polarPoint r theta).1 ^ 2 + (polarPoint r theta).2 ^ 2 = r^2 := by
  simp only [polarPoint,neg_sq,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]

/-- Polar points of different radii are distinct. -/
theorem polarPoint_radius {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (same : polarPoint r a = polarPoint s b) : r = s := by
  have square : r ^ 2 = s ^ 2 := by
    have result := congrArg (fun p : Plane => p.1^2 + p.2^2) same
    change (polarPoint r a).1^2 + (polarPoint r a).2^2 =
      (polarPoint s b).1^2 + (polarPoint s b).2^2 at result
    rwa [polarPoint_sq,polarPoint_sq] at result
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp square).resolve_right (by linarith)

/-- Polar points at different angles are distinct. -/
theorem polarPoint_angle {r a b : ℝ} (positive : 0 < r)
    (aLower : -(π / 2) ≤ a) (aUpper : a < -(π / 2) + 2*π)
    (bLower : -(π / 2) ≤ b) (bUpper : b < -(π / 2) + 2*π)
    (same : polarPoint r a = polarPoint r b) : a = b := by
  have sin : Real.sin a = Real.sin b :=
    mul_left_cancel₀ positive.ne' (congrArg Prod.fst same)
  have cos : Real.cos a = Real.cos b :=
    mul_left_cancel₀ positive.ne' (neg_injective (congrArg Prod.snd same))
  have difference : Real.cos (a-b) = 1 := by
    rw [Real.cos_sub,sin,cos]
    simpa only [sq,add_comm] using Real.sin_sq_add_cos_sq b
  have lower : -(2*π) < a-b := by linarith
  have upper : a-b < 2*π := by linarith
  exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt lower upper).mp difference)

/-- Polar points are `2π`-periodic in the angle. -/
theorem polarPoint_period (r theta : ℝ) :
    polarPoint r (theta + 2*π) = polarPoint r theta := by
  simp [polarPoint,Real.sin_add_two_pi,Real.cos_add_two_pi]

/-- At the rail end of a column, the polar point equals the polar point at the angle of the next
    column in cyclic order. -/
theorem polarPoint_railEnd (xs : Fin n → ℝ) (j : Column n) (r : ℝ) :
    polarPoint r (railEnd xs j) = polarPoint r (angle xs (finRotate (n+2) j)) := by
  unfold railEnd
  split
  · rfl
  · rename_i last
    have roll : finRotate (n+2) j = leftColumn n := by
      apply Fin.ext
      have limit := j.isLt
      have eq : j.val+1 = n+2 := by omega
      change (finRotate (n+2) j).val = 0
      rw [finRotate_val,eq,Nat.mod_self]
    rw [roll,angle_left,polarPoint_period]

end SymPlGH.IsingProbes.AnnularFan
