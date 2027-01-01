module

public import SymPlGH.Problem.Measured.MeasuredRotationTriples
public import SymPlGH.Bridge.RotationWheelMeasuredOrder
public import SymPlGH.Source.FinRotateFirstReturn

/-!
# Read measured heights along powers of a stored rotation

The sorted ranks determine an orientation for each row. A
triple with distinct offsets reads that orientation independently
of the cut used to number the ranks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open SymPlGH.Source SymPlGH.Source.Permutation

/-- A forward offset shorter than the row length reads that same cut position. -/
theorem cyclicPortShift_finRotate_pow {n : ℕ} (i : Fin n) (k : ℕ) (bound : k < n) :
    cyclicPortShift i ((finRotate n ^ k) i) = ⟨k,bound⟩ := by
  apply Fin.ext
  rw [cyclicPortShift_val,finRotate_pow_value]
  have inside := i.isLt
  by_cases noWrap : i.val+k < n
  · rw [Nat.mod_eq_of_lt noWrap,ite_eq_left (by omega)]
    change i.val + k - i.val = k
    omega
  · have once : (i.val+k)%n = i.val+k-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [once,ite_eq_right (by omega)]
    change n - i.val + (i.val+k-n) = k
    omega

/-- In one printed cycle, the forward arc from offset zero to the
last offset contains precisely the strictly intermediate offsets. -/
theorem cyclicPortBetween_powers {n : ℕ} (i : Fin n) (j k : ℕ) (hj : j < n) (hk : k < n) :
    CyclicPortBetween i ((finRotate n ^ k) i) ((finRotate n ^ j) i) ↔ 0 < j ∧ j < k := by
  rw [← cyclicPortBetween_shift_iff i]
  have zero : cyclicPortShift i i = ⟨0,i.pos⟩ := cyclicPortShift_finRotate_pow i 0 i.pos
  rw [zero,cyclicPortShift_finRotate_pow i k hk,cyclicPortShift_finRotate_pow i j hj]
  unfold CyclicPortBetween
  dsimp only
  omega

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]
variable {R : RotationRows G} {v : V}

/-- Powers of the numbered port rotation read the same literal host darts. -/
theorem rowPort_rotation_power (R : RotationRows G) (v : V) (i : Fin (R.row v).length) (k : ℕ) :
    (rowPort R v ((finRotate (R.row v).length ^ k) i)).val =
      (R.rotation ^ k) (rowPort R v i).val := by
  induction k with
  | zero => simp
  | succ k previous =>
      rw [pow_succ' _ k,Equiv.Perm.mul_apply,rowPort_succ,pow_succ' _ k,Equiv.Perm.mul_apply]
      change R.rotation (rowPort R v ((finRotate (R.row v).length ^ k) i)).val = _
      rw [previous]

/-- The exact height ranks of the literal ports at one vertex. -/
structure MeasuredRotationRow (R : RotationRows G) (h : Dart E → ℝ) (v : V) where
  rank : Fin (R.row v).length ≃ Fin (R.row v).length
  sorted : Fin (R.row v).length → ℝ
  increasing : StrictMono sorted
  reads : ∀ i, sorted (rank i) = h ((R.row v).get i)
  order : Function.Semiconj rank (finRotate (R.row v).length) (finRotate (R.row v).length) ∨
    Function.Semiconj rank (finRotate (R.row v).length) (finRotate (R.row v).length).symm

namespace MeasuredRotationRow

variable {h : Dart E → ℝ} (A : MeasuredRotationRow R h v)

/-- The rank turns forward with the rotation. -/
abbrev Forward : Prop := Function.Semiconj A.rank (finRotate (R.row v).length) (finRotate (R.row v).length)

/-- The rank turns backward with the rotation. -/
abbrev Backward : Prop := Function.Semiconj A.rank (finRotate (R.row v).length) (finRotate (R.row v).length).symm

private theorem at_powers (a : HostDart G v) (j k : ℕ) (hj : j < (R.row v).length) (hk : k < (R.row v).length) :
    CyclicHeightOrder (h a.val) (h ((R.rotation ^ j) a.val)) (h ((R.rotation ^ k) a.val)) ↔
      (A.Forward ∧ 0 < j ∧ j < k) ∨ (A.Backward ∧ 0 < k ∧ k < j) := by
  let i := (rowPort R v).symm a
  have here : (rowPort R v i).val = a.val := congrArg Subtype.val ((rowPort R v).apply_symm_apply a)
  rw [← here,← rowPort_rotation_power R v i j,← rowPort_rotation_power R v i k]
  change CyclicHeightOrder (h ((R.row v).get i))
    (h ((R.row v).get ((finRotate (R.row v).length ^ j) i)))
    (h ((R.row v).get ((finRotate (R.row v).length ^ k) i))) ↔ _
  rw [← A.reads,← A.reads,← A.reads]
  have direct (read : A.Forward) := (cyclicHeightOrder_rank_forward A.rank read A.sorted A.increasing _ _ _).trans
    (cyclicPortBetween_powers i j k hj hk)
  have reversed (read : A.Backward) := (cyclicHeightOrder_rank_backward A.rank read A.sorted A.increasing _ _ _).trans
    (cyclicPortBetween_powers i k j hk hj)
  constructor
  · intro observed
    rcases A.order with forward | backward
    · exact Or.inl ⟨forward,(direct forward).mp observed⟩
    · exact Or.inr ⟨backward,(reversed backward).mp observed⟩
  · rintro (⟨forward,yes⟩ | ⟨backward,yes⟩)
    · exact (direct forward).mpr yes
    · exact (reversed backward).mpr yes

/-- Increasing offsets read the forward orientation. -/
theorem forward_powers (a : HostDart G v) {j k : ℕ} (positive : 0 < j) (lt : j < k)
    (bound : k < (R.row v).length) :
    CyclicHeightOrder (h a.val) (h ((R.rotation ^ j) a.val)) (h ((R.rotation ^ k) a.val)) ↔ A.Forward := by
  rw [A.at_powers a j k (lt.trans bound) bound]
  simp [positive,lt,not_lt_of_ge lt.le]

end MeasuredRotationRow

end SymPlGH.Bridge.RotationWheel
