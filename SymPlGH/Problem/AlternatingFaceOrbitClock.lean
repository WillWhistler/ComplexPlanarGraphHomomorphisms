module

public import SymPlGH.Problem.AlternatingBoundaryDrawing

/-!
# Exact time and count of the original face visits on the displaced rim

The strip and corner do not add a new visit to the old word. The
midpoint of each corner arc occurs at its literal original rank.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Function unitInterval Set

variable {A : Type} (P : Equiv.Perm A)

/-- Each complete strip/corner pair advances exactly one old occurrence. -/
theorem alternatingBoundaryStep_even (a : A) (k : ℕ) :
    ((alternatingBoundaryStep P)^[2*k]) (a,false) = ((P^[k]) a,false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2+2*k by omega,Function.iterate_add_apply,ih]
    rw [Function.iterate_succ_apply' P k a]
    rfl

/-- The intervening odd time is the arrival corner of the same visit. -/
theorem alternatingBoundaryStep_odd (a : A) (k : ℕ) :
    ((alternatingBoundaryStep P)^[2*k+1]) (a,false) = ((P^[k]) a,true) := by
  rw [Function.iterate_succ_apply',alternatingBoundaryStep_even]
  rfl

/-- The displaced period counts exactly two edges per original face visit. -/
theorem alternatingBoundaryStep_period [Finite A] (a : A) :
    minimalPeriod (alternatingBoundaryStep P) (a,false) = 2 * minimalPeriod P a := by
  let p := minimalPeriod P a
  let q := minimalPeriod (alternatingBoundaryStep P) (a,false)
  have pPos : 0 < p := minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts a)
  have qPos : 0 < q := minimalPeriod_pos_of_mem_periodicPts
    ((alternatingBoundaryStep P).injective.mem_periodicPts (a,false))
  have twice : IsPeriodicPt (alternatingBoundaryStep P) (2*p) (a,false) := by
    change ((alternatingBoundaryStep P)^[2*p]) (a,false) = (a,false)
    rw [alternatingBoundaryStep_even]
    exact congrArg (fun b : A => (b,false)) (isPeriodicPt_minimalPeriod P a)
  have upper : q ≤ 2*p := twice.minimalPeriod_le (by omega)
  have divides : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
  have returns : ((alternatingBoundaryStep P)^[q]) (a,false) = (a,false) :=
    isPeriodicPt_minimalPeriod (alternatingBoundaryStep P) (a,false)
  rcases divides with even | odd
  · have oldReturn : IsPeriodicPt P (q/2) a := by
      rw [even,alternatingBoundaryStep_even] at returns
      exact congrArg Prod.fst returns
    have lower : p ≤ q/2 := oldReturn.minimalPeriod_le (by omega)
    change q = 2*p
    omega
  · rw [odd,alternatingBoundaryStep_odd] at returns
    have impossible : (true : Bool) = false := congrArg Prod.snd returns
    cases impossible

/-- The original face rank selects the actual ordered corner midpoint on
the displaced simple loop, including repeated visits to a vertex. -/
theorem exists_alternatingBoundaryLoop_withCorners [Finite A]
    (D : PlaneDrawing (permutationArrows (alternatingBoundaryStep P))) (a : A) :
    ∃ (f : ℝ → Plane) (time : Fin (minimalPeriod P a) → ℝ),
      ContinuousOn f unitInterval ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) ∧
      (f '' unitInterval = ⋃ b : {b // (alternatingBoundaryStep P).SameCycle (a,false) b},
        range (D.curve b.val)) ∧
      StrictMono time ∧ (∀ i, time i ∈ Ioo 0 1) ∧
      ∀ i, f (time i) = D.curve (((P^[i.val]) a),true) PlaneDrawing.half := by
  obtain ⟨f,continuous,closed,simple,carrier,step⟩ :=
    exists_permutationOrbitLoop_withTimes (alternatingBoundaryStep P) D (a,false)
  let n := minimalPeriod P a
  have live : 0 < (n : ℝ) := Nat.cast_pos.mpr
    (minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts a))
  let time (i : Fin n) : ℝ := (2*(i.val : ℝ)+3/2)/(2*(n : ℝ))
  refine ⟨f,time,continuous,closed,simple,carrier,?_,?_,?_⟩
  · intro i j less
    exact div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_left
      (Nat.cast_lt.mpr (show i.val < j.val from less)) (show (0 : ℝ) < 2 by norm_num)) (3/2))
      (show 0 < 2*(n : ℝ) by positivity)
  · intro i
    have ile : (i.val : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine ⟨div_pos (by positivity) (by positivity),(div_lt_one (by positivity : 0 < 2*(n : ℝ))).mpr ?_⟩
    linarith
  · intro i
    let k : Fin (minimalPeriod (alternatingBoundaryStep P) (a,false)) :=
      ⟨2*i.val+1,by rw [alternatingBoundaryStep_period]; have := i.isLt; change i.val < n at this; omega⟩
    have timeRead : time i = ((k.val : ℝ)+(PlaneDrawing.half : ℝ)) /
        (minimalPeriod (alternatingBoundaryStep P) (a,false) : ℝ) := by
      dsimp only [time,k]
      rw [alternatingBoundaryStep_period]
      push_cast
      unfold PlaneDrawing.half
      congr 1
      ring
    rw [timeRead,step]
    change D.curve (((alternatingBoundaryStep P)^[2*i.val+1]) (a,false)) _ = _
    rw [alternatingBoundaryStep_odd]

end PlanarHom.MultiGraph
