module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponSolve
public import Mathlib.Data.Int.GCD

/-!
# Incidence completion at two shore moduli

The two totals of the target degree increments must agree modulo the
gcd of the shore moduli. Bézout corrections at two anchor vertices
lift the demands to equal totals over the integers. The fixed-modulus
incidence solver can then use their common lcm and produces a bounded
count at every edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity.Structured
open scoped Matrix

/-- The compatibility test on the two original demand words. -/
def ShoreDemandsCompatible {L R : Type*} [Fintype L] [Fintype R]
    (leftMod rightMod : ℕ) (left : L → ℤ) (right : R → ℤ) : Prop :=
  (leftMod.gcd rightMod : ℤ) ∣ (∑ x, left x) - (∑ y, right y)

/-- Adjust one anchor on each shore by a multiple of its own modulus. -/
def balanceShoreDemands {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (leftMod rightMod : ℕ) (left : L → ℤ) (right : R → ℤ) (a : L) (b : R) :
    (L → ℤ) × (R → ℤ) :=
  let step := ((∑ x, left x) - (∑ y, right y)) / (leftMod.gcd rightMod : ℤ)
  let leftShift := (leftMod : ℤ) * leftMod.gcdA rightMod * step
  let rightShift := (rightMod : ℤ) * leftMod.gcdB rightMod * step
  (fun x => left x - if x = a then leftShift else 0,
    fun y => right y + if y = b then rightShift else 0)

/-- The balanced shore demands have equal totals and agree with the targets modulo the shore
    moduli. -/
theorem balanceShoreDemands_law {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (leftMod rightMod : ℕ) (left : L → ℤ) (right : R → ℤ) (a : L) (b : R)
    (compatible : ShoreDemandsCompatible leftMod rightMod left right) :
    let lift := balanceShoreDemands leftMod rightMod left right a b
    (∑ x, lift.1 x) = ∑ y, lift.2 y ∧
      (∀ x, (lift.1 x : ZMod leftMod) = (left x : ZMod leftMod)) ∧
      (∀ y, (lift.2 y : ZMod rightMod) = (right y : ZMod rightMod)) := by
  dsimp only [balanceShoreDemands]
  refine ⟨?_, ?_, ?_⟩
  · let step := ((∑ x, left x) - (∑ y, right y)) / (leftMod.gcd rightMod : ℤ)
    have stepRelation : step * (leftMod.gcd rightMod : ℤ) = (∑ x, left x) - (∑ y, right y) :=
      Int.ediv_mul_cancel compatible
    have combine := congrArg (step * ·) (Nat.gcd_eq_gcd_ab leftMod rightMod)
    rw [stepRelation] at combine
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change (∑ x, left x) - (leftMod : ℤ) * leftMod.gcdA rightMod * step =
      (∑ y, right y) + (rightMod : ℤ) * leftMod.gcdB rightMod * step
    linear_combination combine
  · intro x
    split_ifs <;> simp
  · intro y
    split_ifs <;> simp

/-- Reduction of the coefficient modulus commutes with the same
physical incidence computation. -/
theorem GraphCode.residueIncidenceMatrix_mulVec_reduce
    (g : GraphCode) {M m : ℕ} (dvd : m ∣ M) (word : List ℕ)
    (row : Fin (g.leftVertices + g.rightVertices)) :
    ZMod.castHom dvd (ZMod m)
      ((g.residueIncidenceMatrix M *ᵥ residueWordVector M g.edges.length word) row) =
      (g.residueIncidenceMatrix m *ᵥ residueWordVector m g.edges.length word) row := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, residueWordVector, map_natCast]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  refine Fin.addCases ?_ ?_ row <;> intro vertex <;>
    simp only [GraphCode.residueIncidenceMatrix, Fin.addCases_left, Fin.addCases_right] <;>
    split <;> simp [ZMod.cast_one dvd]

/-- On a connected graph with anchors on both shores, the certified
common-modulus solver returns bounded nonnegative incidence counts
satisfying both original shore equations. The target rows are the
residues of the explicit Bézout-corrected demand functions. -/
theorem incidenceDeficitOffsetProgram_some_of_gcdBalance
    (l r : ℕ) (hl : 0 < l) (hr : 0 < r)
    (g : GraphCode) (valid : g.Valid)
    (a : Fin g.leftVertices) (b : Fin g.rightVertices)
    (connected : ∀ v, Relation.EqvGen
      (SymPlGH.Algorithm.Pfaffian.EndpointStep (g.toGraph valid).src (g.toGraph valid).dst)
        v (.inl a))
    (left : Fin g.leftVertices → ℤ) (right : Fin g.rightVertices → ℤ)
    (compatible : ShoreDemandsCompatible l r left right) :
    let M := l.lcm r
    let lifted := balanceShoreDemands l r left right a b
    let rowsL (x : Fin g.leftVertices) := (lifted.1 x : ZMod M)
    let rowsR (y : Fin g.rightVertices) := (lifted.2 y : ZMod M)
    ∃ word, (incidenceDeficitOffsetProgram M (Nat.lcm_pos hl hr)).run
        (g, residueVectorWord rowsL, residueVectorWord rowsR) = some word ∧
      word.length = g.edges.length ∧ (∀ n ∈ word, n < M) ∧
      (∀ x : Fin g.leftVertices,
        (g.residueIncidenceMatrix l *ᵥ residueWordVector l g.edges.length word)
          (Fin.castAdd g.rightVertices x) = (left x : ZMod l)) ∧
      (∀ y : Fin g.rightVertices,
        (g.residueIncidenceMatrix r *ᵥ residueWordVector r g.edges.length word)
          (Fin.natAdd g.leftVertices y) = (right y : ZMod r)) := by
  let M := l.lcm r
  have positive : 0 < M := Nat.lcm_pos hl hr
  let lifted := balanceShoreDemands l r left right a b
  let rowsL (x : Fin g.leftVertices) : ZMod M := lifted.1 x
  let rowsR (y : Fin g.rightVertices) : ZMod M := lifted.2 y
  obtain ⟨balanced, leftRead, rightRead⟩ := balanceShoreDemands_law l r left right a b compatible
  have balancedMod : (∑ x, rowsL x) = ∑ y, rowsR y := by
    simp only [rowsL, rowsR, ← Int.cast_sum]
    exact congrArg (fun t : ℤ => (t : ZMod M)) balanced
  obtain ⟨word, someWord⟩ := incidenceDeficitOffsetProgram_some_of_shoreBalance
    positive g valid (.inl a) connected rowsL rowsR balancedMod
  obtain ⟨size, bounded, sol⟩ :=
    incidenceDeficitOffsetProgram_some_solution positive g rowsL rowsR word someWord
  refine ⟨word, someWord, size, bounded, ?_, ?_⟩
  · intro x
    let cast := ZMod.castHom (Nat.dvd_lcm_left l r) (ZMod l)
    have h := congrArg cast (congrFun sol (Fin.castAdd g.rightVertices x))
    rw [g.residueIncidenceMatrix_mulVec_reduce (Nat.dvd_lcm_left l r)] at h
    rw [h, Fin.addCases_left]
    exact (map_intCast cast _).trans (leftRead x)
  · intro y
    let cast := ZMod.castHom (Nat.dvd_lcm_right l r) (ZMod r)
    have h := congrArg cast (congrFun sol (Fin.natAdd g.leftVertices y))
    rw [g.residueIncidenceMatrix_mulVec_reduce (Nat.dvd_lcm_right l r)] at h
    rw [h, Fin.addCases_right]
    exact (map_intCast cast _).trans (rightRead y)

end SymPlGH.TwoSorted
