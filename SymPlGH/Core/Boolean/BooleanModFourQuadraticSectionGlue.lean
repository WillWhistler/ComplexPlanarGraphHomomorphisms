module

public import SymPlGH.Core.Boolean.BooleanQuadraticPuncturedCube
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar
public import SymPlGH.Core.CaiFuAffinePolynomialPhase

/-!
# Gluing mod-four quadratic sections of a Boolean cube

Three or more tail bits let every pair of tail basis directions
lie in a zero section of a third coordinate. The opposite first-bit
sections therefore have identical polar forms. Their normalized
difference is an even linear term, which gives a single quadratic
on the full cube.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical

noncomputable section

private theorem mod_four_rectangle
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} (Q : BooleanModFourQuadratic B) (a u v : V) :
    Q (a + u + v) - Q (a + u) - Q (a + v) + Q a = evenLift (B u v) := by
  rw [add_assoc a u v, Q.polar a (u + v), Q.polar u v, Q.polar a u, Q.polar a v,
    map_add (B a), evenLift_add]
  abel

private def tailLinear (n : ℕ) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := fun x => Fin.tail x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insert zero at the first coordinate of a Boolean vector. -/
def booleanFirstZeroLinear (n : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] booleanZeroCoordinate (0 : Fin (n + 1)) where
  toFun x := ⟨Fin.cons 0 x, rfl⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp
  map_smul' a x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change 0 = a * 0
    simp

private theorem third_coordinate {n : ℕ} (large : 3 ≤ n) (i j : Fin n) :
    ∃ omitted : Fin n, omitted ≠ i ∧ omitted ≠ j := by
  by_contra! none
  have all : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro x _
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hit : x = i
    · exact Or.inl hit
    · exact Or.inr (none x hit)
  have bound := (Finset.card_le_card all).trans (Finset.card_le_two (a := i) (b := j))
  simp at bound
  omega

private def evenHalf (a : ZMod 4) : ZMod 2 := if a = 2 then 1 else 0

private theorem evenHalf_correct : ∀ a : ZMod 4, a + a = 0 → evenLift (evenHalf a) = a := by
  decide

private theorem commonPolar_evenLinearDifference
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} (Q₀ Q₁ : BooleanModFourQuadratic B) :
    ∃ L : V →ₗ[ZMod 2] ZMod 2, ∀ x, evenLift (L x) = Q₁ x - Q₀ x := by
  let d (x : V) := Q₁ x - Q₀ x
  have atZero : d 0 = 0 := by simp [d, Q₀.map_zero, Q₁.map_zero]
  have add (x y : V) : d (x + y) = d x + d y := by
    dsimp only [d]
    rw [Q₀.polar, Q₁.polar]
    abel
  have linearValue (x : V) : evenLift (evenHalf (d x)) = d x := by
    apply evenHalf_correct
    have twice : x + x = 0 := by
      have charTwo : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) x, ← add_smul, charTwo, zero_smul]
    rw [← add, twice, atZero]
  let L : V →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => evenHalf (d x)
    map_add' := by
      intro x y
      apply evenLift_injective
      rw [evenLift_add, linearValue, linearValue, linearValue, add]
    map_smul' := by
      intro a x
      rcases (show ∀ bit : ZMod 2, bit = 0 ∨ bit = 1 by decide) a with rfl | rfl
      · simp [atZero, evenHalf, show (0 : ZMod 4) ≠ 2 by decide]
      · simp }
  exact ⟨L, linearValue⟩

/-- For at least four free coordinates, all zero-coordinate
quadratics and one normalized opposite section force the complete
mod-four table to be quadratic. This is the phase step of Cai–Fu
Lemma 2.17 on its full free-coordinate chart. -/
theorem exists_booleanModFourQuadratic_of_zero_one_sections
    {n : ℕ} (large : 3 ≤ n) (f : (Fin (n + 1) → ZMod 2) → ZMod 4)
    (zeroSections : ∀ i : Fin (n + 1), ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (Q : BooleanModFourQuadratic B), ∀ x, Q x = f x.val)
    (oneSection : ∃ (B : BilinForm (ZMod 2) (Fin n → ZMod 2)) (Q : BooleanModFourQuadratic B),
      ∀ x, Q x = f (Fin.cons 1 x) - f (Fin.cons 1 0)) :
    ∃ (B : BilinForm (ZMod 2) (Fin (n + 1) → ZMod 2)) (Q : BooleanModFourQuadratic B), ∀ x, Q x = f x := by
  obtain ⟨C, base, baseValue⟩ := zeroSections 0
  let B₀ := BooleanModFourQuadratic.pullbackPolar C (booleanFirstZeroLinear n)
  let Q₀ : BooleanModFourQuadratic B₀ := base.pullback (booleanFirstZeroLinear n)
  have read₀ (x : Fin n → ZMod 2) : Q₀ x = f (Fin.cons 0 x) := baseValue _
  obtain ⟨B₁, Q₁, readNormalized⟩ := oneSection
  have read₁ (x : Fin n → ZMod 2) : f (Fin.cons 1 x) = Q₁ x + f (Fin.cons 1 0) :=
    eq_add_of_sub_eq (readNormalized x).symm
  have m₀ (x y : Fin n → ZMod 2) :
      f (Fin.cons 0 (x + y)) - f (Fin.cons 0 x) - f (Fin.cons 0 y) + f (Fin.cons 0 0) =
        evenLift (B₀ x y) := by
    rw [← read₀, ← read₀, ← read₀, ← read₀, Q₀.map_zero, Q₀.polar]
    abel
  have m₁ (x y : Fin n → ZMod 2) :
      f (Fin.cons 1 (x + y)) - f (Fin.cons 1 x) - f (Fin.cons 1 y) + f (Fin.cons 1 0) =
        evenLift (B₁ x y) := by
    rw [read₁ (x + y), read₁ x, read₁ y, Q₁.polar]
    abel
  let basis := Pi.basisFun (ZMod 2) (Fin n)
  have same : B₁ = B₀ := by
    apply basis.ext
    intro i
    apply basis.ext
    intro j
    apply evenLift_injective
    obtain ⟨omitted, notI, notJ⟩ := third_coordinate large i j
    obtain ⟨D, sectionPhase, sectionValue⟩ := zeroSections omitted.succ
    let u : Fin n → ZMod 2 := booleanBasisVector i
    let v : Fin n → ZMod 2 := booleanBasisVector j
    let head (b : ZMod 2) : booleanZeroCoordinate omitted.succ := ⟨Fin.cons b 0, rfl⟩
    let left : booleanZeroCoordinate omitted.succ := ⟨Fin.cons 0 u, by
      change u omitted = 0
      simp [u, booleanBasisVector, Pi.single_eq_of_ne notI]⟩
    let right : booleanZeroCoordinate omitted.succ := ⟨Fin.cons 0 v, by
      change v omitted = 0
      simp [v, booleanBasisVector, Pi.single_eq_of_ne notJ]⟩
    have full (b : ZMod 2) : (head b + left + right).val = Fin.cons b (u + v) := by
      funext s
      refine Fin.cases ?_ (fun k => ?_) s
      · change b + 0 + 0 = b
        simp
      · change (0 : ZMod 2) + u k + v k = u k + v k
        rw [zero_add]
    have first (b : ZMod 2) : (head b + left).val = Fin.cons b u := by
      funext s
      refine Fin.cases ?_ (fun k => ?_) s
      · change b + 0 = b
        simp
      · change (0 : ZMod 2) + u k = u k
        rw [zero_add]
    have last (b : ZMod 2) : (head b + right).val = Fin.cons b v := by
      funext s
      refine Fin.cases ?_ (fun k => ?_) s
      · change b + 0 = b
        simp
      · change (0 : ZMod 2) + v k = v k
        rw [zero_add]
    have sectionReading (b : ZMod 2) :
        f (Fin.cons b (u + v)) - f (Fin.cons b u) - f (Fin.cons b v) + f (Fin.cons b 0) =
          evenLift (D left right) := by
      have reading := mod_four_rectangle sectionPhase (head b) left right
      simpa only [sectionValue, full, first, last, show (head b).val = Fin.cons b (0 : Fin n → ZMod 2) from rfl]
        using reading
    have coeff : evenLift (B₁ u v) = evenLift (B₀ u v) :=
      (m₁ u v).symm.trans ((sectionReading 1).trans ((sectionReading 0).symm.trans (m₀ u v)))
    simpa only [basis, Pi.basisFun_apply, u, v, booleanBasisVector] using coeff
  subst B₁
  obtain ⟨difference, linearValue⟩ := commonPolar_evenLinearDifference Q₀ Q₁
  let tail := tailLinear n
  let first := affineCoordinateLinear (0 : Fin (n + 1))
  let unary := affineUnaryPhase (f (Fin.cons 1 0)) first
  let cross := affineCrossPhase 1 first (difference.comp tail)
  let whole := ((Q₀.pullback tail).add unary).add cross
  refine ⟨_, whole, fun x => ?_⟩
  have firstCases : x 0 = 0 ∨ x 0 = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x 0)
  have compute :
      whole x = Q₀ (Fin.tail x) + f (Fin.cons 1 0) * z4OfF2 (x 0) +
        evenLift (x 0 * difference (Fin.tail x)) := by
    simp [whole, unary, cross, tail, tailLinear, first, affineCoordinateLinear]
    rfl
  rw [compute]
  rcases firstCases with atZero | atOne
  · rw [atZero, z4OfF2_zero, mul_zero, add_zero, zero_mul, evenLift_zero, add_zero, read₀]
    rw [← atZero, Fin.cons_self_tail]
  · rw [atOne, z4OfF2_one, mul_one, one_mul, linearValue]
    have word : Fin.cons 1 (Fin.tail x) = x := by rw [← atOne, Fin.cons_self_tail]
    calc
      _ = Q₁ (Fin.tail x) + f (Fin.cons 1 0) := by abel
      _ = f (Fin.cons 1 (Fin.tail x)) := (read₁ _).symm
      _ = f x := congrArg f word

/-- A normalized mod-four table on at most one free coordinate is
always quadratic. -/
theorem exists_booleanModFourQuadratic_of_atMostOneCoordinate
    {n : ℕ} (small : n ≤ 1) (f : (Fin n → ZMod 2) → ZMod 4) (vacuum : f 0 = 0) :
    ∃ (B : BilinForm (ZMod 2) (Fin n → ZMod 2)) (Q : BooleanModFourQuadratic B), ∀ x, Q x = f x := by
  interval_cases n
  · let Q : BooleanModFourQuadratic (0 : BilinForm (ZMod 2) (Fin 0 → ZMod 2)) := {
      toFun := fun _ => 0
      polar := by simp }
    refine ⟨0, Q, fun x => ?_⟩
    have empty : x = 0 := funext fun i => i.elim0
    change 0 = f x
    rw [empty, vacuum]
  · let top : Fin 1 → ZMod 2 := fun _ => 1
    let Q := affineUnaryPhase (f top) (affineCoordinateLinear (0 : Fin 1))
    refine ⟨_, Q, fun x => ?_⟩
    have constant : x = fun _ => x 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    change f top * z4OfF2 (x 0) = f x
    rcases (show ∀ bit : ZMod 2, bit = 0 ∨ bit = 1 by decide) (x 0) with zero | one
    · have xZero : x = 0 := constant.trans (funext fun _ => zero)
      rw [zero, z4OfF2_zero, mul_zero, xZero, vacuum]
    · have xTop : x = top := constant.trans (funext fun _ => one)
      rw [one, z4OfF2_one, mul_one, xTop]

/-- A normalized table on two free bits is a mod-four quadratic
exactly when its mixed coefficient is even. -/
theorem exists_booleanModFourQuadratic_twoCoordinates_iff
    (f : (Fin 2 → ZMod 2) → ZMod 4) (vacuum : f 0 = 0) :
    (∃ (B : BilinForm (ZMod 2) (Fin 2 → ZMod 2)) (Q : BooleanModFourQuadratic B),
      ∀ x, Q x = f x) ↔
    ∃ bit : ZMod 2, f ![1,1] = f ![1,0] + f ![0,1] + evenLift bit := by
  constructor
  · rintro ⟨B, Q, values⟩
    let left : Fin 2 → ZMod 2 := ![1,0]
    let right : Fin 2 → ZMod 2 := ![0,1]
    refine ⟨B left right, ?_⟩
    have sum : left + right = ![1,1] := by decide
    have polar := Q.polar left right
    rw [values, values, values, sum] at polar
    exact polar
  · rintro ⟨bit, mixed⟩
    let left := affineCoordinateLinear (0 : Fin 2)
    let right := affineCoordinateLinear (1 : Fin 2)
    let Q := ((affineUnaryPhase (f ![1,0]) left).add (affineUnaryPhase (f ![0,1]) right)).add
      (affineCrossPhase bit left right)
    refine ⟨_, Q, fun x => ?_⟩
    have read :
        Q x = f ![1,0] * z4OfF2 (x 0) + f ![0,1] * z4OfF2 (x 1) +
          evenLift (bit * x 0 * x 1) := by
      simp [Q, left, right, affineCoordinateLinear]
    rw [read]
    have row : x = ![x 0,x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [row]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases (x 0) with bit₀ | bit₀ <;> rcases cases (x 1) with bit₁ | bit₁ <;>
      simp only [bit₀, bit₁, z4OfF2_zero, z4OfF2_one, mul_zero, mul_one,
        evenLift_zero, zero_add, add_zero]
    · have allZero : (![0,0] : Fin 2 → ZMod 2) = 0 := by decide
      rw [allZero, vacuum]
    · exact mixed.symm

end

end SymPlGH.Core
