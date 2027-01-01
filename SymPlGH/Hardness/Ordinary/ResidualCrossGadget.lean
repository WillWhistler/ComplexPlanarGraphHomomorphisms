module

public import SymPlGH.Hardness.Ordinary.OuterSwap
public import SymPlGH.Hardness.Ordinary.ResidualCrossings

/-!
# The width-two `O/O` crossing atom

The right atom of the `O/O` crossing on two strands, read on the boundary
`o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃` (outer and base strands interleaved). Let `H` be a
complex Hadamard matrix, `X` an equivalence with classes of `a` colours and
`E = D(X)` with classes of `e` colours, as in `OuterSwap`.

The internal graph has nineteen private vertices and thirty-two edges:

* a projected square on `v₀, v₁, v₂, v₃` (edges `H(v₀v₁)`, `H̄(v₂v₁)`,
  `H(v₂v₃)`, `H̄(v₀v₃)`), with an `E`-edge `o₀ v₀` and, for `t < 3`, an
  `E`-edge from a junction `w_t` to `v_{t+1}`;
* for `t < 3` a base/outer square on `x_t, y_t, x'_t, y'_t` (edges
  `H(x y)`, `H̄(x' y)`, `H(x' y')`, `H̄(x y')`) with `X`-edges `b_t x_t` and
  `b_{t+1} x'_t` and `E`-edges `o_{t+1} y_t` and `w_t y'_t`.

Results:

* `crossOOGraph`: the value of this graph with the eight ports as free
  colours, the sum over the private vertices of the product of the edge
  weights.
* `crossOOGraph_eq_gadget`: the same value grouped as the projected square
  glued at the junctions to three base/outer squares.
* `crossOOGraph_eq`: the value is
  `a⁷ e¹² [o₀ ~E o₂][o₁ ~E o₃][b₀ ~X b₁][b₁ ~X b₂][b₂ ~X b₃]`.
* `crossOOGraph_normalised`: multiplied by `a⁻⁷ e⁻¹²`, the diagonal entries of
  seven `X`-class averages and twelve `E`-class averages
  (`matrixClassAverage_self`), it is exactly the crossing table
  `[o₀ ~E o₂][o₁ ~E o₃]` times the block factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix ComplexConjugate Classical

variable {ι : Type} [Fintype ι]

/-- The weight of an edge carrying the indicator of an equivalence. -/
def edgeInd (S : Setoid ι) (u v : ι) : ℂ := if S.r u v then 1 else 0

/-- The alternating four-cycle `H, H̄, H, H̄` on the vertices `r 0, …, r 3`. -/
def squareW (H : Matrix ι ι ℂ) (r : Fin 4 → ι) : ℂ :=
  H (r 0) (r 1) * conj (H (r 2) (r 1)) * (H (r 2) (r 3) * conj (H (r 0) (r 3)))

/-- The edges at the projected square: `E`-edges `o₀ v₀` and `w_t v_{t+1}`
and the alternating four-cycle on `v`. -/
def crossOOCentre (H : Matrix ι ι ℂ) (E : Setoid ι) (o₀ : ι) (w : Fin 3 → ι)
    (v : Fin 4 → ι) : ℂ :=
  edgeInd E o₀ (v 0) * (∏ t : Fin 3, edgeInd E (w t) (v t.succ)) * squareW H v

/-- The edges at a base/outer square on `r = (x, y, x', y')`: `X`-edges
`b x` and `b' x'`, `E`-edges `k y` and `w y'`, and the alternating
four-cycle. -/
def crossOOSide (H : Matrix ι ι ℂ) (X E : Setoid ι) (b k b' w : ι) (r : Fin 4 → ι) : ℂ :=
  edgeInd X b (r 0) * edgeInd E k (r 1) * edgeInd X b' (r 2) * edgeInd E w (r 3) * squareW H r

/-- **The internal graph of the width-two `O/O` crossing** with the outer
ports `o` and the base ports `b` as free colours: junctions `w`, projected
square `v`, base/outer squares `q t`. -/
def crossOOGraph (H : Matrix ι ι ℂ) (X E : Setoid ι) (o b : Fin 4 → ι) : ℂ :=
  ∑ w : Fin 3 → ι, ∑ v : Fin 4 → ι, ∑ q : Fin 3 → Fin 4 → ι,
    crossOOCentre H E (o 0) w v *
      ∏ t : Fin 3, crossOOSide H X E (b t.castSucc) (o t.succ) (b t.succ) (w t) (q t)

/-- The crossing as the projected square glued at three junctions to three
base/outer squares. -/
def crossOOGadget (H : Matrix ι ι ℂ) (X E : Setoid ι) (o b : Fin 4 → ι) : ℂ :=
  ∑ w₀, ∑ w₁, ∑ w₂, projectedSquare H E (o 0) w₀ w₁ w₂ *
    (baseOuterSquare H X E (b 0) (o 1) (b 1) w₀ * baseOuterSquare H X E (b 1) (o 2) (b 2) w₁ *
      baseOuterSquare H X E (b 2) (o 3) (b 3) w₂)

/-- A sum over `Fin 3 → α` is a triple sum over the entries. -/
theorem sum_fun_three {α : Type} [Fintype α] (f : (Fin 3 → α) → ℂ) :
    ∑ v, f v = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  let eq : (Fin 3 → α) ≃ α × α × α :=
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [Fintype.sum_equiv eq f (fun t => f ![t.1, t.2.1, t.2.2]) (fun v => by
    congr 1; funext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

/-- A sum over `Fin 4 → α` is a fourfold sum over the entries. -/
alias sum_fun_four := SymPlGH.Hardness.Ordinary.NoPump.sum_fin4

/-- Summing the projected-square vertices gives `projectedSquare`. -/
theorem sum_crossOOCentre (H : Matrix ι ι ℂ) (E : Setoid ι) (o₀ : ι) (w : Fin 3 → ι) :
    ∑ v, crossOOCentre H E o₀ w v = projectedSquare H E o₀ (w 0) (w 1) (w 2) := by
  rw [sum_fun_four]
  unfold projectedSquare
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  simp only [crossOOCentre, squareW, Fin.prod_univ_three, edgeInd, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  have h3 : (2 : Fin 3).succ = 3 := rfl
  rw [h3, Matrix.cons_val_three]
  by_cases h1 : E.r o₀ a <;> by_cases h2 : E.r (w 1) c <;> by_cases h4 : E.r (w 0) b <;>
    by_cases h5 : E.r (w 2) d <;> simp [h1, h2, h4, h5]

/-- Summing the vertices of a base/outer square gives `baseOuterSquare`. -/
theorem sum_crossOOSide (H : Matrix ι ι ℂ) (X E : Setoid ι) (b k b' w : ι) :
    ∑ r, crossOOSide H X E b k b' w r = baseOuterSquare H X E b k b' w := by
  rw [sum_fun_four]
  unfold baseOuterSquare
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => ?_
  simp only [crossOOSide, squareW, edgeInd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  by_cases h1 : X.r b x <;> by_cases h2 : X.r b' x' <;> by_cases h4 : E.r k y <;>
    by_cases h5 : E.r w y' <;> simp [h1, h2, h4, h5]

/-- **The graph is the glued gadget.** -/
theorem crossOOGraph_eq_gadget (H : Matrix ι ι ℂ) (X E : Setoid ι) (o b : Fin 4 → ι) :
    crossOOGraph H X E o b = crossOOGadget H X E o b := by
  have hw : ∀ w : Fin 3 → ι, (∑ v : Fin 4 → ι, ∑ q : Fin 3 → Fin 4 → ι,
      crossOOCentre H E (o 0) w v *
        ∏ t : Fin 3, crossOOSide H X E (b t.castSucc) (o t.succ) (b t.succ) (w t) (q t)) =
      projectedSquare H E (o 0) (w 0) (w 1) (w 2) *
        (baseOuterSquare H X E (b 0) (o 1) (b 1) (w 0) *
          baseOuterSquare H X E (b 1) (o 2) (b 2) (w 1) *
          baseOuterSquare H X E (b 2) (o 3) (b 3) (w 2)) := by
    intro w
    simp_rw [← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (t : Fin 3) (r : Fin 4 → ι) =>
      crossOOSide H X E (b t.castSucc) (o t.succ) (b t.succ) (w t) r), ← Finset.sum_mul,
      sum_crossOOCentre]
    simp_rw [sum_crossOOSide]
    rw [Fin.prod_univ_three]
    rfl
  unfold crossOOGraph crossOOGadget
  simp_rw [hw]
  rw [sum_fun_three]
  rfl

/-- Two classes meeting at a summed vertex. -/
theorem sum_edgeInd_pair (S : Setoid ι) (e : ℕ) (wS : ClassAverageWidth S e) (u u' : ι) :
    ∑ w, edgeInd S u w * edgeInd S u' w = if S.r u u' then (e : ℂ) else 0 := by
  by_cases h : S.r u u'
  · rw [ite_eq_left h]
    have t : ∀ w, edgeInd S u w * edgeInd S u' w = if S.r u w then 1 else 0 := by
      intro w
      unfold edgeInd
      by_cases hw : S.r u w
      · simp [hw, S.trans (S.symm h) hw]
      · simp [hw]
    simp_rw [t]
    rw [Finset.sum_boole]
    have := wS u
    unfold matrixAverageClass at this
    rw [← this]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun w _ => ?_
    unfold edgeInd
    by_cases hw : S.r u w
    · have hw' : ¬ S.r u' w := fun h' => h (S.trans hw (S.symm h'))
      simp [hw']
    · simp [hw]

/-- The indicator of a conjunction is the product of the indicators. -/
theorem ite_and_eq (p q : Prop) [Decidable p] [Decidable q] (c : ℂ) :
    (if p ∧ q then c else 0) = (if p then 1 else 0) * (if q then 1 else 0) * c := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- A triple sum of `K f(y) g(x, z)` factors. -/
theorem sum_three_split (K : ℂ) (f : ι → ℂ) (g : ι → ι → ℂ) :
    ∑ x, ∑ y, ∑ z, K * f y * g x z = K * (∑ y, f y) * ∑ x, ∑ z, g x z := by
  rw [Finset.sum_comm]
  have e1 : ∀ y, ∑ x, ∑ z, K * f y * g x z = K * f y * ∑ x, ∑ z, g x z := fun y => by
    simp_rw [Finset.mul_sum]
  simp_rw [e1]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

section Hadamard

variable [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- **The value of the width-two `O/O` crossing**:
`a⁷ e¹² [o₀ ~E o₂][o₁ ~E o₃][b₀ ~X b₁][b₁ ~X b₂][b₂ ~X b₃]`. -/
theorem crossOOGraph_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (incl : X ≤ hadamardColumnDual H hH X) (o b : Fin 4 → ι) :
    crossOOGraph H X (hadamardColumnDual H hH X) o b =
      if (hadamardColumnDual H hH X).r (o 0) (o 2) ∧ (hadamardColumnDual H hH X).r (o 1) (o 3) ∧
        X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then
        (a : ℂ) ^ 7 * (e : ℂ) ^ 12 else 0 := by
  rw [crossOOGraph_eq_gadget]
  unfold crossOOGadget
  simp_rw [projectedSquare_eq hH X a e wX wE sat incl, baseOuterSquare_eq hH X a e wX wE sat]
  set E := hadamardColumnDual H hH X with hE
  set K : ℂ := if X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then
    (e : ℂ) ^ 9 * (a : ℂ) ^ 7 else 0 with hK
  have pt : ∀ w₀ w₁ w₂ : ι,
      (if E.r (o 0) w₁ ∧ E.r w₀ w₂ then (e : ℂ) ^ 2 * a * e else 0) *
        ((if X.r (b 0) (b 1) ∧ E.r (o 1) w₀ then (e : ℂ) ^ 2 * a * a else 0) *
          (if X.r (b 1) (b 2) ∧ E.r (o 2) w₁ then (e : ℂ) ^ 2 * a * a else 0) *
          (if X.r (b 2) (b 3) ∧ E.r (o 3) w₂ then (e : ℂ) ^ 2 * a * a else 0)) =
      K * (edgeInd E (o 0) w₁ * edgeInd E (o 2) w₁) *
        (edgeInd E (o 1) w₀ * (edgeInd E (o 3) w₂ * edgeInd E w₀ w₂)) := by
    intro w₀ w₁ w₂
    simp only [hK, ite_and_eq, edgeInd]
    ring
  simp_rw [pt]
  rw [sum_three_split]
  rw [sum_edgeInd_pair E e wE]
  have inner : ∀ w₀, ∑ w₂, edgeInd E (o 1) w₀ * (edgeInd E (o 3) w₂ * edgeInd E w₀ w₂) =
      (e : ℂ) * (edgeInd E (o 1) w₀ * edgeInd E (o 3) w₀) := by
    intro w₀
    rw [← Finset.mul_sum, sum_edgeInd_pair E e wE]
    unfold edgeInd
    by_cases h : E.r (o 3) w₀ <;> simp [h]
  simp_rw [inner]
  rw [← Finset.mul_sum, sum_edgeInd_pair E e wE]
  simp only [hK]
  by_cases h1 : E.r (o 0) (o 2) <;> by_cases h2 : E.r (o 1) (o 3) <;>
    by_cases h3 : X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3)
  all_goals simp only [h1, h2, h3, ite_true, ite_false, true_and, false_and, and_false,
    mul_zero, zero_mul]
  ring

omit [DecidableEq ι] in
/-- The width of a nonempty relation is nonzero. -/
theorem width_ne_zero (S : Setoid ι) (w : ℕ) (wS : ClassAverageWidth S w) (i : ι) : w ≠ 0 := by
  rw [← wS i]
  exact Finset.card_ne_zero.mpr ⟨i, (mem_matrixAverageClass S).mpr (S.refl i)⟩

/-- **The normalised crossing**: with the factor `a⁻⁷ e⁻¹²` the value is
exactly the crossing table `[o₀ ~E o₂][o₁ ~E o₃]` times the block factor
`[b₀ ~X b₁][b₁ ~X b₂][b₂ ~X b₃]`. -/
theorem crossOOGraph_normalised (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (incl : X ≤ hadamardColumnDual H hH X) (o b : Fin 4 → ι) :
    ((a : ℂ)⁻¹) ^ 7 * ((e : ℂ)⁻¹) ^ 12 * crossOOGraph H X (hadamardColumnDual H hH X) o b =
      if (hadamardColumnDual H hH X).r (o 0) (o 2) ∧ (hadamardColumnDual H hH X).r (o 1) (o 3) ∧
        X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then 1 else 0 := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero X a wX (o 0)
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero _ e wE (o 0)
  rw [crossOOGraph_eq hH X a e wX wE sat incl]
  split_ifs
  · field_simp
  · simp

end Hadamard

end SymPlGH.Hardness.Ordinary.Outer
