module

public import SymPlGH.Problem.PoleBridgeGeometry
public import SymPlGH.Problem.PoleBridgeKernel
public import SymPlGH.Problem.TypedSourceMark
public import PlanarHom.TypedGadgetAppendColoredReduction

/-!
# Fielded value of the marked pole bridge

The pole vertices use the column domain and have no ordinary mark.
Each private row vertex uses the row domain and carries the unary
power. For a positive exponent the finite sum reduces exactly to
the support of this unary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal PlanarHom.PrescribedDomains
open PlanarHom.TypedGadgetAppend
open scoped Matrix ComplexConjugate

variable {C K : Type} [Fintype C] [Field K]
variable {b dt : ℕ}

/-- The two poles and the two private row colours in their numbered
order in the plane bridge. -/
def poleBridgeTags (rowTag colTag : Fin dt) : Fin 4 → Fin dt :=
  ![colTag, colTag, rowTag, rowTag]

/-- The last label agrees with the positive edge table with a fixed
power of the unary at its ordered source. -/
def poleBridgeLabels {L : Type} (original inverse marked : L) : Fin 8 → L :=
  ![original, inverse, inverse, original, marked, inverse, inverse, marked]

private def poleBridgeColouringEquiv (D : Fin dt → Set C) (rowTag colTag : Fin dt) :
    {η : Fin 4 → C // Allowed D (poleBridgeTags rowTag colTag) η} ≃
      (D rowTag × D rowTag) × (D colTag × D colTag) where
  toFun η := ((⟨η.val 2, η.property 2⟩, ⟨η.val 3, η.property 3⟩),
    (⟨η.val 0, η.property 0⟩, ⟨η.val 1, η.property 1⟩))
  invFun p := ⟨![p.2.1.val, p.2.2.val, p.1.1.val, p.1.2.val], by
    intro j
    fin_cases j
    · exact p.2.1.property
    · exact p.2.2.property
    · exact p.1.1.property
    · exact p.1.2.property⟩
  left_inv η := Subtype.ext (funext (fun j => by fin_cases j <;> rfl))
  right_inv _ := rfl

def poleBridgeTerm (A V : Matrix C C K) (u : C → K) (k : ℕ)
    (x y z t a d : C) : K :=
  A x a * V x d * V y a * A y d * (A z a * u z ^ k) * V z d * V t a * (A t d * u t ^ k)

/-- The literal finite assignment sum for the marked bridge over the
full row and column domains. -/
def poleBridgeFieldValue (A V : Matrix C C K) (u : C → K)
    (row col : Set C) [DecidablePred (· ∈ row)] [DecidablePred (· ∈ col)]
    (k : ℕ) : Matrix C C K :=
  fun x y => ∑ zt : row × row, ∑ ab : col × col,
    poleBridgeTerm A V u k x y zt.1.val zt.2.val ab.1.val ab.2.val

/-- The fielded value is computed by the cofacial graph with both
ordinary unary powers on its private row vertices. -/
theorem poleBridgeGraph_value
    (M : Fin b → Matrix C C K) (D : Fin dt → Set C)
    (rowTag colTag : Fin dt) [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    (original inverse marked : Fin b)
    (u : C → K) (k : ℕ)
    (mark : M marked = SymPlGH.TypedSourceMark.sourcePower (M original) u k)
    (x y : C) :
    coloredDomainInteraction poleBridgeGraph (poleBridgeLabels original inverse marked)
      (poleBridgeTags rowTag colTag) M D x y =
      poleBridgeFieldValue (M original) (M inverse) u (D rowTag) (D colTag) k x y := by
  classical
  let f (η : Fin 4 → C) : K := ∏ i : Fin 8,
    M (poleBridgeLabels original inverse marked i)
      (TwoTerminal.extend x y η (poleBridgeGraph.src i))
      (TwoTerminal.extend x y η (poleBridgeGraph.dst i))
  let tag := poleBridgeTags rowTag colTag
  have filtered : coloredDomainInteraction poleBridgeGraph
      (poleBridgeLabels original inverse marked) tag M D x y =
        ∑ η : {η : Fin 4 → C // Allowed D tag η}, f η.val := by
    change (∑ η : Fin 4 → C, (∏ j, indicator (D (tag j)) (η j)) * f η) = _
    calc
      _ = ∑ η : Fin 4 → C, f η * ∏ j, indicator (D (tag j)) (η j) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := by
        convert (sum_restricted_eq_indicators D tag f).symm using 2 <;> ext η <;> simp
  let term (p : (D rowTag × D rowTag) × (D colTag × D colTag)) :=
    poleBridgeTerm (M original) (M inverse) u k x y p.1.1.val p.1.2.val p.2.1.val p.2.2.val
  change _ = ∑ zt : D rowTag × D rowTag, ∑ ab : D colTag × D colTag, term (zt, ab)
  rw [filtered, ← Fintype.sum_prod_type term]
  apply Fintype.sum_equiv (poleBridgeColouringEquiv D rowTag colTag)
  intro η
  have src := fun i : Fin 8 => (poleBridgeGraph_ends i).1
  have dst := fun i : Fin 8 => (poleBridgeGraph_ends i).2
  simp only [f, src, dst, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change M original x (η.val 0) * (M inverse x (η.val 1) *
    (M inverse y (η.val 0) * (M original y (η.val 1) *
    (M marked (η.val 2) (η.val 0) * (M inverse (η.val 2) (η.val 1) *
    (M inverse (η.val 3) (η.val 0) * M marked (η.val 3) (η.val 1))))))) =
      poleBridgeTerm (M original) (M inverse) u k x y
        (η.val 2) (η.val 3) (η.val 0) (η.val 1)
  rw [mark]
  unfold poleBridgeTerm SymPlGH.TypedSourceMark.sourcePower
  ac_rfl

private theorem sum_supported_row_pair (row : Set C) [DecidablePred (· ∈ row)]
    (u : C → K) (f : row × row → K)
    (zero : ∀ p : row × row, (u p.1.val = 0 ∨ u p.2.val = 0) → f p = 0)
    {n : ℕ} (e : Fin n ≃ {i : C // i ∈ row ∧ u i ≠ 0}) :
    (∑ p : row × row, f p) = ∑ p : Fin n × Fin n,
      f (⟨(e p.1).val, (e p.1).property.1⟩, ⟨(e p.2).val, (e p.2).property.1⟩) := by
  classical
  let active (p : row × row) : Prop := u p.1.val ≠ 0 ∧ u p.2.val ≠ 0
  have restricted := Fintype.sum_subtype_add_sum_subtype active f
  have extinct : (∑ p : {p // ¬active p}, f p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    apply zero
    by_cases left : u p.val.1.val = 0
    · exact Or.inl left
    · exact Or.inr (not_not.mp (fun right => p.property ⟨left, right⟩))
  rw [extinct, add_zero] at restricted
  rw [← restricted]
  let label (i : Fin n) : row := ⟨(e i).val, (e i).property.1⟩
  let ed : (Fin n × Fin n) ≃ {p : row × row // active p} := {
    toFun p := ⟨(label p.1, label p.2), (e p.1).property.2, (e p.2).property.2⟩
    invFun p := (e.symm ⟨p.val.1.val, p.val.1.property, p.property.1⟩,
      e.symm ⟨p.val.2.val, p.val.2.property, p.property.2⟩)
    left_inv p := by simp [label]
    right_inv p := by
      apply Subtype.ext
      have h (j : {i : C // i ∈ row ∧ u i ≠ 0}) : label (e.symm j) = ⟨j.val, j.property.1⟩ := by
        simp [label]
      exact Prod.ext (h _) (h _) }
  exact (Fintype.sum_equiv ed _ _ (fun _ => rfl)).symm

/-- The exact-field bridge equals the real pole kernel on the
positive unary support. Flatness is used only to identify the
supplied inverse label with complex conjugation. -/
theorem embed_poleBridgeFieldValue_eq
    (A V : Matrix C C K) (u : C → K)
    (row col : Set C) [DecidablePred (· ∈ row)] [DecidablePred (· ∈ col)]
    (embed : K →+* ℂ)
    {n k : ℕ} (positive_power : 0 < k)
    (e : Fin n ≃ {i : C // i ∈ row ∧ u i ≠ 0}) (w : Fin n → ℝ)
    (weight : ∀ i, embed (u (e i).val) = (w i : ℂ))
    (inverse : ∀ (i : row) (a : col), embed (V i.val a.val) = conj (embed (A i.val a.val)))
    (x y : Fin n) :
    let A' : Matrix (Fin n) col ℂ := fun i a => embed (A (e i).val a.val)
    embed (poleBridgeFieldValue A V u row col k (e x).val (e y).val) =
      (poleBridgeKernel A' w k x y : ℂ) := by
  classical
  let A' : Matrix (Fin n) col ℂ := fun i a => embed (A (e i).val a.val)
  let x' := (e x).val
  let y' := (e y).val
  let f (p : row × row) : K := ∑ ab : col × col,
    poleBridgeTerm A V u k x' y' p.1.val p.2.val ab.1.val ab.2.val
  have zero (p : row × row) (hp : u p.1.val = 0 ∨ u p.2.val = 0) : f p = 0 := by
    rcases hp with left | right
    · have hz : u p.1.val ^ k = 0 := by rw [left, zero_pow positive_power.ne']
      simp only [f, poleBridgeTerm, hz, mul_zero, zero_mul, Finset.sum_const_zero]
    · have hz : u p.2.val ^ k = 0 := by rw [right, zero_pow positive_power.ne']
      simp only [f, poleBridgeTerm, hz, mul_zero, Finset.sum_const_zero]
  change embed (∑ p : row × row, f p) = _
  rw [sum_supported_row_pair row u f zero e, map_sum]
  unfold poleBridgeKernel
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  let z := p.1
  let t := p.2
  have quadratic :
      (Complex.normSq (poleQuartic A' x y z t) : ℂ) = ∑ ab : col × col,
        (A' x ab.1 * conj (A' y ab.1) * A' z ab.1 * conj (A' t ab.1)) *
        conj (A' x ab.2 * conj (A' y ab.2) * A' z ab.2 * conj (A' t ab.2)) := by
    unfold poleQuartic
    rw [← Complex.mul_conj, map_sum, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  change embed (∑ ab : col × col,
    poleBridgeTerm A V u k x' y' (e z).val (e t).val ab.1.val ab.2.val) =
      ↑((w z) ^ k * (w t) ^ k * Complex.normSq (poleQuartic A' x y z t))
  rw [map_sum, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    quadratic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab _
  have inv (i : Fin n) (a : col) : embed (V (e i).val a.val) = conj (A' i a) :=
    inverse ⟨(e i).val, (e i).property.1⟩ a
  simp only [poleBridgeTerm, x', y', map_mul, map_pow, inv, weight, Complex.conj_conj]
  change A' x ab.1 * conj (A' x ab.2) * conj (A' y ab.1) * A' y ab.2 *
      (A' z ab.1 * (w z : ℂ) ^ k) * conj (A' z ab.2) * conj (A' t ab.1) *
      (A' t ab.2 * (w t : ℂ) ^ k) = _
  ac_rfl

end SymPlGH.TwoSorted
