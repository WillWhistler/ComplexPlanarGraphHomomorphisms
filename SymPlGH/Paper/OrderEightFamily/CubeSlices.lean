module

public import SymPlGH.Paper.OrderEightFamily.Reject

/-!
# Evaluating the cube gadgets by successive contraction

The value of a cube gadget at fixed terminals is computed rung by rung: the state of the ladder
with its first two terminals fixed is a function of two colours, and each step of the ladder
contracts it with one new rung. Writing each state as an explicit table keeps every evaluation
small.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

variable {C K : Type} [Fintype C] [CommRing K] (M : Matrix C C K)

/-- One ladder step applied to a state `T` given as a function of the last two terminals. -/
def ladderSlice (T : C → C → K) (a b e l₀ l₁ : ℕ) (u w : C) : K :=
  ∑ t₀, (∑ t₁, T t₁ t₀ * (M t₁ u ^ b * M u u ^ l₁)) * (M u w ^ e * M t₀ w ^ a * M w w ^ l₀)

theorem ladderValue_slice {f : (Fin 4 → C) → K} {p₀ p₁ : C} {T : C → C → K}
    (h : ∀ t₁ t₀, f ![p₀, p₁, t₁, t₀] = T t₁ t₀) (a b e l₀ l₁ : ℕ) (u w : C) :
    ladderValue M f a b e l₀ l₁ ![p₀, p₁, u, w] = ladderSlice M T a b e l₀ l₁ u w := by
  simp only [ladderValue, ladderSlice, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, h]
  rfl

/-- A table of values of two colours of `Fin n`. -/
def tab {n : ℕ} (L : List GaussianInt) (u w : Fin n) : GaussianInt := L.getD (n * u.val + w.val) 0

/-- A table of values of three colours of `Fin n`. -/
def tab3 {n : ℕ} (L : List GaussianInt) (v u w : Fin n) : GaussianInt :=
  L.getD (n * n * v.val + n * u.val + w.val) 0

theorem cubeAdjacentValue_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) GaussianInt) (l : ℕ)
    (x₀ x₁ : Fin n) (L₁ L₂ : List GaussianInt)
    (h₁ : ∀ u w, ladderSlice G (fun t₁ t₀ => startValue G 1 1 1 l ![x₀, x₁, t₁, t₀]) 1 1 1 0 0 u w =
      tab L₁ u w)
    (h₂ : ∀ u w, ladderSlice G (tab L₁) 1 1 1 0 0 u w = tab L₂ u w) :
    cubeAdjacentValue G l ![x₀, x₁] = G x₀ x₁ * ladderSlice G (tab L₂) 1 1 0 0 0 x₁ x₀ := by
  have e₁ : ∀ t₁ t₀, ladderValue G (startValue G 1 1 1 l) 1 1 1 0 0 ![x₀, x₁, t₁, t₀] =
      tab L₁ t₁ t₀ := fun t₁ t₀ => (ladderValue_slice G (fun _ _ => rfl) _ _ _ _ _ _ _).trans (h₁ _ _)
  have e₂ : ∀ t₁ t₀, ladderValue G (ladderValue G (startValue G 1 1 1 l) 1 1 1 0 0) 1 1 1 0 0
      ![x₀, x₁, t₁, t₀] = tab L₂ t₁ t₀ :=
    fun t₁ t₀ => (ladderValue_slice G e₁ _ _ _ _ _ _ _).trans (h₂ _ _)
  simp only [cubeAdjacentValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ladderValue_slice G e₂]

theorem cubeFaceValue_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) GaussianInt) (x₀ x₁ : Fin n)
    (L₁ L₂ : List GaussianInt)
    (h₁ : ∀ v u w, ladderSlice G (fun t₁ t₀ => startValue G 1 1 1 0 ![x₀, v, t₁, t₀] * G x₀ v ^ 1)
      1 1 1 0 1 u w = tab3 L₁ v u w)
    (h₂ : ∀ v w, ladderSlice G (tab3 L₁ v) 1 1 3 0 0 x₁ w = tab L₂ v w) :
    cubeFaceValue G ![x₀, x₁] = ∑ v, ∑ w, tab L₂ v w * G w x₀ ^ 1 * G v x₁ ^ 3 := by
  have e₁ : ∀ v t₁ t₀, ladderValue G
      (fun p => startValue G 1 1 1 0 ![p 0, p 1, p 2, p 3] * G (p 0) (p 1) ^ 1) 1 1 1 0 1
      ![x₀, v, t₁, t₀] = tab3 L₁ v t₁ t₀ :=
    fun v t₁ t₀ => (ladderValue_slice G (fun _ _ => rfl) _ _ _ _ _ _ _).trans (h₁ _ _ _)
  simp only [cubeFaceValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [ladderValue_slice G (e₁ v), h₂]

end SymPlGH.Paper.OrderEightFamily
