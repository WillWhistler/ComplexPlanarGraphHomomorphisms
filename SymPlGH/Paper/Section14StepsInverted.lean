module

public import SymPlGH.Paper.Section14StepsBothLegs
public import SymPlGH.Paper.Section13CarriedPassage

/-!
# An induced passage, inverted (Lemma 14.28)

Let `c` be a passage of the wire `D` of the square classes through the colour wire `K` of a side,
between label wires (`IsLabelPassage`, a matrix from `D ⊗ K` to `K ⊗ D`), with the entries
`c_{J'J} = passageBlock c J' J`, projections of the colour wire. Its inverse `c⁻¹ = cᴴ` is a passage of
the colour through `D`. The *induced passage on the matrices* is
`ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}` (`induced`), and the map
`e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` from `D ⊗ Mat` to `Mat ⊗ D` is `invertedMap c`
(`invertedMap_mulVec`).

* `invertedMap_inverse` (**Lemma 14.28**): this map is the inverse of `T^D` formed with `c⁻¹`:
  `invertedMap c * T^D = 1` and `T^D * invertedMap c = 1`.
* `restriction_of_inverse` (**Lemma 14.28**, consequently): if the passage of the algebra of a side
  through the wire `D_c` is the inverse of the compression of the induced passage to the algebra (an
  isometry `ι` of the label wire into the matrices), then it is the restriction of `T^D` formed with
  `c⁻¹`; and the last assertion of Lemma 14.27 holds for these passages (`labelPassage_map_inverted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsInverted

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsBothLegs
open scoped Kronecker ComplexConjugate

variable {K D G X : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype G]
  [DecidableEq G] [Fintype X] [DecidableEq X]

/-- **The induced passage on the matrices**: `ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}`. -/
def induced (c : Matrix (K × D) (D × K) ℂ) (J' J : D) (Z : Matrix K K ℂ) : Matrix K K ℂ :=
  ∑ J'', passageBlock c J'' J * Z * passageBlock c J'' J'

/-- **The map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}`** from `D ⊗ Mat` to `Mat ⊗ D`, as a matrix. -/
def invertedMap (c : Matrix (K × D) (D × K) ℂ) : Matrix ((K × K) × D) (D × (K × K)) ℂ :=
  fun p q => ∑ J'', passageBlock c J'' q.1 p.1.1 q.2.1 * passageBlock c J'' p.2 q.2.2 p.1.2

/-- Three finite sums in the reverse order. -/
theorem sum3_rev {α β γ' M : Type} [Fintype α] [Fintype β] [Fintype γ'] [AddCommMonoid M]
    (f : α → β → γ' → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The map sends `e_J ⊗ Z` to `∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}`. -/
theorem invertedMap_mulVec (c : Matrix (K × D) (D × K) ℂ) (J : D) (Z : Matrix K K ℂ) (u w : K) (J' : D) :
    Matrix.mulVec (invertedMap c)
      (fun q : D × (K × K) => if q.1 = J then Z q.2.1 q.2.2 else (0 : ℂ)) ((u, w), J') =
      induced c J' J Z u w := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single J (fun J₁ _ h => by simp [h]) (by simp)]
  simp only [ite_true, induced, Matrix.sum_apply, Matrix.mul_apply, invertedMap, Finset.sum_mul]
  rw [sum3_rev]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Four finite sums, two over `α` and two over `β`, in another order. -/
theorem sum4_swap' {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] (f : α → α → β → β → M) :
    ∑ y, ∑ x, ∑ x₁, ∑ y₁, f y x x₁ y₁ = ∑ x₁, ∑ y₁, ∑ y, ∑ x, f y x x₁ y₁ := by
  calc _ = ∑ y, ∑ x₁, ∑ y₁, ∑ x, f y x x₁ y₁ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x₁, ∑ y, ∑ y₁, ∑ x, f y x x₁ y₁ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Products of sums, regrouped. -/
theorem regroup {α β : Type} [Fintype α] [Fintype β] (f g h k : α → β → ℂ) :
    ∑ x', ∑ z', (∑ a, f a x' * g a z') * (∑ b, h b x' * k b z') =
      ∑ a, ∑ b, (∑ x', f a x' * h b x') * (∑ z', g a z' * k b z') := by
  have l : ∀ x' z', (∑ a, f a x' * g a z') * (∑ b, h b x' * k b z') =
      ∑ a, ∑ b, (f a x' * h b x') * (g a z' * k b z') := fun x' z' => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r : ∀ a b, (∑ x', f a x' * h b x') * (∑ z', g a z' * k b z') =
      ∑ x', ∑ z', (f a x' * h b x') * (g a z' * k b z') := fun a b => Finset.sum_mul_sum _ _ _ _
  simp_rw [l, r]
  exact sum4_swap' (fun x' z' a b => (f a x' * h b x') * (g a z' * k b z'))

/-- The core identity: for an array `γ J' J` of matrices with orthogonal rows and columns, rows and columns
summing to one, and `γ_{J'J}ᵀ = γ_{JJ'}`, the composite of the two maps is the identity. -/
theorem inverse_core (γ : D → D → Matrix K K ℂ)
    (rowP : ∀ J' J J'', γ J' J * γ J' J'' = if J = J'' then γ J' J else 0)
    (colP : ∀ J J' J'', γ J' J * γ J'' J = if J' = J'' then γ J' J else 0)
    (rowS : ∀ J', ∑ J, γ J' J = 1) (colS : ∀ J, ∑ J', γ J' J = 1)
    (refl : ∀ J' J a b, γ J' J a b = γ J J' b a) (u w x z : K) (J₃ J : D) :
    ∑ J₁, ∑ x', ∑ z', (∑ J₄, γ J₄ J₁ u x' * γ J₄ J₃ z' w) * (∑ J₂, γ J₂ J₁ x' x * γ J J₂ z' z) =
      if u = x ∧ w = z ∧ J₃ = J then 1 else 0 := by
  have step1 : ∀ J₁, ∑ x', ∑ z', (∑ J₄, γ J₄ J₁ u x' * γ J₄ J₃ z' w) * (∑ J₂, γ J₂ J₁ x' x * γ J J₂ z' z) =
      ∑ J₄, γ J₄ J₁ u x * ∑ z', γ J₄ J₃ z' w * γ J J₄ z' z := fun J₁ => by
    rw [regroup (fun J₄ x' => γ J₄ J₁ u x') (fun J₄ z' => γ J₄ J₃ z' w) (fun J₂ x' => γ J₂ J₁ x' x)
      (fun J₂ z' => γ J J₂ z' z)]
    refine Finset.sum_congr rfl fun J₄ _ => ?_
    have e : ∀ J₂, (∑ x', γ J₄ J₁ u x' * γ J₂ J₁ x' x) = if J₄ = J₂ then γ J₄ J₁ u x else 0 := fun J₂ => by
      have := congrFun (congrFun (colP J₁ J₄ J₂) u) x
      rw [Matrix.mul_apply] at this
      rw [this]
      split_ifs <;> rfl
    simp_rw [e, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have step2 : ∀ J₄, ∑ z', γ J₄ J₃ z' w * γ J J₄ z' z = if J₃ = J then γ J₄ J z w else 0 := fun J₄ => by
    have := congrFun (congrFun (rowP J₄ J J₃) z) w
    rw [Matrix.mul_apply] at this
    have e : ((if J = J₃ then γ J₄ J else 0 : Matrix K K ℂ)) z w = if J₃ = J then γ J₄ J z w else 0 := by
      by_cases h : J = J₃
      · simp [h]
      · simp [h, Ne.symm h]
    rw [e] at this
    rw [← this]
    exact Finset.sum_congr rfl fun z' _ => by rw [refl J J₄ z' z, mul_comm]
  simp_rw [step1, step2]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have s1 : ∀ J₄, ∑ J₁, γ J₄ J₁ u x = if u = x then 1 else 0 := fun J₄ => by
    rw [← Matrix.sum_apply, rowS J₄, Matrix.one_apply]
  simp_rw [s1]
  by_cases h1 : u = x
  · simp only [h1, ite_true, one_mul, true_and]
    by_cases h3 : J₃ = J
    · simp only [h3, ite_true, and_true]
      rw [← Matrix.sum_apply, colS J, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    · simp [h3]
  · simp [h1]

/-- The coefficients of the inverse passage: `(c⁻¹)` has the entry `c_{J₂ J₁}(x', x)` of `c` at
`(J₁, J₂)` of its block `(x', x)`. -/
theorem passageBlock_inverse {c : Matrix (K × D) (D × K) ℂ} (hc : CheckerboardBlockProjections c)
    (x' x : K) (J₁ J₂ : D) : passageBlock cᴴ x' x J₁ J₂ = passageBlock c J₂ J₁ x' x := by
  have := congrFun (congrFun (hc.hermitian J₂ J₁) x') x
  exact this

/-- **Lemma 14.28 (an induced passage, inverted).** For a passage `c` of `D` through the colour wire of a
side, between label wires, the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed
with `c⁻¹ = cᴴ`. -/
theorem invertedMap_inverse {c : Matrix (K × D) (D × K) ℂ} (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c) :
    invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * invertedMap c = 1 := by
  have blocks := checkerboardBlockProjections_of_copyNatural c hc.iso hc.coiso hc.copyFirst
    (fun J => by
      ext a b
      simpa only [passageBlock, Matrix.sum_apply, Matrix.one_apply] using hc.units.first a J b)
  have reflect := probeExchange_reflection c hc.iso hc.coiso hc.copyFirst hc.copySecond
  have one : invertedMap c * bothLegs cᴴ = 1 := by
    ext ⟨⟨u, w⟩, J₃⟩ ⟨⟨x, z⟩, J⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, bothLegs_apply, invertedMap, Matrix.mul_apply, passageBlock_inverse blocks]
    rw [inverse_core (fun J' J => passageBlock c J' J) blocks.rowProduct
      (fun J J' J'' => blocks.columnProduct J J' J'') blocks.rowSum blocks.columnSum
      (fun J' J a b => reflect (a, J') (J, b)) u w x z J₃ J]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : u = x <;> by_cases h2 : w = z <;> by_cases h3 : J₃ = J <;> simp [h1, h2, h3]
  exact ⟨one, (mul_eq_one_comm_of_equiv (Equiv.prodComm (K × K) D)).mp one⟩

/-- **Lemma 14.28, consequently**: let `ι` embed the label wire of the algebra of a side isometrically in
the matrices, let the induced passage map `D ⊗ ι` into `ι ⊗ D` with the compression `S`, and let the passage
`P` of the algebra through `D_c` be the inverse of `S`. Then `P` is the restriction of `T^D` formed with
`c⁻¹`: `T^D (ι ⊗ 1) = (1 ⊗ ι) P`. -/
theorem restriction_of_inverse {c : Matrix (K × D) (D × K) ℂ} (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c)
    {ι : Matrix (K × K) G ℂ} {S : Matrix (G × D) (D × G) ℂ} {P : Matrix (D × G) (G × D) ℂ}
    (hS : invertedMap c * ((1 : Matrix D D ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix D D ℂ)) * S)
    (hP : S * P = 1) :
    bothLegs cᴴ * (ι ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ ι) * P := by
  obtain ⟨-, two⟩ := invertedMap_inverse hc
  calc bothLegs cᴴ * (ι ⊗ₖ (1 : Matrix D D ℂ)) = bothLegs cᴴ * ((ι ⊗ₖ (1 : Matrix D D ℂ)) * (S * P)) := by
        rw [hP, Matrix.mul_one]
    _ = bothLegs cᴴ * (invertedMap c * ((1 : Matrix D D ℂ) ⊗ₖ ι)) * P := by
        rw [← Matrix.mul_assoc (ι ⊗ₖ (1 : Matrix D D ℂ)) S P, ← hS]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, two, Matrix.one_mul]

/-- **Lemma 14.28, the last assertion of Lemma 14.27 for the wires `D_c`**: with the passages of the algebra
through `D_c` and through a wire `X` the restrictions of `T^D` (formed with `c⁻¹`) and of `T^X`, a map from
`D` to `X` that commutes with the passages of the colour commutes with those of the algebra. -/
theorem labelPassage_map_inverted {c : Matrix (K × D) (D × K) ℂ}
    (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c) {pass : Matrix (X × K) (K × X) ℂ}
    {f : Matrix X D ℂ} (hf : ∀ x' x, passageBlock pass x' x * f = f * passageBlock cᴴ x' x)
    {ι : Matrix (K × K) G ℂ} (iso : ιᴴ * ι = 1) {S : Matrix (G × D) (D × G) ℂ} {P : Matrix (D × G) (G × D) ℂ}
    (hS : invertedMap c * ((1 : Matrix D D ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix D D ℂ)) * S) (hSP : S * P = 1)
    {P' : Matrix (X × G) (G × X) ℂ}
    (hP' : bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P') :
    P' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * P :=
  labelPassage_map hf iso (restriction_of_inverse hc hS hSP) hP'

end SymPlGH.Paper.StepsInverted
