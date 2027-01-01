module

public import SymPlGH.Paper.Section14StepsSquareRangeChord
public import SymPlGH.Paper.Section14Squares

/-!
# The square classes of Lemma 14.12, with factors of order dividing `h`

* `SquareClasses.normalize`: choosing one colour in each square class and making its factor `1`, the factors
  become quotients of entries of `C^{∘2}`: `α_x = C(x, y)^2 / C(x₀, y)^2` for the chosen `x₀` of the class of
  `x`. So if the entries of `C` are roots of unity of order dividing `2h`, the factors have order dividing `h`
  (`normalize_halfOrders`, the proof of Lemma 14.12).
* `exists_squareClasses`: at a datum of finite type at two terminals of either side, the square classes of
  Lemma 14.12 with `α_x^h = β_y^h = 1`, `h = period/2` (from `Squares.squares`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.TwoSorted

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- A chosen colour in each left class. -/
def repL (I : Cl) : ι := (Q.exists_mem_fibre Q.clL Q.fibL I).choose

/-- A chosen colour in each right class. -/
def repR (J : Cl) : ι := (Q.exists_mem_fibre Q.clR Q.fibR J).choose

theorem repL_spec (I : Cl) : Q.clL (Q.repL I) = I := (Q.exists_mem_fibre Q.clL Q.fibL I).choose_spec

theorem repR_spec (J : Cl) : Q.clR (Q.repR J) = J := (Q.exists_mem_fibre Q.clR Q.fibR J).choose_spec

theorem K_unit (I J : Cl) : star (Q.K I J) * Q.K I J = 1 := Unitary.star_mul_self_of_mem (Q.hadK.apply_mem I J)

/-- **The normalised square classes**: the factor of each chosen colour is `1`. -/
def normalize : SquareClasses C Cl where
  clL := Q.clL
  clR := Q.clR
  t := Q.t
  α := fun x => Q.α x * star (Q.α (Q.repL (Q.clL x)))
  β := fun y => Q.β y * star (Q.β (Q.repR (Q.clR y)))
  K := Matrix.of fun I J => Q.α (Q.repL I) * Q.β (Q.repR J) * Q.K I J
  t_pos := Q.t_pos
  fibL := Q.fibL
  fibR := Q.fibR
  α_unit := fun x => by
    have h1 := Q.α_unit x
    have h2 := Q.α_unit (Q.repL (Q.clL x))
    simp only [star_mul', star_star]
    linear_combination (star (Q.α (Q.repL (Q.clL x))) * Q.α (Q.repL (Q.clL x))) * h1 + h2
  β_unit := fun y => by
    have h1 := Q.β_unit y
    have h2 := Q.β_unit (Q.repR (Q.clR y))
    simp only [star_mul', star_star]
    linear_combination (star (Q.β (Q.repR (Q.clR y))) * Q.β (Q.repR (Q.clR y))) * h1 + h2
  hadK := by
    refine ⟨fun I J => ?_, ?_, ?_⟩
    · rw [Unitary.mem_iff_star_mul_self]
      simp only [Matrix.of_apply, star_mul']
      have h1 := Q.α_unit (Q.repL I)
      have h2 := Q.β_unit (Q.repR J)
      have h3 := Q.K_unit I J
      linear_combination (star (Q.β (Q.repR J)) * Q.β (Q.repR J) * star (Q.K I J) * Q.K I J) * h1 +
        (star (Q.K I J) * Q.K I J) * h2 + h3
    · ext I I'
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_mul', Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have e : ∀ J, Q.α (Q.repL I) * Q.β (Q.repR J) * Q.K I J *
          (star (Q.α (Q.repL I')) * star (Q.β (Q.repR J)) * star (Q.K I' J)) =
          (Q.α (Q.repL I) * star (Q.α (Q.repL I'))) * (Q.K I J * star (Q.K I' J)) := fun J => by
        have := Q.β_unit (Q.repR J)
        linear_combination (Q.α (Q.repL I) * star (Q.α (Q.repL I')) * Q.K I J * star (Q.K I' J)) * this
      rw [Finset.sum_congr rfl fun J _ => e J, ← Finset.mul_sum, Q.K_row]
      by_cases h : I = I'
      · subst h; simp only [ite_true]; rw [mul_comm (Q.α _), Q.α_unit, one_mul, mul_one]
      · simp [h]
    · ext J J'
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_mul', Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have e : ∀ I, star (Q.α (Q.repL I)) * star (Q.β (Q.repR J)) * star (Q.K I J) *
          (Q.α (Q.repL I) * Q.β (Q.repR J') * Q.K I J') =
          (star (Q.β (Q.repR J)) * Q.β (Q.repR J')) * (star (Q.K I J) * Q.K I J') := fun I => by
        have := Q.α_unit (Q.repL I)
        linear_combination (star (Q.β (Q.repR J)) * Q.β (Q.repR J') * star (Q.K I J) * Q.K I J') * this
      rw [Finset.sum_congr rfl fun I _ => e I, ← Finset.mul_sum, Q.K_col]
      by_cases h : J = J'
      · subst h; simp only [ite_true]; rw [Q.β_unit, one_mul, mul_one]
      · simp [h]
  sq := fun x y => by
    rw [Q.sq]
    simp only [Matrix.of_apply]
    have h1 := Q.α_unit (Q.repL (Q.clL x))
    have h2 := Q.β_unit (Q.repR (Q.clR y))
    linear_combination (-(Q.α x * Q.β y * Q.K (Q.clL x) (Q.clR y))) *
      (h1 * (star (Q.β (Q.repR (Q.clR y))) * Q.β (Q.repR (Q.clR y))) + h2)

/-- **The factors of the normalised classes have order dividing `h`** when the entries of `C` are roots of
unity of order dividing `2h`: `α_x = C(x, y)^2 / C(x₀, y)^2`. -/
theorem normalize_halfOrders (hC : C.IsHadamard) {h : ℕ} (roots : ∀ x y, C x y ^ (2 * h) = 1) :
    Q.normalize.HalfOrders h := by
  constructor
  · intro x
    let x0 := Q.repL (Q.clL x)
    have hx0 : Q.clL x0 = Q.clL x := Q.repL_spec _
    have ratio : Q.normalize.α x = C x x ^ 2 * star (C x0 x ^ 2) := by
      change Q.α x * star (Q.α x0) = _
      rw [Q.sq, Q.sq, hx0, star_mul', star_mul']
      have h1 := Q.β_unit x
      have h2 := Q.K_unit (Q.clL x) (Q.clR x)
      have h3 : Q.K (Q.clL x) (Q.clR x) * star (Q.K (Q.clL x) (Q.clR x)) = 1 := by rw [mul_comm]; exact h2
      linear_combination (-(Q.α x * star (Q.α x0)) * (Q.K (Q.clL x) (Q.clR x) * star (Q.K (Q.clL x) (Q.clR x)))) * h1 +
        (-(Q.α x * star (Q.α x0))) * h3
    rw [ratio, mul_pow, ← pow_mul, star_pow, ← pow_mul, roots, ← star_pow, roots, star_one, one_mul]
  · intro y
    let y0 := Q.repR (Q.clR y)
    have hy0 : Q.clR y0 = Q.clR y := Q.repR_spec _
    have ratio : Q.normalize.β y = C y y ^ 2 * star (C y y0 ^ 2) := by
      change Q.β y * star (Q.β y0) = _
      rw [Q.sq, Q.sq, hy0, star_mul', star_mul']
      have h1 := Q.α_unit y
      have h2 := Q.K_unit (Q.clL y) (Q.clR y)
      have h3 : Q.K (Q.clL y) (Q.clR y) * star (Q.K (Q.clL y) (Q.clR y)) = 1 := by rw [mul_comm]; exact h2
      linear_combination (-(Q.β y * star (Q.β y0)) * (Q.K (Q.clL y) (Q.clR y) * star (Q.K (Q.clL y) (Q.clR y)))) * h1 +
        (-(Q.β y * star (Q.β y0))) * h3
    rw [ratio, mul_pow, ← pow_mul, star_pow, ← pow_mul, roots, ← star_pow, roots, star_one, one_mul]

end SquareClasses

section Datum

open SymPlGH.Paper.StepsFiveWire

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

theorem unit_of_pow {z : ℂ} {k : ℕ} (hk : 0 < k) (h : z ^ k = 1) : star z * z = 1 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one h hk.ne'
  rw [RCLike.star_def, Complex.conj_mul', hn]; simp

/-- **Lemma 14.12 (the squares) with `α_x^h = β_y^h = 1`**, `h = period/2`: at a datum of finite type at two
terminals of either side, `C^{∘2}` has square classes `Q` whose factors have order dividing `h`. -/
theorem exists_squareClasses (qPositive : 0 < q) {period : ℕ} (wide : 2 ≤ period) (even : Even period)
    (left : D.residuePalette.leftOrder ∣ period) (right : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite) :
    ∃ m : ℕ, ∃ Q : SquareClasses (blockMatrix D) (Fin m), Q.HalfOrders (period / 2) := by
  obtain ⟨t, m, cl, kl, α, β, K, tpos, -, fibL, fibR, ordα, ordβ, hadK, sq⟩ :=
    Squares.squares D.residuePalette D.presentation.field.complexEmbedding qPositive period wide left right
      torsion finite
  let Q : SquareClasses (blockMatrix D) (Fin m) :=
    { clL := cl, clR := kl, t := t, α := α, β := β, K := K, t_pos := tpos,
      fibL := fun a => by rw [← fibL a, Nat.card_eq_fintype_card, Fintype.card_subtype]
      fibR := fun b => by rw [← fibR b, Nat.card_eq_fintype_card, Fintype.card_subtype]
      α_unit := fun x => by obtain ⟨k, hk, h⟩ := ordα x; exact unit_of_pow hk h
      β_unit := fun y => by obtain ⟨k, hk, h⟩ := ordβ y; exact unit_of_pow hk h
      hadK := hadK
      sq := fun x y => sq x y }
  refine ⟨m, Q.normalize, Q.normalize_halfOrders had fun x y => ?_⟩
  rw [Nat.two_mul_div_two_of_even even]
  simp only [blockMatrix, Matrix.of_apply]
  rw [← map_pow, torsion, map_one]

end Datum

end SymPlGH.Paper.StepsSquareRange
