module

public import SymPlGH.Evaluation.Odd.Record.ComplexReaders
public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius
public import SymPlGH.Core.AlgebraicRegularReferenceCoordinates
public import SymPlGH.Statement.QbarConjugation

/-!
# Algebraic matrix units of the reference algebra in complex coordinates

Section 13 (the regular summand `R` is a special dagger Frobenius algebra and
`‖1_R‖² = dim R`), Lemma 13.19, and Section 14 (the typed
reference algebras with their simple blocks), read for the complex record data.

For complex record data `C` satisfying `ComplexRecordData.Laws` whose product and unit have
algebraic entries, the reference algebra `R = (ℂ^rdim, C.prod, C.unit, C.star)` has a full system
of matrix units `e_(b,j,k)` with algebraic entries (`exists_referenceUnits`):

* they multiply as matrix units through `C.prod`, are carried to each other by the involution
  `C.star`, and the diagonal units sum to the unit;
* in the Hermitian product of `ℂ^rdim` they are orthogonal with `‖e_(b,j,k)‖² = n_b`, the size of
  their block;
* every element `z` is `∑ n_b⁻¹ ⟨e_(b,j,k), z⟩ e_(b,j,k)`.

The block-size pairing rests on `‖1_R‖² = dim R` (`Laws.unitCol_normSq`), which the laws give through
the resolution `∑_g π_g^* π_g = 1` of Lemma 13.27: the special and Frobenius laws alone do not give it.
Algebraicity is recorded as membership in the image of `Qbar` (`algebraicImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarConj qbarConj_embed)
open PlanarCounting.Statement (Qbar)
open scoped Kronecker Matrix ComplexOrder

/-- The complex numbers algebraic over `ℚ`, as the image of the fixed embedding of `Qbar`. -/
abbrev algebraicImage : Subring ℂ := qbarComplexEmbedding.range

/-- An algebraic number lies in the algebraic image. -/
theorem mem_algebraicImage_of_isAlgebraic {z : ℂ} (hz : IsAlgebraic ℚ z) : z ∈ algebraicImage :=
  SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ z hz

/-- An element of the algebraic image is algebraic. -/
theorem isAlgebraic_of_mem_algebraicImage {z : ℂ} (hz : z ∈ algebraicImage) : IsAlgebraic ℚ z := by
  obtain ⟨x, rfl⟩ := hz
  let : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom qbarComplexEmbedding.toRatAlgHom

/-- The algebraic image is closed under conjugation. -/
theorem star_mem_algebraicImage {z : ℂ} (hz : z ∈ algebraicImage) :
    starRingEnd ℂ z ∈ algebraicImage := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨qbarConj x, qbarConj_embed x⟩

/-- The Hermitian product of `ℂ^X`, conjugate-linear in the first argument. -/
def cinner {X : Type} [Fintype X] (v w : X → ℂ) : ℂ := ∑ p, starRingEnd ℂ (v p) * w p

variable (C : ComplexRecordData)

/-- `π_g(1 ⊗ 1) = 1` Lemma 13.27. -/
theorem Laws.pi_unit {C : ComplexRecordData} (laws : C.Laws) (g : SlotPerm C.slots) (i : Fin C.rdim) :
    ∑ a, ∑ b, C.pi g i (a, b) * C.unit a * C.unit b = C.unit i := by
  have slot := fun t => congrFun (laws.slotAction_unit g) t
  simp only [Matrix.mulVec, dotProduct] at slot
  calc
    _ = ∑ a, ∑ t, C.unit a * C.mul i (a, t) * ∑ b, C.slotAction g t b * C.unit b := by
      simp only [ComplexRecordData.pi, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, (∑ a, C.unit a * C.mul i (a, t)) * C.unit t := by
      simp only [slot, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [laws.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **(for Lemma 13.23): the squared norm of the unit of the reference algebra is its dimension**, from the
resolution `∑_g π_g^* π_g = 1` and `π_g π_g^* = 1` of Lemma 13.27. -/
theorem Laws.unitCol_normSq {C : ComplexRecordData} (laws : C.Laws) :
    (C.unitColᴴ * C.unitCol) () () = Fintype.card (Fin C.rdim) := by
  let u := C.unitCol
  let w := columnTensor u u
  have orth : ∀ g, C.pi g * (C.pi g)ᴴ = 1 := fun g => by simpa using laws.pi_orth g g
  have onUnit : ∀ g, C.pi g * w = u := by
    intro g
    ext i x
    have h := laws.pi_unit g i
    simp only [w, u, unitCol, Matrix.mul_apply, columnTensor_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have square : (wᴴ * w) () () = Fintype.card (SlotPerm C.slots) * (uᴴ * u) () () := by
    calc
      _ = (wᴴ * (∑ g, (C.pi g)ᴴ * C.pi g) * w) () () := by rw [laws.pi_complete, Matrix.mul_one]
      _ = (∑ g, (C.pi g * w)ᴴ * (C.pi g * w)) () () := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        rw [show (∑ a, wᴴ * ((C.pi a)ᴴ * C.pi a) * w) = ∑ g, (C.pi g * w)ᴴ * (C.pi g * w) from
          Finset.sum_congr rfl fun g _ => by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      _ = _ := by
        simp only [onUnit, Finset.sum_const, Finset.card_univ, Matrix.smul_apply, nsmul_eq_mul]
  have dims : (Fintype.card (Fin C.rdim) : ℂ) * Fintype.card (Fin C.rdim) =
      Fintype.card (SlotPerm C.slots) * Fintype.card (Fin C.rdim) := by
    have t := congrArg Matrix.trace laws.pi_complete
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_prod] at t
    simp only [Matrix.trace_mul_comm _ (C.pi _), orth, Matrix.trace_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at t
    push_cast at t
    linear_combination -t
  rw [columnTensor_unitNormSq] at square
  by_cases zero : Fintype.card (Fin C.rdim) = 0
  · have : IsEmpty (Fin C.rdim) := Fintype.card_eq_zero_iff.mp zero
    simp [Matrix.mul_apply]
  · have cardNe : (Fintype.card (Fin C.rdim) : ℂ) ≠ 0 := by exact_mod_cast zero
    have perms : (Fintype.card (SlotPerm C.slots) : ℂ) = Fintype.card (Fin C.rdim) :=
      (mul_right_cancel₀ cardNe dims).symm
    have live : (uᴴ * u) () () ≠ 0 := by
      intro h0
      have zeroM : uᴴ * u = 0 := by ext i j; cases i; cases j; exact h0
      rw [Matrix.conjTranspose_mul_self_eq_zero] at zeroM
      obtain ⟨i⟩ : Nonempty (Fin C.rdim) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
      have hu := laws.unit_mul i i
      have u0 : ∀ a, C.unit a = 0 := fun a => by
        have := congrFun (congrFun zeroM a) ()
        simpa only [u, unitCol, Matrix.of_apply, Matrix.zero_apply] using this
      simp [u0] at hu
    rw [perms] at square
    exact mul_left_cancel₀ live (by
      show (uᴴ * u) () () * (uᴴ * u) () () = _
      linear_combination square)

/-- **Algebraic matrix units of the reference algebra** (for Lemma 13.23): the simple blocks
`b` of sizes `n_b`, matrix units `e_(b,j,k)` with algebraic entries, multiplying as matrix units,
carried to each other by the involution, summing on the diagonal to the unit, orthogonal with
`‖e_(b,j,k)‖² = n_b`, and expanding every element. -/
structure ReferenceUnits where
  blocks : ℕ
  size : Fin blocks → ℕ
  size_pos : ∀ b, 0 < size b
  unit : (b : Fin blocks) → Fin (size b) → Fin (size b) → (Fin C.rdim → ℂ)
  unit_mul : ∀ b j k b' j' k', C.prod (unit b j k) (unit b' j' k') =
    if h : b = b' then (if k = (h ▸ j') then unit b j (h ▸ k') else 0) else 0
  unit_star : ∀ b j k, C.star (unit b j k) = unit b k j
  unit_sum : ∑ b, ∑ j, unit b j j = C.unit
  unit_inner : ∀ b j k b' j' k', cinner (unit b j k) (unit b' j' k') =
    if h : b = b' then (if (h ▸ j) = j' ∧ (h ▸ k) = k' then (size b : ℂ) else 0) else 0
  expand : ∀ z, z = ∑ b, ∑ j, ∑ k, ((size b : ℂ)⁻¹ * cinner (unit b j k) z) • unit b j k
  algebraic : ∀ b j k p, unit b j k p ∈ algebraicImage


/-- An element of `ℂ^X` as a column. -/
abbrev colOf {X : Type} (z : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun p _ => z p

variable {C}

/-- The product of `z` and `z'` is the multiplication applied to the column tensor of `z` and `z'`. -/
theorem prod_eq_mul_columnTensor (z z' : Fin C.rdim → ℂ) (i : Fin C.rdim) :
    C.prod z z' i = (C.mul * columnTensor (colOf z) (colOf z')) i () := by
  simp only [ComplexRecordData.prod, Matrix.mul_apply, columnTensor_apply, Matrix.of_apply,
    Fintype.sum_prod_type, mul_assoc]

/-- The inner product of `v` and `w` is the product of the adjoint column of `v` with the column of
    `w`. -/
theorem cinner_eq_conjTranspose_mul {X : Type} [Fintype X] (v w : X → ℂ) :
    cinner v w = ((colOf v)ᴴ * colOf w) () () := by
  simp only [cinner, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]

/-- The inner product is additive over sums in the right argument. -/
theorem cinner_sum_right {X ι : Type} [Fintype X] [Fintype ι] (v : X → ℂ) (w : ι → X → ℂ) :
    cinner v (∑ i, w i) = ∑ i, cinner v (w i) := by
  simp only [cinner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The inner product is linear in the right argument. -/
theorem cinner_smul_right {X : Type} [Fintype X] (v w : X → ℂ) (c : ℂ) :
    cinner v (c • w) = c * cinner v w := by
  simp only [cinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pairing with the involution: `⟨y, x^*⟩ = ⟨x y, 1⟩`. -/
theorem cinner_star (x y : Fin C.rdim → ℂ) : cinner y (C.star x) = cinner (C.prod x y) C.unit := by
  simp only [cinner, ComplexRecordData.star, ComplexRecordData.prod, ComplexRecordData.leftMul,
    Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun b _ => by ring

variable (C)

/-- **The reference algebra has algebraic matrix units** (for Lemma 13.23). The coefficient
split of `supportedRegularCoefficientAlgebra` over `Qbar` (`exists_embeddedRegularMatrixUnits_withOrthogonality`,
with support `P = 1`) gives matrix-unit columns with algebraic entries and the block-size pairing,
using `‖1‖² = dim R`; the involution is read off the pairing. -/
theorem exists_referenceUnits (laws : C.Laws)
    (alg : ∀ z ∈ C.entries, IsAlgebraic ℚ z) : Nonempty C.ReferenceUnits := by
  classical
  let : Algebra Qbar ℂ := qbarComplexEmbedding.toAlgebra
  have pre : ∀ z ∈ C.entries, ∃ x : Qbar, qbarComplexEmbedding x = z := fun z hz =>
    SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ z (alg z hz)
  choose! r hr using pre
  let m₀ : Matrix (Fin C.rdim) (Fin C.rdim × Fin C.rdim) Qbar := C.mul.map r
  have mRead : m₀.map (algebraMap Qbar ℂ) = C.mul := by
    ext i p; exact hr _ (C.mul_mem i p)
  let η₀ : Matrix (Fin C.rdim) Unit Qbar := Matrix.of fun i _ => r (C.unit i)
  have ηRead : η₀.map (algebraMap Qbar ℂ) = C.unitCol := by
    ext i u; exact hr _ (C.unit_mem i)
  have D := laws.to_reference_laws.specialDaggerFrobenius
  have sup : SupportedUnitalProduct (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) C.mul C.unitCol :=
    ⟨Matrix.one_mul _, by rw [Matrix.one_kronecker_one, Matrix.mul_one],
      by rw [Matrix.one_kronecker_one, Matrix.mul_one], Matrix.one_mul _, D.leftUnit, D.rightUnit, D.assoc⟩
  have iso : (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)ᴴ * 1 = 1 := by simp
  have range : (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) * 1ᴴ = 1 := by simp
  have readP : (1 : Matrix (Fin C.rdim) (Fin C.rdim) Qbar).map (algebraMap Qbar ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have norm : (C.unitColᴴ * C.unitCol) () () = (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ).trace := by
    rw [laws.unitCol_normSq, Matrix.trace_one]
  obtain ⟨U, pair, orth⟩ := exists_embeddedRegularMatrixUnits_withOrthogonality sup 1 iso range
    m₀ mRead η₀ ηRead 1 readP (Matrix.mul_one _) D norm qbarConj qbarConj_embed
  let e : (a : Fin U.blocks) → Fin (U.width a) → Fin (U.width a) → Fin C.rdim → ℂ :=
    fun a i j p => ((U.column a i j).map (algebraMap Qbar ℂ)) p ()
  have col : ∀ a i j, colOf (e a i j) = (U.column a i j).map (algebraMap Qbar ℂ) := by
    intro a i j; ext p u; cases u; rfl
  have emul : ∀ b j k b' j' k', C.prod (e b j k) (e b' j' k') =
      if h : b = b' then (if k = (h ▸ j') then e b j (h ▸ k') else 0) else 0 := by
    intro b j k b' j' k'
    funext p
    rw [prod_eq_mul_columnTensor, col, col]
    by_cases h : b = b'
    · subst h
      simp only [dite_true]
      rw [U.same]
      split_ifs <;> rfl
    · simp only [h, dite_false, Pi.zero_apply]
      rw [U.different b b' h]
      rfl
  have einner : ∀ b j k b' j' k', cinner (e b j k) (e b' j' k') =
      if h : b = b' then (if (h ▸ j) = j' ∧ (h ▸ k) = k' then (U.width b : ℂ) else 0) else 0 := by
    intro b j k b' j' k'
    rw [cinner_eq_conjTranspose_mul, col, col]
    by_cases h : b = b'
    · subst h
      simp only [dite_true]
      rw [pair]
      simp only [Prod.mk.injEq]
    · simp only [h, dite_false]
      exact orth b b' h j k j' k'
  have eexpand : ∀ z : Fin C.rdim → ℂ,
      z = ∑ b, ∑ j, ∑ k, ((U.width b : ℂ)⁻¹ * cinner (e b j k) z) • e b j k := by
    intro z
    have mem : colOf z ∈ Submodule.span ℂ (Set.range (fun s : Σ a, Fin (U.width a) × Fin (U.width a) =>
        (U.column s.1 s.2.1 s.2.2).map (algebraMap Qbar ℂ))) := by
      rw [U.span]
      change (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) * colOf z = colOf z
      exact Matrix.one_mul _
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp mem
    have hz : z = ∑ s : Σ a, Fin (U.width a) × Fin (U.width a), c s • e s.1 s.2.1 s.2.2 := by
      funext p
      have := congrFun (congrFun hc p) ()
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [← this]
    have coef : ∀ t : Σ a, Fin (U.width a) × Fin (U.width a),
        cinner (e t.1 t.2.1 t.2.2) z = c t * U.width t.1 := by
      intro t
      rw [hz, cinner_sum_right]
      simp only [cinner_smul_right, einner]
      rw [Finset.sum_eq_single t]
      · simp
      · rintro ⟨b', j', k'⟩ _ ne
        obtain ⟨b, j, k⟩ := t
        by_cases hb : b = b'
        · subst hb
          simp only [dite_true]
          have : ¬ (j = j' ∧ k = k') := by
            rintro ⟨rfl, rfl⟩; exact ne rfl
          simp [this]
        · simp [hb]
      · simp
    have coef' : ∀ t : Σ a, Fin (U.width a) × Fin (U.width a),
        c t = (U.width t.1 : ℂ)⁻¹ * cinner (e t.1 t.2.1 t.2.2) z := by
      intro t
      have pos : (U.width t.1 : ℂ) ≠ 0 := by exact_mod_cast (U.positive t.1).ne'
      rw [coef]; field_simp
    conv_lhs => rw [hz]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [coef' ⟨b, j, k⟩]
  have esum : ∑ b, ∑ j, e b j j = C.unit := by
    funext p
    have := congrFun (congrFun U.resolves p) ()
    simp only [Matrix.sum_apply] at this
    simp only [Finset.sum_apply]
    exact this
  have estar : ∀ b j k, C.star (e b j k) = e b k j := by
    intro b j k
    rw [eexpand (C.star (e b j k)), eexpand (e b k j)]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    congr 2
    rw [cinner_star, emul, ← esum, cinner_sum_right]
    simp only [cinner_sum_right]
    by_cases hb : b = b'
    · subst hb
      simp only [dite_true, einner]
      by_cases hk : k = u
      · subst hk
        simp only [ite_true, einner]
        rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp only [dite_true]
        by_cases hv : v = j
        · subst hv; simp
        · rw [Finset.sum_eq_zero]
          · simp [hv]
          · intro l _
            rw [ite_eq_right_iff]
            rintro ⟨rfl, h⟩
            exact absurd h hv
      · simp only [hk, ite_false]
        simp [cinner, Ne.symm hk]
    · have hb' : ¬ b' = b := Ne.symm hb
      rw [einner b' u v b k j]
      simp [hb, hb', cinner]
  exact ⟨{ blocks := U.blocks
           size := U.width
           size_pos := U.positive
           unit := e
           unit_mul := emul
           unit_star := estar
           unit_sum := esum
           unit_inner := einner
           expand := eexpand
           algebraic := fun b j k p => ⟨U.column b j k p (), rfl⟩ }⟩

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
