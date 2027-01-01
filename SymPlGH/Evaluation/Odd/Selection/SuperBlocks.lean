module

public import SymPlGH.Evaluation.Odd.Selection.SuperCut
public import SymPlGH.Evaluation.Odd.Selection.ComparisonCode
public import SymPlGH.Algebra.Super.MinimalProjections

/-!
# The graded blocks of the vacuum and the code Z (Lemma 15.17)

See Lemma 15.17.

The moves and the trace argument are stated once for a family of block units (`CentralBlocks`):
nonzero orthogonal self-adjoint idempotents summing to `1`, spanning a set `S` of central elements
of the vacuum that the moves `θ_g` keep. Then:

* `CentralBlocks.theta_block`, `move`, `move_zero`, `move_add` (Lemma 15.17): `θ_g(p_a) = p_{σ_g a}`,
  `σ_g σ_h = σ_{g+h}`;
* `CentralBlocks.move_surjective` (Lemma 15.17): when a central element of `C` in the vacuum is a scalar
  (`Factor`) the blocks form one orbit (the sum over the orbit is central in `C`, hence a scalar);
* `CentralBlocks.trace_eq`: all block units have one trace (`θ_g` keeps traces);
* `CentralBlocks.copyCode`: the block units are a COPY code on their points, `e_a = ρ^{-1/2} p_a`.

Two instances: `SuperCutAlgebra.superBlocks`, the graded blocks, the minimal projections of the even
centre (`S` = the even centre, which is the supercentre, `evenCentral_of_superCentral`); and
`MatchingCutAlgebra.ungradedBlocks`, the block units of `BlockUnits.lean` (`S` = the centre). The
graded blocks of the trivial parity are the ungraded ones.

* `SuperCutAlgebra.superBlockCode` (Lemma 15.17): Z, the COPY code on the graded block units; its
  points are even, and they span the supercentre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

/-- **A family of block units of the vacuum**: nonzero orthogonal self-adjoint idempotents summing
to `1` and spanning a set `S` of central elements of the vacuum kept by the moves `θ_g`. -/
structure CentralBlocks (A : MatchingCutAlgebra) where
  S : Set (Matrix A.ι A.ι ℂ)
  S_central : ∀ x ∈ S, A.grading.Central x
  theta_mem : ∀ g x, x ∈ S → (A.split g).theta x ∈ S
  r : ℕ
  p : Fin r → Matrix A.ι A.ι ℂ
  p_mem : ∀ a, p a ∈ S
  herm : ∀ a, (p a)ᴴ = p a
  mul : ∀ a b, p a * p b = if a = b then p a else 0
  ne_zero : ∀ a, p a ≠ 0
  sum : ∑ a, p a = 1
  span : ∀ x ∈ S, ∃ t : Fin r → ℂ, x = ∑ a, t a • p a

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- The block projections are idempotent. -/
theorem idem (a : Fin Z.r) : Z.p a * Z.p a = Z.p a := by rw [Z.mul, ite_eq_left rfl]

/-- Distinct block projections are orthogonal. -/
theorem orth {a b : Fin Z.r} (h : a ≠ b) : Z.p a * Z.p b = 0 := by rw [Z.mul, ite_eq_right h]

/-- The block projections are central. -/
theorem central (a : Fin Z.r) : A.grading.Central (Z.p a) := Z.S_central _ (Z.p_mem a)

/-- The block projections are injective. -/
theorem injective : Function.Injective Z.p := by
  intro a b h
  by_contra hab
  have := Z.orth hab
  rw [h, Z.idem] at this
  exact Z.ne_zero b this

/-- An idempotent of `S` is `0` or `p_b` on every block. -/
theorem idem_mul {e : Matrix A.ι A.ι ℂ} (he : e ∈ Z.S) (idem : e * e = e) (b : Fin Z.r) :
    e * Z.p b = 0 ∨ e * Z.p b = Z.p b := by
  obtain ⟨t, rfl⟩ := Z.span e he
  have mulb (s : Fin Z.r → ℂ) : (∑ a, s a • Z.p a) * Z.p b = s b • Z.p b := by
    rw [Finset.sum_mul, Finset.sum_eq_single b]
    · rw [smul_mul, Z.idem]
    · intro c _ hc; rw [smul_mul, Z.orth hc, smul_zero]
    · simp
  have h := congrArg (· * Z.p b) idem
  simp only [mul_assoc, mulb] at h
  rw [Matrix.mul_smul, mulb, smul_smul] at h
  have h2 : (t b * t b - t b) • Z.p b = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have : t b = 0 ∨ t b = 1 := by
      have : t b * (t b - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by linear_combination h4)
    rcases this with h4 | h4
    · left; rw [mulb, h4, zero_smul]
    · right; rw [mulb, h4, one_smul]
  · exact absurd h3 (Z.ne_zero b)

/-- Every matrix is the sum of its products with the block units. -/
theorem eq_sum_mul (e : Matrix A.ι A.ι ℂ) : e = ∑ b, e * Z.p b := by
  rw [← Finset.mul_sum, Z.sum, mul_one]

/-- A nonzero idempotent of `S` below `p_a` is `p_a`. -/
theorem eq_of_le {f : Matrix A.ι A.ι ℂ} (hf : f ∈ Z.S) (idem : f * f = f) (ne : f ≠ 0)
    {a : Fin Z.r} (le : Z.p a * f = f) : f = Z.p a := by
  have hcomm : f * Z.p a = Z.p a * f := (Z.S_central f hf).2 _ (Z.central a).1
  rcases Z.idem_mul hf idem a with h | h
  · exfalso; apply ne; rw [← le, ← hcomm, h]
  · rw [← le, ← hcomm, h]

/-- **(Lemma 15.17).** `θ_g(p_a)` is a block unit. -/
theorem theta_block (g : A.G) (a : Fin Z.r) : ∃ b, (A.split g).theta (Z.p a) = Z.p b := by
  set e := (A.split g).theta (Z.p a) with he
  have pa := Z.central a
  have Se : e ∈ Z.S := Z.theta_mem g _ (Z.p_mem a)
  have ie : e * e = e := (A.split g).theta_idempotent pa (Z.idem a)
  have ne : e ≠ 0 := by
    intro h0
    have := A.theta_neg_theta g pa
    rw [← he, h0, A.theta_zero'] at this
    exact Z.ne_zero a this.symm
  have exists_b : ∃ b, e * Z.p b = Z.p b := by
    by_contra hno
    push Not at hno
    apply ne
    rw [Z.eq_sum_mul e]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases Z.idem_mul Se ie b with h | h
    · exact h
    · exact absurd h (hno b)
  obtain ⟨b, hb⟩ := exists_b
  have back (c : Fin Z.r) (hc : e * Z.p c = Z.p c) :
      (A.split (-g)).theta (Z.p c) = Z.p a := by
    have pc := Z.central c
    set f := (A.split (-g)).theta (Z.p c)
    have Sf : f ∈ Z.S := Z.theta_mem (-g) _ (Z.p_mem c)
    have idf : f * f = f := (A.split (-g)).theta_idempotent pc (Z.idem c)
    have nf : f ≠ 0 := by
      intro h0
      have := A.theta_theta_neg g pc
      rw [show (A.split (-g)).theta (Z.p c) = 0 from h0, A.theta_zero'] at this
      exact Z.ne_zero c this.symm
    have le : Z.p a * f = f := by
      have := (A.split (-g)).theta_mul (Z.S_central e Se) (b' := Z.p c)
      rw [hc, A.theta_neg_theta g pa] at this
      exact this.symm
    exact Z.eq_of_le Sf idf nf le
  refine ⟨b, ?_⟩
  rw [Z.eq_sum_mul e, Finset.sum_eq_single b]
  · exact hb
  · intro c _ hcb
    rcases Z.idem_mul Se ie c with h | h
    · exact h
    · exfalso
      have orth := (A.split (-g)).theta_orthogonal (Z.central b) (Z.orth (Ne.symm hcb))
      rw [back b hb, back c h, Z.idem] at orth
      exact Z.ne_zero a orth
  · simp

/-- The permutation `σ_g` of the blocks. -/
def move (g : A.G) (a : Fin Z.r) : Fin Z.r := Classical.choose (Z.theta_block g a)

/-- The move of `g` sends each block projection to the block projection of the moved block. -/
theorem theta_eq (g : A.G) (a : Fin Z.r) : (A.split g).theta (Z.p a) = Z.p (Z.move g a) :=
  Classical.choose_spec (Z.theta_block g a)

/-- The zero grade fixes every block. -/
theorem move_zero (a : Fin Z.r) : Z.move 0 a = a := by
  apply Z.injective
  rw [← theta_eq]
  exact (A.split 0).theta_zero_grade (Z.central a)

/-- **(Lemma 15.17).** `σ_g σ_h = σ_{g+h}`. -/
theorem move_add (g h : A.G) (a : Fin Z.r) : Z.move g (Z.move h a) = Z.move (g + h) a := by
  apply Z.injective
  rw [← theta_eq, ← theta_eq, ← theta_eq, Grading.Split.theta_comp]
  exact Grading.Split.theta_indep _ _ (Z.central a)

/-- **(Lemma 15.17).** On one common unit component the blocks form one orbit. -/
theorem move_surjective (hfac : A.Factor) (a b : Fin Z.r) : ∃ g, Z.move g a = b := by
  set z := ∑ g, Z.p (Z.move g a) with hz
  have cz : A.grading.Central z := A.central_sum _ _ fun g => Z.central _
  have invariant (h : A.G) : (A.split h).theta z = z := by
    rw [hz, A.theta_sum]
    simp only [theta_eq, move_add]
    exact Fintype.sum_equiv (Equiv.addLeft h) _ _ (fun g => rfl)
  have comm : ∀ c ∈ A.C, z * c = c * z := by
    refine A.commute_C_of fun h c hc => ?_
    rw [(A.split h).mul_eq_theta_mul cz hc, invariant]
  obtain ⟨t, ht⟩ := hfac z cz.1 comm
  have count (c : Fin Z.r) :
      Z.p c * z = ((Finset.univ.filter fun g => Z.move g a = c).card : ℂ) • Z.p c := by
    rw [hz, Finset.mul_sum]
    have term (g : A.G) : Z.p c * Z.p (Z.move g a) = if Z.move g a = c then Z.p c else 0 := by
      split_ifs with h
      · rw [h, Z.idem]
      · exact Z.orth (Ne.symm h)
    simp only [term]
    rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  by_contra hno
  push Not at hno
  have empty : (Finset.univ.filter fun g => Z.move g a = b) = ∅ :=
    Finset.filter_false_of_mem fun g _ => hno g
  have hb := count b
  rw [empty, Finset.card_empty, Nat.cast_zero, zero_smul, ht, Matrix.mul_smul, mul_one] at hb
  have t0 : t = 0 := by
    rcases smul_eq_zero.mp hb with h | h
    · exact h
    · exact absurd h (Z.ne_zero b)
  have ha := count a
  rw [ht, t0, zero_smul, mul_zero] at ha
  have pos : 0 < (Finset.univ.filter fun g => Z.move g a = a).card :=
    Finset.card_pos.mpr ⟨0, by simp [move_zero]⟩
  rcases smul_eq_zero.mp ha.symm with h | h
  · exact absurd (by exact_mod_cast h) pos.ne'
  · exact Z.ne_zero a h

/-- **(Lemma 15.17).** All block units have one trace. -/
theorem trace_eq (hfac : A.Factor) (a b : Fin Z.r) : (Z.p a).trace = (Z.p b).trace := by
  obtain ⟨g, rfl⟩ := Z.move_surjective hfac a b
  rw [← Z.theta_eq, A.trace_theta]

/-- The trace of a block unit is positive. -/
theorem trace_pos (a : Fin Z.r) : 0 < (Z.p a).trace := by
  have e : (Z.p a).trace = ((Z.p a)ᴴ * Z.p a).trace := by rw [Z.herm, Z.idem]
  rw [e]
  refine lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg (Ne.symm ?_)
  intro h
  exact Z.ne_zero a ((trace_conjTranspose_mul_self_eq_zero_iff (A := Z.p a)).mp h)

/-- **The block units are a COPY code on their points** (Lemma 15.17): with `ρ` their common trace
and `c = ρ^{-1/2}`, the `e_a = c p_a` are orthonormal, `c⁻¹ e_a e_b = δ_{ab} e_a`, and
`∑ e_a = c 1`. -/
theorem copyCode (hfac : A.Factor) : ∃ (ρ : ℝ) (c : ℂ), 0 < ρ ∧ c = ((Real.sqrt ρ)⁻¹ : ℝ) ∧
    (∀ a, (Z.p a).trace = ρ) ∧
    (∀ a b, ((c • Z.p a)ᴴ * (c • Z.p b)).trace = if a = b then 1 else 0) ∧
    (∀ a b, c⁻¹ • ((c • Z.p a) * (c • Z.p b)) = if a = b then c • Z.p a else 0) ∧
    ∑ a, c • Z.p a = c • (1 : Matrix A.ι A.ι ℂ) := by
  obtain ⟨ρ, ρpos, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, (Z.p a).trace = ρ := by
    by_cases h : Nonempty (Fin Z.r)
    · obtain ⟨a₀⟩ := h
      obtain ⟨hre, him⟩ := Complex.pos_iff.mp (Z.trace_pos a₀)
      refine ⟨(Z.p a₀).trace.re, hre, fun a => ?_⟩
      rw [Z.trace_eq hfac a a₀]
      exact Complex.ext rfl (by simp [← him])
    · exact ⟨1, one_pos, fun a => absurd ⟨a⟩ h⟩
  obtain ⟨h1, h2, h3⟩ := copyCode_of_projections Z.p Z.herm Z.mul Z.sum ρpos hρ
  exact ⟨ρ, _, ρpos, rfl, hρ, h1, h2, h3⟩

end CentralBlocks

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- The even centre has a basis of orthogonal nonzero self-adjoint idempotents summing to one. -/
theorem exists_superBlocks : ∃ (k : ℕ) (P : Fin k → Matrix A.ι A.ι ℂ), (∀ l, P l ∈ A.evenCentre) ∧
    (∀ l, (P l)ᴴ = P l) ∧ (∀ l l', P l * P l' = if l = l' then P l else 0) ∧ (∀ l, P l ≠ 0) ∧
    ∑ l, P l = 1 ∧ ∀ M ∈ A.evenCentre, ∃ c : Fin k → ℂ, M = ∑ l, c l • P l :=
  SymPlGH.Algebra.Super.exists_minimalProjections A.evenCentre A.evenCentre_comm

/-- **The graded blocks of the vacuum** (Lemma 15.17): the minimal projections of the even centre. -/
def superBlocks : CentralBlocks A.toMatchingCutAlgebra :=
  let h := A.exists_superBlocks
  let k := Classical.choose h
  let h₁ := Classical.choose_spec h
  let P := Classical.choose h₁
  let q := Classical.choose_spec h₁
  { S := {x | A.EvenCentral x}
    S_central := fun _ hx => hx.1
    theta_mem := fun g _ hx => theta_evenCentral g hx
    r := k
    p := P
    p_mem := q.1
    herm := q.2.1
    mul := q.2.2.1
    ne_zero := q.2.2.2.1
    sum := q.2.2.2.2.1
    span := q.2.2.2.2.2 }

/-- The graded block projections are even. -/
theorem superBlocks_even (a : Fin A.superBlocks.r) :
    A.γ * A.superBlocks.p a * A.γ = A.superBlocks.p a :=
  (A.superBlocks.p_mem a).2

/-- **(Lemma 15.17), the code Z.** The graded block units, normalised by `c = ρ^{-1/2}`, are a COPY
code; its points are even, and they span the supercentre (the twist-corrected centre). -/
theorem superBlockCode : ∃ (ρ : ℝ) (c : ℂ), 0 < ρ ∧ c = ((Real.sqrt ρ)⁻¹ : ℝ) ∧
    (∀ a, (A.superBlocks.p a).trace = ρ) ∧
    (∀ a b, ((c • A.superBlocks.p a)ᴴ * (c • A.superBlocks.p b)).trace = if a = b then 1 else 0) ∧
    (∀ a b, c⁻¹ • ((c • A.superBlocks.p a) * (c • A.superBlocks.p b)) =
      if a = b then c • A.superBlocks.p a else 0) ∧
    (∑ a, c • A.superBlocks.p a = c • (1 : Matrix A.ι A.ι ℂ)) ∧
    (∀ a, A.γ * A.superBlocks.p a * A.γ = A.superBlocks.p a) ∧
    (∀ x, A.SuperCentral x ↔ x ∈ Submodule.span ℂ (Set.range fun a => c • A.superBlocks.p a)) := by
  obtain ⟨ρ, c, ρpos, hc, hρ, h1, h2, h3⟩ := A.superBlocks.copyCode A.factor
  have c0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr ρpos).ne'
  refine ⟨ρ, c, ρpos, hc, hρ, h1, h2, h3, A.superBlocks_even, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := A.superBlocks.span x (evenCentral_of_superCentral hx)
    refine Submodule.sum_mem _ fun a _ => ?_
    have : t a • A.superBlocks.p a = (t a * c⁻¹) • (c • A.superBlocks.p a) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · apply superCentral_of_evenCentral
    change x ∈ A.evenCentre
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact A.evenCentre.smul_mem (A.superBlocks.p_mem a) c
    | zero => exact A.evenCentre.zero_mem
    | add y z _ _ hy hz => exact A.evenCentre.add_mem hy hz
    | smul t y _ hy => exact A.evenCentre.smul_mem hy t

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
