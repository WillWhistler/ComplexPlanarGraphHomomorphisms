module

public import SymPlGH.Paper.Section14StepsChannel

/-!
# Two expressions of one map in Kraus form have the same span (Section 14.6, Step 4)

The normal form of a channel in the proof of Lemma 14.17 says that the matrices `G_l` in any expression
`Φ(X) = ∑_l G_l X G_l^*` span one space, two such expressions of one map having the same span.

* `kraus_quad`: for a linear form `f(X) = ∑_{a,b} w(a,b) X(a,b)`, the sum `∑_l |f(G_l)|²` is read off the
  values of `Φ` at the matrix units.
* `kraus_span_eq`: if `∑_l G_l X G_l^* = ∑_m H_m X H_m^*` for every `X`, then `span {G_l} = span {H_m}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannel

open Matrix
open scoped ComplexConjugate

variable {ι L M : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype M]

theorem kraus_single_apply (G : L → Matrix ι ι ℂ) (a b c e : ι) :
    kraus G (Matrix.single b e 1) a c = ∑ l, G l a b * conj (G l c e) := by
  have h1 : ∀ l y, (G l * (Matrix.single b e 1 : Matrix ι ι ℂ)) a y = if y = e then G l a b else 0 := by
    intro l y
    by_cases hy : y = e
    · subst hy
      rw [Matrix.mul_apply, Finset.sum_eq_single b (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx])
        (by simp)]
      simp [Matrix.single_apply]
    · rw [if_neg hy, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by simp [Matrix.single_apply, Ne.symm hy]
  simp only [kraus, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single e (fun y _ hy => by rw [h1, if_neg hy, zero_mul]) (by simp),
    h1, if_pos rfl, conjTranspose_apply]
  rfl

/-- `∑_l f(G_l) conj f(G_l)` from the values of `Φ` at the matrix units. -/
theorem kraus_quad (G : L → Matrix ι ι ℂ) (w : ι → ι → ℂ) :
    ∑ l, (∑ a, ∑ b, w a b * G l a b) * conj (∑ c, ∑ e, w c e * G l c e) =
      ∑ a, ∑ b, ∑ c, ∑ e, w c e * conj (w a b) * kraus G (Matrix.single e b 1) c a := by
  simp only [kraus_single_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem dual_apply_eq (f : Module.Dual ℂ (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    f X = ∑ a, ∑ b, f (Matrix.single a b 1) * X a b := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

theorem span_le_of_kraus (G : L → Matrix ι ι ℂ) (H : M → Matrix ι ι ℂ) (h : ∀ X, kraus G X = kraus H X) :
    Submodule.span ℂ (Set.range G) ≤ Submodule.span ℂ (Set.range H) := by
  rw [Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  by_contra hl
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hl inferInstance
  set w : ι → ι → ℂ := fun a b => f (Matrix.single a b 1)
  have hH : ∀ m, f (H m) = 0 := fun m => by
    have : f (H m) ∈ (Submodule.span ℂ (Set.range H)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨m, rfl⟩)
    rw [hmap] at this
    exact this
  have qG := kraus_quad G w
  have qH := kraus_quad H w
  simp only [h] at qG
  rw [← qH] at qG
  simp only [w, ← dual_apply_eq, hH, zero_mul, Finset.sum_const_zero] at qG
  have nn : ∀ l', 0 ≤ Complex.normSq (f (G l')) := fun _ => Complex.normSq_nonneg _
  have qG' : ∑ l', (Complex.normSq (f (G l')) : ℂ) = 0 := by
    rw [← qG]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Complex.mul_conj]
  have : ∑ l', Complex.normSq (f (G l')) = 0 := by exact_mod_cast qG'
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ => nn l').mp this l (Finset.mem_univ _)
  exact hf (Complex.normSq_eq_zero.mp z)

/-- **Two expressions of one map in Kraus form have the same span.** -/
theorem kraus_span_eq (G : L → Matrix ι ι ℂ) (H : M → Matrix ι ι ℂ) (h : ∀ X, kraus G X = kraus H X) :
    Submodule.span ℂ (Set.range G) = Submodule.span ℂ (Set.range H) :=
  le_antisymm (span_le_of_kraus G H h) (span_le_of_kraus H G fun X => (h X).symm)

end SymPlGH.Paper.StepsChannel
