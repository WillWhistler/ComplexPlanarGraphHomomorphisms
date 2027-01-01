module

public import SymPlGH.Decision.Spaces.Pair.GradePair
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Literature.CompactOpeningPointCutCoherence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pair data of an opened strand on a unit component

See Section 43 and Lemma 43.6: the pair criterion is applied in detector form over the **entire pointed
regular frame**. Here `P=F(A)` and `Z_P` is the range of `1_K ⊗ P_zero` in `F(AA)`, using the free
product comparisons, and the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is isometric by the graded coisometry law in the
physical grade coordinates (Section 17, Lemmas 43.6 and 17.15).

An opened strand on a unit component (`StrandComponent`) carries an abelian group on its positions
with the vacuum as zero, and the split `S_ab = Δ (Π_a ⊗ Π_b)` satisfies `S_ab S_ab^* = Π_(a+b) / s`
(`StrandComponent.exists_positionGroup`). This is the graded coisometry law for the opened product
(`StrandComponent.coiso_of_split`), so a range of the grade-zero pairs and a unitary half-braiding
of it with the strand give the data of the pair criterion for the single letter `P = A`
(`StrandComponent.exists_pairData`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Words SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace StrandComponent

variable {R : PositiveRead D} (K : StrandComponent R)

/-- **The graded coisometry law** from the split law of the position group:
`m (Π_a ⊗ Π_b) m^* = Π_(a+b) / s` for the opened product `m`. -/
theorem coiso_of_split [AddCommGroup K.ι]
    (split : ∀ a b, K.split a b ≫ D.adjoint (K.split a b) = ((K.s : ℂ))⁻¹ • K.proj (a + b))
    (c e : K.ι) :
    D.adjoint K.A.mul ≫ (K.proj c ⊗ₘ K.proj e) ≫ K.A.mul = ((K.s : ℂ))⁻¹ • K.proj (c + e) := by
  have hsq (a : K.ι) : K.proj a ≫ K.proj a = K.proj a := (K.mul a a).trans (ite_eq_left rfl)
  have h := split c e
  rw [StrandComponent.split, D.adjoint_comp, D.adjoint_adjoint,
    SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom D, K.adj, K.adj,
    Category.assoc, ← Category.assoc (K.proj c ⊗ₘ K.proj e), tensorHom_comp_tensorHom, hsq, hsq] at h
  exact h

/-- **The number of positions is `s`**: summing the exposed rows over the positions gives the
specialness `m m^* = 1` times `|ι| / s`, and the strand is nonzero since its closure reads are
positive. -/
theorem card_eq_s : Fintype.card K.ι = K.s := by
  classical
  have hsum : D.adjoint K.A.mul ≫ ((∑ a, K.proj a) ▷ K.A.obj) ≫ K.A.mul =
      ((Fintype.card K.ι : ℂ) * ((K.s : ℂ))⁻¹) • 𝟙 K.A.obj := by
    rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [K.exposed, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [K.sum, MonoidalCategory.id_whiskerRight, Category.id_comp, K.A.special] at hsum
  have hne : 𝟙 K.A.obj ≠ 0 := by
    intro h0
    have hp : K.proj K.vac = 0 := by rw [← Category.comp_id (K.proj K.vac), h0, Limits.comp_zero]
    have hc := K.closure K.vac
    rw [hp] at hc
    have h0' : (letI := frobeniusPairing K.A; closureRead R (0 : K.A.obj ⟶ K.A.obj)) = 0 := by
      let _ := frobeniusPairing K.A
      unfold closureRead
      simp
    rw [h0'] at hc
    have := K.d_pos
    have hd : (K.d : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    exact hd hc.symm
  have hc : (Fintype.card K.ι : ℂ) * ((K.s : ℂ))⁻¹ = 1 := by
    by_contra hc
    apply hne
    have h1 : (1 - (Fintype.card K.ι : ℂ) * ((K.s : ℂ))⁻¹) • 𝟙 K.A.obj = 0 := by
      rw [sub_smul, one_smul, ← hsum, sub_self]
    exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm hc))
  have hs : (K.s : ℂ) ≠ 0 := by exact_mod_cast K.s_pos.ne'
  have : (Fintype.card K.ι : ℂ) = K.s := by
    rw [mul_inv_eq_one₀ hs] at hc; exact hc
  exact_mod_cast this

end StrandComponent

end SymPlGH.Evaluation.Odd.Fine
