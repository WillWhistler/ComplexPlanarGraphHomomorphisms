module

public import SymPlGH.Evaluation.Odd.Selection.LoopAlgebra

/-!
# Block units from the copies of the centre (Lemma 15.17)

See Lemma 15.17.

For a matching-cut algebra `A`:

* `MatchingCutAlgebra.herm_of_central_idem`: an idempotent of the centre of the vacuum is self-adjoint (its adjoint
  lies in the vacuum and commutes with it, and a normal idempotent is an orthogonal projection);
* `CentralBlocks.ofCopies`: a family of orthogonal idempotents `c_i` of the centre of the vacuum summing to `1`, whose
  span is kept by the moves `θ_g`, gives the block units: its nonzero members (`CentralBlocks.ofBlockUnits`);
* `MatchingCutAlgebra.theta_eq_of_magic`, `theta_mem_span_of_magic`: when every element `c` of a grade moves the
  copies by a scalar matrix, `c c_i = Σ_j M_{ij} c_j c`, the move is `θ_g(c_i) = Σ_j M_{ij} c_j`, in their span;
* `CentralBlocks.ofCopies_S`: the set `S` is the span of the copies; `ofCopies_theta`: the moves permute the copies,
  `θ_g(c_i) = c_j` for some `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators ComplexOrder

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **A normal idempotent matrix is self-adjoint.** -/
theorem herm_of_normal_idem {e : Matrix A.ι A.ι ℂ} (hn : e * eᴴ = eᴴ * e) (he : e * e = e) : eᴴ = e := by
  have he' : eᴴ * eᴴ = eᴴ := by rw [← conjTranspose_mul, he]
  have h0 : (e - eᴴ * e)ᴴ * (e - eᴴ * e) = 0 := by
    have e1 : eᴴ * (eᴴ * e) = eᴴ * e := by rw [← Matrix.mul_assoc, he']
    have e2 : eᴴ * e * e = eᴴ * e := by rw [Matrix.mul_assoc, he]
    have e3 : eᴴ * e * (eᴴ * e) = eᴴ * e := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc eᴴ e eᴴ, hn, ← Matrix.mul_assoc, he', Matrix.mul_assoc, he]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, e3, e2, e1]
    abel
  have hf0 : e - eᴴ * e = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h0
  have he2 : e = eᴴ * e := sub_eq_zero.mp hf0
  calc eᴴ = (eᴴ * e)ᴴ := by rw [← he2]
    _ = eᴴ * e := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    _ = e := he2.symm

/-- **An idempotent of the centre of the vacuum is self-adjoint** (Lemma 15.17). -/
theorem herm_of_central_idem {e : Matrix A.ι A.ι ℂ} (hc : A.grading.Central e) (he : e * e = e) : eᴴ = e := by
  have hs : eᴴ ∈ A.part 0 := by
    have h := A.star_mem (g := 0) hc.1
    rwa [neg_zero] at h
  exact A.herm_of_normal_idem (hc.2 _ hs) he

/-- **A scalar magic matrix moves the copies through the grade** (Lemma 15.17): if every element `c` of the grade `g`
satisfies `c p_i = Σ_j M_{ij} p_j c`, then `θ_g(p_i) = Σ_j M_{ij} p_j`. -/
theorem theta_eq_of_magic {n : ℕ} (p : Fin n → Matrix A.ι A.ι ℂ) (g : A.G) (M : Fin n → Fin n → ℂ)
    (hM : ∀ c ∈ A.part g, ∀ i, c * p i = ∑ j, M i j • (p j * c)) (i : Fin n) :
    (A.split g).theta (p i) = ∑ j, M i j • p j := by
  have hx := fun k => hM _ ((A.split g).x_mem k) i
  calc (A.split g).theta (p i) = ∑ k, (A.split g).x k * p i * (A.split g).y k := rfl
    _ = ∑ k, ∑ j, M i j • (p j * ((A.split g).x k * (A.split g).y k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hx k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ j, M i j • (p j * ∑ k, (A.split g).x k * (A.split g).y k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_sum, Finset.smul_sum]
    _ = ∑ j, M i j • p j := by rw [(A.split g).sum]; simp only [mul_one]

/-- The moves keep the span of the copies when the grades move them by scalar magic matrices. -/
theorem theta_mem_span_of_magic {n : ℕ} (p : Fin n → Matrix A.ι A.ι ℂ)
    (hM : ∀ g, ∃ M : Fin n → Fin n → ℂ, ∀ c ∈ A.part g, ∀ i, c * p i = ∑ j, M i j • (p j * c)) (g : A.G)
    (i : Fin n) : (A.split g).theta (p i) ∈ Submodule.span ℂ (Set.range p) := by
  obtain ⟨M, hMg⟩ := hM g
  rw [A.theta_eq_of_magic p g M hMg i]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end MatchingCutAlgebra

namespace CentralBlocks

variable {A : MatchingCutAlgebra} {n : ℕ} (c : Fin n → Matrix A.ι A.ι ℂ)

/-- The copies that are nonzero. -/
abbrev NonzeroCopy : Type := {i : Fin n // c i ≠ 0}

/-- The nonzero copies, numbered. -/
def nonzeroCopy : Fin (Fintype.card (NonzeroCopy c)) → Matrix A.ι A.ι ℂ :=
  fun a => c ((Fintype.equivFin (NonzeroCopy c)).symm a).1

theorem range_nonzeroCopy_span :
    Submodule.span ℂ (Set.range (nonzeroCopy c)) = Submodule.span ℂ (Set.range c) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : c i = 0
    · rw [SetLike.mem_coe, hi]; exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨Fintype.equivFin (NonzeroCopy c) ⟨i, hi⟩, ?_⟩
      simp only [nonzeroCopy, Equiv.symm_apply_apply]

theorem sum_nonzeroCopy : ∑ a, nonzeroCopy c a = ∑ i, c i := by
  rw [show ∑ a, nonzeroCopy c a = ∑ x : NonzeroCopy c, c x.1 from
    Fintype.sum_equiv (Fintype.equivFin (NonzeroCopy c)).symm _ _ fun _ => rfl]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => c i ≠ 0) (fun i => by simp) c]
  rw [Finset.sum_filter_ne_zero]

variable {c}

/-- **The block units of the copies of the centre** (Lemma 15.17): orthogonal idempotents of the centre of the
vacuum summing to `1`, whose span is kept by the moves `θ_g`; the block units are the nonzero copies. -/
def ofCopies (central : ∀ i, A.grading.Central (c i)) (mul : ∀ i j, c i * c j = if i = j then c i else 0)
    (sum : ∑ i, c i = 1) (theta : ∀ g i, (A.split g).theta (c i) ∈ Submodule.span ℂ (Set.range c)) :
    CentralBlocks A :=
  ofBlockUnits (nonzeroCopy c) (fun _ => central _)
    (fun _ => A.herm_of_central_idem (central _) (by simp only [nonzeroCopy]; rw [mul, ite_eq_left rfl]))
    (fun a b => by
      simp only [nonzeroCopy]
      rw [mul]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hab ((Fintype.equivFin (NonzeroCopy c)).symm.injective (Subtype.ext h))),
          ite_eq_right hab])
    (fun a => ((Fintype.equivFin (NonzeroCopy c)).symm a).2)
    (by rw [sum_nonzeroCopy, sum])
    (fun g _ => by rw [range_nonzeroCopy_span]; exact theta g _)

variable (central : ∀ i, A.grading.Central (c i)) (mul : ∀ i j, c i * c j = if i = j then c i else 0)
  (sum : ∑ i, c i = 1) (theta : ∀ g i, (A.split g).theta (c i) ∈ Submodule.span ℂ (Set.range c))
include central mul sum theta

theorem ofCopies_S : (ofCopies central mul sum theta).S = (Submodule.span ℂ (Set.range c) : Set _) := by
  show ((Submodule.span ℂ (Set.range (nonzeroCopy c)) : Submodule ℂ (Matrix A.ι A.ι ℂ)) :
    Set (Matrix A.ι A.ι ℂ)) = _
  rw [range_nonzeroCopy_span]

theorem ofCopies_p (a : Fin (ofCopies central mul sum theta).r) :
    ∃ i, (ofCopies central mul sum theta).p a = c i ∧ c i ≠ 0 :=
  ⟨_, rfl, ((Fintype.equivFin (NonzeroCopy c)).symm a).2⟩

theorem mem_ofCopies_p {i : Fin n} (hi : c i ≠ 0) :
    ∃ a, (ofCopies central mul sum theta).p a = c i :=
  ⟨Fintype.equivFin (NonzeroCopy c) ⟨i, hi⟩, by
    show nonzeroCopy c _ = c i
    simp only [nonzeroCopy, Equiv.symm_apply_apply]⟩

/-- **The grade splits permute the copies** (Lemma 15.17): `θ_g(c_i) = c_j` for a copy `c_j`. -/
theorem ofCopies_theta (g : A.G) (i : Fin n) : ∃ j, (A.split g).theta (c i) = c j := by
  by_cases hi : c i = 0
  · exact ⟨i, by rw [hi, theta_zero_of]⟩
  · obtain ⟨a, ha⟩ := mem_ofCopies_p central mul sum theta hi
    obtain ⟨b, hb⟩ := (ofCopies central mul sum theta).theta_block g a
    obtain ⟨j, hj, -⟩ := ofCopies_p central mul sum theta b
    exact ⟨j, by rw [← ha, hb, hj]⟩

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection
