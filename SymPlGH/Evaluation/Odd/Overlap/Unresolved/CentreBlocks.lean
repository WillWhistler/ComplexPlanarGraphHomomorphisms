module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RankOneR1

/-!
# The graded centre of an actual unital subalgebra (Theorem 15.22)

Theorem 15.22.

Let `Q` be an actual orthogonal projection of the site onto a graded unital `*`-subalgebra `U`, and
`z_d` the block units of `U` (`Algebra.Super.gradedBlocks`).

* `avgL 1 = ∑_v v v^*` is `∑ c_d z_d` with `c_d > 0` (`centre_coeff`).
* `T = avgOp Q * Q` is `∑ c_d |ẑ_d⟩⟨ẑ_d|`, `ẑ_d` the normalized block units (`T_eq`); by Lemma 13.1 all
  `c_d` are equal, and `T / c` is the actual centre projection `Z = ∑ |ẑ_d⟩⟨ẑ_d|` (`centre_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- A homogeneous orthonormal basis of the range of an actual projection onto a graded unital
`*`-subalgebra. -/
theorem exists_basis_of_proj {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (U : Algebra.Super.GradedStarSub (sitePar S t))
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) :
    ∃ (k0 k1 : ℕ) (b : Fin k0 ⊕ Fin k1 → WordSiteIdx S [t] → ℂ) (pv : Fin k0 ⊕ Fin k1 → ZMod 2),
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      (∀ i y, b i y ≠ 0 → wordParity S y = pv i) ∧
      Q = ∑ i, vecMulVec (b i) (star (b i)) ∧
      (∀ i, matOf (b i) ∈ U.carrier) ∧
      (∀ i, Algebra.Super.IsHom (sitePar S t) (pv i) (matOf (b i))) ∧
      (∀ i j, ((matOf (b i))ᴴ * matOf (b j)).trace = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range fun i => matOf (b i)) = Subalgebra.toSubmodule U.carrier := by
  classical
  obtain ⟨idem, herm, into, fix⟩ := hP
  obtain ⟨k0, k1, b, orth, hom, -, hsum⟩ := exists_homBasis C hQ idem herm
  have Qb : ∀ i, Q *ᵥ b i = b i := by
    intro i
    rw [hsum, sum_vecMulVec_mulVec]
    simp only [orth]
    simp [Finset.sum_ite_eq']
  have hv : ∀ i, matOf (b i) ∈ U.carrier := by
    intro i
    have : actOn Q (matOf (b i)) = matOf (b i) := by
      rw [actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf (matOf (b i))) = matOf (b i)
      rw [vecOf_matOf, Qb]
    rw [← this]; exact into _
  refine ⟨k0, k1, b, Sum.elim (fun _ => 0) (fun _ => 1), orth, hom, hsum, hv, ?_, ?_, ?_⟩
  · intro i a c h
    have := hom i ((a, c), ()) h
    simp only [wordParity, siteParity, add_zero] at this
    exact this
  · intro i j; rw [trace_matOf, orth]
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hv i
    · intro x hx
      rw [← fix x hx, actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf x) ∈ _
      rw [hsum, sum_vecMulVec_mulVec, matOf_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The trace of `yᴴ y` is the sum of the squared moduli of the entries. -/
theorem trace_star_mul_self_eq {n : Type} [Fintype n] (y : Matrix n n ℂ) :
    (yᴴ * y).trace = ((∑ i, ∑ j, Complex.normSq (y j i) : ℝ) : ℂ) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]; rfl

/-- The vector action of a rank-one projection on the site algebra. -/
theorem actOn_vecMulVec {t : Fin S.types} (e : WordSiteIdx S [t] → ℂ) (x : SiteMat S t) :
    actOn (vecMulVec e (star e)) x = (star e ⬝ᵥ vecOf x) • matOf e := by
  rw [actOn_eq_matOf]
  change matOf (vecMulVec e (star e) *ᵥ vecOf x) = _
  rw [vecMulVec_mulVec, op_smul_eq_smul]
  ext a b; simp [matOf]

/-- The left partial trace of `∑ i, c i • e i (e i)*` is `∑ i, c i • (matOf (e i) * (matOf (e
    i))ᴴ)`. -/
theorem ptraceL_vecMulVec {t : Fin S.types} {ι : Type} [Fintype ι] (c : ι → ℂ)
    (e : ι → WordSiteIdx S [t] → ℂ) :
    ptraceL (∑ i, c i • vecMulVec (e i) (star (e i))) = ∑ i, c i • (matOf (e i) * (matOf (e i))ᴴ) := by
  ext p q
  simp [ptraceL, matOf, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- An orthonormal family gives an orthogonal projection `∑ |e_i⟩⟨e_i|`. -/
theorem sum_vecMulVec_idem {W ι : Type} [Fintype W] [Fintype ι] [DecidableEq ι] (e : ι → W → ℂ)
    (orth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0) :
    (∑ i, vecMulVec (e i) (star (e i))) * (∑ i, vecMulVec (e i) (star (e i))) =
      ∑ i, vecMulVec (e i) (star (e i)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have : ∀ j, vecMulVec (e i) (star (e i)) * vecMulVec (e j) (star (e j)) =
      if i = j then vecMulVec (e i) (star (e i)) else 0 := by
    intro j
    ext a b
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have hij := orth i j
    simp only [dotProduct, Pi.star_apply] at hij
    have : ∑ x, e i a * star (e i x) * (e j x * star (e j b)) =
        e i a * (∑ x, star (e i x) * e j x) * star (e j b) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hij]
    split_ifs with h
    · subst h; simp [vecMulVec_apply]
    · simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A sum of rank-one maps `e e*` is self-adjoint. -/
theorem sum_vecMulVec_herm {W ι : Type} [Fintype W] [Fintype ι] (e : ι → W → ℂ) :
    (∑ i, vecMulVec (e i) (star (e i)))ᴴ = ∑ i, vecMulVec (e i) (star (e i)) := by
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b; simp [vecMulVec_apply, mul_comm]

/-! ## The block units -/

section Blocks

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
  {t : Fin S.types} (U : Algebra.Super.GradedStarSub (sitePar S t)) {Q : SiteMatrix ℂ S [t] [t]}
  {r : ℕ} (z : Fin r → SiteMat S t)

/-- The block-unit properties of `gradedBlocks`. -/
structure IsBlocks : Prop where
  mem : ∀ d, z d ∈ U.carrier
  ne : ∀ d, z d ≠ 0
  idem : ∀ d, z d * z d = z d
  herm : ∀ d, (z d)ᴴ = z d
  even : ∀ d, Algebra.Super.gradingOp (sitePar S t) * z d = z d * Algebra.Super.gradingOp (sitePar S t)
  central : ∀ d, z d ∈ Algebra.Super.gradedCommutant (sitePar S t) U.carrier
  orth : ∀ d e, d ≠ e → z d * z e = 0
  sum : ∑ d, z d = 1
  span : ∀ w ∈ U.carrier, w ∈ Algebra.Super.gradedCommutant (sitePar S t) U.carrier →
    ∃ c : Fin r → ℂ, w = ∑ d, c d • z d

variable {U z}

/-- A central block idempotent picks out its coefficient from a combination. -/
theorem IsBlocks.mul_sum (hz : IsBlocks U z) (c : Fin r → ℂ) (d : Fin r) :
    z d * ∑ e, c e • z e = c d • z d := by
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  rw [Finset.sum_eq_single d]
  · rw [hz.idem]
  · intro e _ he; rw [hz.orth d e (Ne.symm he), smul_zero]
  · simp

/-- The rank of a block unit, a positive real. -/
def blockRank (z : Fin r → SiteMat S t) (d : Fin r) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (z d j i)

/-- The trace of a central block idempotent is its rank. -/
theorem IsBlocks.trace_eq (hz : IsBlocks U z) (d : Fin r) :
    (z d).trace = (blockRank z d : ℂ) := by
  rw [blockRank, ← trace_star_mul_self_eq, hz.herm, hz.idem]

/-- The ranks of the central block idempotents are positive. -/
theorem IsBlocks.rank_pos (hz : IsBlocks U z) (d : Fin r) : 0 < blockRank z d := by
  rcases (show 0 ≤ blockRank z d from Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hz.ne d
    have : ((z d)ᴴ * z d).trace = 0 := by
      have e := trace_star_mul_self_eq (z d)
      rw [e]
      have h' : (∑ i, ∑ j, Complex.normSq (z d j i) : ℝ) = 0 := h.symm
      rw [h']; simp
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp this

end Blocks

end Structure

end SymPlGH.Evaluation.Odd.Overlap
