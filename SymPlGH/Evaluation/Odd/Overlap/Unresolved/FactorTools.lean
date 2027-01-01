module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.CentreResolution

/-!
# Tools for the factorization of a site (Theorem 15.22)

See Section 15.

* `commutant_projection_avg`: the projection onto the graded commutant of an actual graded-simple
  subalgebra is a nonzero multiple of the actual averaging `avgOp Q`;
* `avgOp_mem`: the averaging over `U` maps every graded `*`-subalgebra containing `U` into itself;
* `gC_symm`: supercommutation between graded `*`-subalgebras is symmetric;
* `projectsOnto_mul`: the product of two orthogonal projections, the first preserving the range of
  the second, is the orthogonal projection onto the intersection;
* `infSub`, `topSub`, `topSub_simple`.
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

/-- **The commutant projection is a multiple of the averaging.** -/
theorem commutant_projection_avg {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (A : Algebra.Super.GradedStarSub (sitePar S t))
    (hA : Algebra.Super.GradedSimple A) {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule A.carrier)) :
    ∃ c : ℂ, c ≠ 0 ∧ c • avgOp Q ∈ CActual C [t] [t] ∧ ProjectsOnto (c • avgOp Q)
      (Submodule.span ℂ (Algebra.Super.gradedCommutant (sitePar S t) A.carrier)) := by
  classical
  rcases Nat.eq_zero_or_pos (S.spin t) with hn | hn
  · have sub : Subsingleton (SiteMat S t) := by
      constructor; intro x y; ext a; exact absurd a.2 (by omega)
    have subW : Subsingleton (SiteMatrix ℂ S [t] [t]) := by
      constructor; intro x y; ext a; exact absurd a.1.1.2 (by omega)
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · rw [Subsingleton.elim (1 • avgOp Q) Q]; exact hQ
    · rw [Subsingleton.elim (1 • avgOp Q) Q]
      refine ⟨hP.1, hP.2.1, fun x => ?_, fun x _ => Subsingleton.elim _ _⟩
      rw [Subsingleton.elim (actOn Q x) 0]; exact Submodule.zero_mem _
  have a0 : Fin (S.spin t) := ⟨0, hn⟩
  obtain ⟨idem, herm, into, fix⟩ := hP
  obtain ⟨k0, k1, b, orth, hom, -, hsum⟩ := exists_homBasis C hQ idem herm
  set pv : Fin k0 ⊕ Fin k1 → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1) with hpv_def
  set v : Fin k0 ⊕ Fin k1 → SiteMat S t := fun i => matOf (b i) with hv_def
  have Qb : ∀ i, Q *ᵥ b i = b i := by
    intro i
    rw [hsum, sum_vecMulVec_mulVec]
    simp only [orth]
    simp [Finset.sum_ite_eq']
  have hv : ∀ i, v i ∈ A.carrier := by
    intro i
    have : actOn Q (v i) = v i := by
      rw [actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf (matOf (b i))) = matOf (b i)
      rw [vecOf_matOf, Qb]
    rw [← this]; exact into _
  have hpv : ∀ i, Algebra.Super.IsHom (sitePar S t) (pv i) (v i) := by
    intro i a c h
    have := hom i ((a, c), ()) h
    simp only [wordParity, siteParity, add_zero] at this
    exact this
  have horth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0 := by
    intro i j; rw [hv_def]; simp only; rw [trace_matOf, orth]
  have hspan : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hv i
    · intro x hx
      rw [← fix x hx, actOn_eq_matOf]
      change matOf (Q *ᵥ vecOf x) ∈ _
      rw [hsum, sum_vecMulVec_mulVec, matOf_sum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set c : ℂ := (Fintype.card (Fin k0 ⊕ Fin k1) : ℂ) / (S.spin t : ℂ) with hc_def
  have hn0 : (S.spin t : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : Fintype.card (Fin k0 ⊕ Fin k1) ≠ 0 := by
    intro h0
    have hemp : IsEmpty (Fin k0 ⊕ Fin k1) := Fintype.card_eq_zero_iff.mp h0
    have h1 : (1 : SiteMat S t) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hspan]; exact A.carrier.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    have := congrFun (congrFun h1 a0) a0
    simp at this
  have hc0 : c ≠ 0 := div_ne_zero (by exact_mod_cast hcard) hn0
  have avg1 : Algebra.Super.avgL (sitePar S t) v pv 1 = c • 1 := by
    have := Algebra.Super.avg_of_mem A v pv hv hpv horth hspan hA a0 A.carrier.one_mem
    rw [this, trace_one, Fintype.card_fin, hc_def]
    congr 1
    field_simp
  have onComm : ∀ w ∈ Algebra.Super.gradedCommutant (sitePar S t) A.carrier,
      Algebra.Super.avgL (sitePar S t) v pv w = c • w := by
    intro w hw
    have := Algebra.Super.avgL_mul_right A v pv hv hpv 1 hw
    rw [Matrix.one_mul, avg1, Matrix.smul_mul, Matrix.one_mul] at this
    exact this
  have act : ∀ x, actOn (c⁻¹ • avgOp Q) x = c⁻¹ • Algebra.Super.avgL (sitePar S t) v pv x := by
    intro x
    rw [actOn_smul_left, actOn_avgOp b pv hom hsum]
  have intoC : ∀ x, Algebra.Super.avgL (sitePar S t) v pv x ∈
      Algebra.Super.gradedCommutant (sitePar S t) A.carrier :=
    fun x => Algebra.Super.avgL_mem A v pv hv hpv horth hspan x
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← avgDiagram_eq]; exact CActual.smul_mem C (avgDiagram_mem C hQ) (inv_ne_zero hc0)
  · apply actOn_injective
    intro m
    rw [actOn_mul, act, act, map_smul, onComm _ (intoC m), smul_smul, smul_smul,
      inv_mul_cancel_right₀ hc0]
  · have hcs : star c⁻¹ = c⁻¹ := by
      rw [hc_def, star_inv₀, star_div₀]; simp
    rw [conjTranspose_smul, hcs, avgOp_herm C hQ ⟨idem, herm, into, fix⟩ (fun x hx => A.star_mem x hx)]
  · intro x
    rw [act]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (intoC x))
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw => rw [act, onComm w hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    | zero => ext a b; simp [actOn]
    | add x y _ _ hx hy => rw [actOn_add, hx, hy]
    | smul d x _ hx => rw [actOn_smul, hx]

/-- **The averaging over `U` maps a graded `*`-subalgebra containing `U` into itself.** -/
theorem avgOp_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {U : Algebra.Super.GradedStarSub (sitePar S t)}
    {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t])
    (hP : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (X : Algebra.Super.GradedStarSub (sitePar S t))
    (hUX : U.carrier ≤ X.carrier) {x : SiteMat S t} (hx : x ∈ X.carrier) :
    actOn (avgOp Q) x ∈ X.carrier := by
  classical
  obtain ⟨k0, k1, b, pv, -, hom, hsum, hv, -, -, -⟩ := exists_basis_of_proj C U hQ hP
  rw [actOn_avgOp b pv hom hsum, Algebra.Super.avgL_apply]
  refine X.carrier.sum_mem fun i _ => X.carrier.mul_mem (X.carrier.mul_mem (hUX (hv i)) ?_)
    (X.star_mem _ (hUX (hv i)))
  unfold Algebra.Super.twist; split_ifs
  · exact hx
  · exact X.graded_mem x hx

section Super

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

open Algebra.Super in
/-- **Supercommutation of graded `*`-subalgebras is symmetric.** -/
theorem gC_symm {A B : GradedStarSub par}
    (h : ∀ y ∈ B.carrier, y ∈ gradedCommutant par A.carrier) :
    ∀ x ∈ A.carrier, x ∈ gradedCommutant par B.carrier := by
  intro x hx
  have part : ∀ (p : ZMod 2) (w : Matrix n n ℂ), IsHom par p w → w ∈ A.carrier →
      w ∈ gradedCommutant par B.carrier := by
    intro p w hw hwA
    refine mem_gradedCommutant_of_hom hw fun q y hy hyB => ?_
    have e := (supercommutes_hom_iff hy hw).1 (h y hyB w hwA)
    rw [e, smul_smul, mul_comm q p, sgn_mul_self, one_smul]
  rw [← evenPart_add_oddPart (par := par) x]
  exact gC_add (part 0 _ (isHom_evenPart x) (evenPart_mem hx))
    (part 1 _ (isHom_oddPart x) (oddPart_mem hx))

open Algebra.Super in
/-- The intersection of two graded `*`-subalgebras. -/
def infSub (A B : GradedStarSub par) : GradedStarSub par where
  carrier := A.carrier ⊓ B.carrier
  star_mem x hx := ⟨A.star_mem x hx.1, B.star_mem x hx.2⟩
  graded_mem x hx := ⟨A.graded_mem x hx.1, B.graded_mem x hx.2⟩

open Algebra.Super in
/-- The whole matrix algebra as a graded `*`-subalgebra. -/
def topSub (par : n → ZMod 2) : GradedStarSub par where
  carrier := ⊤
  star_mem _ _ := Algebra.mem_top
  graded_mem _ _ := Algebra.mem_top

open Algebra.Super in
/-- The whole matrix superalgebra is graded-simple. -/
theorem topSub_simple : GradedSimple (topSub par) := by
  intro z _ hz
  by_cases hn : Nonempty n
  · obtain ⟨a0⟩ := hn
    have part : ∀ (p : ZMod 2) (w : Matrix n n ℂ), IsHom par p w →
        (∀ y, Supercommutes par w y) → ∃ c : ℂ, w = c • 1 := by
      intro p w hw hsc
      exact scalar_of_supercommute_all a0 hw fun q y hy => (supercommutes_hom_iff hw hy).1 (hsc y)
    obtain ⟨c0, h0⟩ := part 0 _ (isHom_evenPart z) fun y => (hz y Algebra.mem_top).evenPart
    obtain ⟨c1, h1⟩ := part 1 _ (isHom_oddPart z) fun y => (hz y Algebra.mem_top).oddPart
    refine ⟨c0 + c1, ?_⟩
    rw [← evenPart_add_oddPart (par := par) z, h0, h1, add_smul]
  · refine ⟨0, ?_⟩
    ext a; exact absurd ⟨a⟩ hn

end Super

/-- **The product of two orthogonal projections, the first preserving the range of the second, is
the orthogonal projection onto the intersection.** -/
theorem projectsOnto_mul {t : Fin S.types} {P E : SiteMatrix ℂ S [t] [t]}
    {A X : Submodule ℂ (SiteMat S t)} (hP : ProjectsOnto P A) (hE : ProjectsOnto E X)
    (pres : ∀ x ∈ X, actOn P x ∈ X) : ProjectsOnto (P * E) (A ⊓ X) := by
  obtain ⟨Pi, Ph, Pinto, Pfix⟩ := hP
  obtain ⟨Ei, Eh, Einto, Efix⟩ := hE
  have EPE : E * (P * E) = P * E := by
    apply actOn_injective; intro m
    rw [actOn_mul, actOn_mul, Efix _ (pres _ (Einto m))]
  have comm : E * P = P * E := by
    have h1 : (P * E)ᴴ = E * P := by rw [conjTranspose_mul, Ph, Eh]
    have h2 : (E * (P * E))ᴴ = E * (P * E) := by
      rw [conjTranspose_mul, conjTranspose_mul, Ph, Eh, Matrix.mul_assoc]
    rw [EPE] at h2
    rw [← h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, comm, Matrix.mul_assoc, Ei, ← Matrix.mul_assoc, Pi]
  · rw [conjTranspose_mul, Ph, Eh, comm]
  · intro m
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [actOn_mul]; exact Pinto _
    · rw [← comm, actOn_mul]; exact Einto _
  · intro x hx
    rw [actOn_mul, Efix x (Submodule.mem_inf.mp hx).2, Pfix x (Submodule.mem_inf.mp hx).1]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
