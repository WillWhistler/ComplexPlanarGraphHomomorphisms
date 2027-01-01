module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Insertion

/-!
# The dichotomy of the flattenings of a factor

See Section 15.

Let `ψ` be a nonzero vector on a block word `w` whose density has an actual vector, with the
factorization of the word by site factorizations, and let `s` be a slot, the factor `i` of the site
at position `p`, whose one-slot marginal is scalar. For a set `B` of slots, the flattening
`Λ x = E_B(ψψ^* · ι_p x)` of the factor is read by the actual tensor
`M = P_B · L_ρ · ι_p · Q_i` from the site to the word (`P_B` the actual expectation, `L_ρ` the left
multiplication by the density, `ι_p` the insertion of the site, `Q_i` the actual projection onto the
factor). Its Gram matrix `Γ = M^* M` is an actual positive endomorphism of the site, so by Lemma 13.1
`Γ = c P` with `P` an orthogonal projection; `c ≠ 0` and `P` fixes the unit, because the kernel of
`M` lies in the trace-zero part (the trace of `Λ x` is `|ψ|² ntr x`, by the scalar one-slot
marginal), and the range of `P` lies in the factor. The minimality of the factor for projections
gives: `P` maps onto the unit line, and then `Λ x = ntr x · E_B(ψψ^*)` (unit type), or `P` is the
identity on the factor, and then `Λ^† Λ = c' · id`, that is `E_{s}(ρ Λ x) = c' x` (isometric type).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens ntr IsScalar)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- Acting by a product is acting twice. -/
theorem actOn_mul' {t : Fin S.types} (A B : SiteMatrix ℂ S [t] [t]) (x : SiteMat S t) :
    actOn (A * B) x = actOn A (actOn B x) := by
  rw [actOn_eq_matOf, actOn_eq_matOf, actOn_eq_matOf]
  change matOf ((A * B) *ᵥ vecOf x) = matOf (A *ᵥ vecOf (matOf (B *ᵥ vecOf x)))
  rw [vecOf_matOf, mulVec_mulVec]

/-- The action of `A` on `x` is the matrix of `A` applied to the vectorization of `x`. -/
theorem actOn_eq_matOf' {t : Fin S.types} (A : SiteMatrix ℂ S [t] [t]) (x : SiteMat S t) :
    actOn A x = matOf (A *ᵥ vecOf x) :=
  actOn_eq_matOf A x

variable {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)

/-- A matrix lies in a factor of the word factorization exactly when it is the embedding of an
    element of the corresponding site factor. -/
theorem mem_factor_iff (w : List (Fin S.types)) (s : Fin (wordFact F w).m) {p : Fin w.length}
    {i : Fin (F w[p]).m} (hs : slotEquiv F w s = ⟨p, i⟩) (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    X ∈ ((wordFact F w).factor s).carrier ↔ ∃ x : SiteMat S w[p], x ∈ ((F w[p]).factor i).carrier ∧ embedAt w p x = X := by
  change X ∈ (slotSub F w (slotEquiv F w s)).carrier ↔ _
  rw [hs]
  exact Subalgebra.mem_map

/-- **The dichotomy of the flattenings of a factor** (Lemma 15.21 and Theorem 15.22). -/
theorem dich_word (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    (hψ : ψ ≠ 0) (hcol : colOf w (vecOfC (dens ψ)) ∈ CActual C [] w) (s : Fin (wordFact F w).m)
    (h1 : IsScalar ((wordFact F w).marg ψ {s})) (B : Finset (Fin (wordFact F w).m)) :
    (∀ x ∈ ((wordFact F w).factor s).carrier,
      (wordFact F w).flat ψ B x = ntr x • (wordFact F w).marg ψ B) ∨
    ∃ c : ℂ, ∀ x ∈ ((wordFact F w).factor s).carrier,
      (wordFact F w).expect {s} (dens ψ * (wordFact F w).flat ψ B x) = c • x := by
  classical
  obtain ⟨⟨p, i⟩, hs⟩ : ∃ q, slotEquiv F w s = q := ⟨_, rfl⟩
  have hmem := mem_factor_iff F w s hs
  obtain ⟨Q, hQmem, hQ⟩ := (F w[p]).proj i
  obtain ⟨hQQ, hQh, hQin, hQfix⟩ := hQ
  obtain ⟨PB, hPBmem, hPB⟩ := exists_expect_actual F w B
  have a0 : SpinIdx S w := Classical.arbitrary _
  have : Nonempty (Fin (S.spin w[p])) := ⟨spinComp w a0 p⟩
  have hnt : (Fintype.card (Fin (S.spin w[p])) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnw : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hN : star ψ ⬝ᵥ ψ ≠ 0 := Algebra.Super.star_dot_self_ne_zero hψ
  -- the factor as a set
  set A := ((F w[p]).factor i).carrier with hA
  have hfac : ∀ x, actOn Q x ∈ A := fun x => hQin x
  have hfix : ∀ x ∈ A, actOn Q x = x := fun x hx => hQfix x hx
  -- the flattening of the site
  set Λ : SiteMat S w[p] → Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
    fun x => (wordFact F w).flat ψ B (embedAt w p x) with hΛ
  set M' := PB * leftMul (L := L) w (vecOfC (dens ψ)) * insertM w p with hM'
  set M := M' * Q with hM
  have hM'mem : M' ∈ CActual C [w[p]] w :=
    CActual.mul_mem C (CActual.mul_mem C hPBmem (leftMul_mem C w hcol)) (insertM_mem C w p)
  have hMmem : M ∈ CActual C [w[p]] w := CActual.mul_mem C hM'mem hQmem
  have hins : ∀ z : SiteMat S w[p], insertM w p *ᵥ vecOf z = vecOfC (embedAt w p z) := by
    intro z; rw [← opOf_insertM w p z, vecOfC_opOf]
  have hread : ∀ u, M *ᵥ u = vecOfC (Λ (actOn Q (matOf u))) := by
    intro u
    have hQv : Q *ᵥ u = vecOf (actOn Q (matOf u)) := by
      rw [actOn_eq_matOf', vecOf_matOf, vecOf_matOf]
    rw [hM, hM', ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hQv, hins, leftMul_mulVec,
      opOf_vecOfC, opOf_vecOfC, hPB, opOf_vecOfC]
    rfl
  have hreadA : ∀ x ∈ A, M *ᵥ vecOf x = vecOfC (Λ x) := by
    intro x hx; rw [hread, matOf_vecOf, hfix x hx]
  -- the trace of the flattening
  have htrΛ : ∀ x ∈ A, (Λ x).trace = (star ψ ⬝ᵥ ψ) * ntr x := by
    intro x hx
    have hX : embedAt w p x ∈ (wordFact F w).alg {s} := by
      rw [Algebra.Super.Factorization.alg_singleton]; exact (hmem _).2 ⟨x, hx, rfl⟩
    have e1 : (Λ x).trace = (dens ψ * embedAt w p x).trace := by
      rw [hΛ]; exact (wordFact F w).trace_expect B _
    rw [e1, ← (wordFact F w).trace_expect_mul_mem {s} (dens ψ) hX]
    change ((wordFact F w).marg ψ {s} * embedAt w p x).trace = _
    rw [(wordFact F w).marg_eq_of_scalar ψ h1, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul]
    have hn := ntr_embedAt w p x
    unfold Algebra.Super.ntr at hn ⊢
    rw [div_eq_iff hnw] at hn
    rw [hn]
    field_simp
  -- the kernel of `M` lies in the trace-zero part
  have hker : ∀ u, M *ᵥ u = 0 → star (vecOf (1 : SiteMat S w[p])) ⬝ᵥ u = 0 := by
    intro u hu
    rw [hread] at hu
    have h0 : Λ (actOn Q (matOf u)) = 0 := by
      have := congrArg opOf hu
      rwa [opOf_vecOfC, opOf_zero] at this
    have ht := htrΛ _ (hfac (matOf u))
    rw [h0, trace_zero] at ht
    have hn0 : ntr (actOn Q (matOf u)) = 0 := by
      rcases mul_eq_zero.1 ht.symm with h | h
      · exact absurd h hN
      · exact h
    rw [Algebra.Super.ntr, div_eq_zero_iff] at hn0
    have htr0 : (actOn Q (matOf u)).trace = 0 := hn0.resolve_right hnt
    have e : ((1 : SiteMat S w[p])ᴴ * actOn Q (matOf u)).trace = (actOn Q (matOf u)).trace := by
      rw [conjTranspose_one, Matrix.one_mul]
    rw [trace_actOn_herm hQh, hfix 1 A.one_mem, trace_eq_dot, vecOf_matOf] at e
    rw [e, htr0]
  -- Lemma 13.1 on the Gram matrix
  have hΓmem : Mᴴ * M ∈ CActual C [w[p]] [w[p]] := CActual.mul_mem C (CActual.adj_mem C hMmem) hMmem
  obtain ⟨c, P, -, hPP, hPh, hΓ⟩ := CActual.r1 C hΓmem (posSemidef_conjTranspose_mul_self M)
  have hgram : ∀ u u', star u' ⬝ᵥ ((Mᴴ * M) *ᵥ u) = star (M *ᵥ u') ⬝ᵥ (M *ᵥ u) := by
    intro u u'
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have hc : (c : ℂ) ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul, conjTranspose_mul_self_eq_zero] at hΓ
    have := hker (vecOf 1) (by rw [hΓ, zero_mulVec])
    rw [← trace_eq_dot, conjTranspose_one, Matrix.one_mul, trace_one] at this
    exact hnt this
  have hPeq : P = (c : ℂ)⁻¹ • (Mᴴ * M) := by
    rw [hΓ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hPmem : P ∈ CActual C [w[p]] [w[p]] := by
    rw [hPeq]; exact CActual.smul_mem C hΓmem (inv_ne_zero hc)
  -- the range of `P` lies in the factor
  have hPrange : ∀ x, actOn P x ∈ A := by
    intro x
    have e : P = Q * ((c : ℂ)⁻¹ • (M'ᴴ * M)) := by
      rw [hPeq, hM, conjTranspose_mul, hQh]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [e, actOn_mul']
    exact hfac _
  -- `P` fixes the unit
  have hP1 : actOn P 1 = 1 := by
    set v1 := vecOf (1 : SiteMat S w[p])
    set v := v1 - P *ᵥ v1 with hv
    have hPv : P *ᵥ v = 0 := by
      rw [hv, mulVec_sub, mulVec_mulVec, hPP, sub_self]
    have hMv : M *ᵥ v = 0 := by
      have e := hgram v v
      rw [hΓ, smul_mulVec, hPv, smul_zero, dotProduct_zero] at e
      exact dotProduct_star_self_eq_zero.1 e.symm
    have h1v := hker v hMv
    have h2v : star (P *ᵥ v1) ⬝ᵥ v = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, hPh, hPv, dotProduct_zero]
    have hvv : star v ⬝ᵥ v = 0 := by
      rw [hv, star_sub, sub_dotProduct, h1v]
      rw [hv] at h2v
      rw [h2v, sub_zero]
    have hv0 := dotProduct_star_self_eq_zero.1 hvv
    rw [actOn_eq_matOf']
    have : P *ᵥ v1 = v1 := by
      rw [hv] at hv0; exact (sub_eq_zero.1 hv0).symm
    rw [this, matOf_vecOf]
  -- the Gram identity on the factor
  have hG : ∀ x ∈ A, ∀ y ∈ A, ((Λ y)ᴴ * Λ x).trace = c * (yᴴ * actOn P x).trace := by
    intro x hx y hy
    rw [← dot_vecOfC, ← hreadA x hx, ← hreadA y hy, ← hgram, hΓ, smul_mulVec, dotProduct_smul,
      smul_eq_mul, actOn_eq_matOf', trace_eq_dot, vecOf_matOf]
  have hΛsub : ∀ x : SiteMat S w[p], ∀ a : ℂ, Λ (x - a • 1) = Λ x - a • Λ 1 := by
    intro x a
    simp only [hΛ, Algebra.Super.Factorization.flat]
    have e : embedAt w p (x - a • 1) = embedAt w p x - a • embedAt w p 1 := by
      have := map_sub (embedAlg w p) x (a • 1)
      rw [map_smul] at this
      exact this
    rw [e, Matrix.mul_sub, Matrix.mul_smul, map_sub, map_smul]
  rcases (F w[p]).minimal i P hPmem hPP hPh hPrange hP1 with hunit | hiso
  · -- unit type
    left
    intro X hX
    obtain ⟨x, hx, rfl⟩ := (hmem X).1 hX
    set x0 := x - ntr x • 1 with hx0
    have hx0A : x0 ∈ A := A.sub_mem hx (A.smul_mem A.one_mem _)
    have htr0 : x0.trace = 0 := by
      rw [hx0, trace_sub, trace_smul, trace_one, Algebra.Super.ntr, smul_eq_mul,
        div_mul_cancel₀ _ hnt, sub_self]
    obtain ⟨d, hd⟩ := hunit x0
    have e := hG x0 hx0A x0 hx0A
    rw [hd, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_conjTranspose, htr0, star_zero,
      smul_zero, mul_zero, trace_conjTranspose_mul_self_eq_zero_iff] at e
    have h := hΛsub x (ntr x)
    rw [← hx0, e, eq_comm, sub_eq_zero] at h
    rw [ntr_embedAt]
    change Λ x = _
    rw [h]
    refine congrArg (ntr x • ·) ?_
    simp only [hΛ, Algebra.Super.Factorization.flat, LabelledProd.embedAt_one, Matrix.mul_one]
    rfl
  · -- isometric type
    right
    refine ⟨(c : ℂ) * Fintype.card (Fin (S.spin w[p])) / Fintype.card (SpinIdx S w), ?_⟩
    intro X hX
    obtain ⟨x, hx, rfl⟩ := (hmem X).1 hX
    have hXs : ∀ y ∈ A, embedAt w p y ∈ (wordFact F w).alg {s} := fun y hy => by
      rw [Algebra.Super.Factorization.alg_singleton]; exact (hmem _).2 ⟨y, hy, rfl⟩
    refine (wordFact F w).eq_of_trace_mul {s} ((wordFact F w).expect_mem _ _)
      (Subalgebra.smul_mem _ (hXs x hx) _) fun a ha => ?_
    rw [Algebra.Super.Factorization.alg_singleton] at ha
    obtain ⟨y, hy, rfl⟩ := (hmem a).1 ha
    have hyA : yᴴ ∈ A := ((F w[p]).factor i).star_mem y hy
    have e1 : ((wordFact F w).expect {s} (dens ψ * Λ x) * embedAt w p y).trace =
        ((Λ yᴴ)ᴴ * Λ x).trace := by
      rw [(wordFact F w).trace_expect_mul_mem {s} _ (hXs y hy)]
      have : (Λ yᴴ)ᴴ = (wordFact F w).expect B (embedAt w p y * dens ψ) := by
        rw [hΛ]
        simp only [Algebra.Super.Factorization.flat]
        rw [(wordFact F w).expect_conjTranspose, conjTranspose_mul, Algebra.Super.dens_herm,
          ← embedAt_conjTranspose, conjTranspose_conjTranspose]
      rw [this, (wordFact F w).trace_expect_mul_mem B _ ((wordFact F w).flat_mem ψ B _),
        trace_mul_cycle]
    change ((wordFact F w).expect {s} (dens ψ * Λ x) * embedAt w p y).trace = _
    rw [e1, hG x hx yᴴ hyA, hiso x hx, conjTranspose_conjTranspose, Matrix.smul_mul,
      ← embedAt_mul, trace_smul, smul_eq_mul]
    have hn := ntr_embedAt w p (x * y)
    rw [Algebra.Super.ntr, Algebra.Super.ntr, div_eq_iff hnw] at hn
    rw [hn, trace_mul_comm y x]
    field_simp

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
