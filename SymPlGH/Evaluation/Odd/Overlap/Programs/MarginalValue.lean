module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MarginalMap

/-!
# The controlled marginal map at a product of points

See Lemma 12.7.

`marginalMap ρ w i = mul ∘ (traceExcept ⊗ contractExcept ∘ (ρ ⊗ 1)) ∘ copyW w` is actual when the
density `ρ` is (`marginalMap_mem`). At a product of points `e_ζ` it is a nonzero multiple of the
projected marginal (`marginalMap_codePt`):

  `M e_ζ (s, s') = N_ζ T_ζ ∑_{a,b} ψ(a) conj ψ(b) r_i(s, a_i) r_i(b_i, s') ∏_{j ≠ i} r_j(b_j, a_j)`.

The graded density carries the sign `(-1)^{τ(a,b)}`; on every nonzero term the parities of `a`
and `b` agree at `j ≠ i` (the points are even) and the total parities agree (the spinor is
homogeneous), so they agree at `i` too and `τ(a, b) = 0` (`tauI_eq_zero_of_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
variable {m : Fin S.types → ℕ} (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])

/-- The point at the slot `i`. -/
def codeAt : ∀ (w : List (Fin S.types)) (i : Fin w.length), CodeIdx m w → Fin (m w[i])
  | _ :: _, ⟨0, _⟩, ζ => ζ.1
  | _ :: w, ⟨i + 1, h⟩, ζ => codeAt w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2

/-- The product of the traces of the points at the slots other than `i`. -/
def traceCoeff : ∀ (w : List (Fin S.types)), Fin w.length → CodeIdx m w → L.K
  | _ :: w, ⟨0, _⟩, ζ => codeNorm r w ζ.2
  | t :: w, ⟨i + 1, h⟩, ζ => tr (r t ζ.1) * traceCoeff w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2

/-- The coefficient of the projected marginal at a density coordinate `(a, b)`:
`r_i(s, a_i) r_i(b_i, s') ∏_{j ≠ i} r_j(b_j, a_j)`. -/
def margCoeff : ∀ (w : List (Fin S.types)) (i : Fin w.length), CodeIdx m w → SpinIdx S w →
    SpinIdx S w → Fin (S.spin w[i]) → Fin (S.spin w[i]) → L.K
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s' =>
      ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2
  | t :: w, ⟨i + 1, h⟩, ζ, a, b, s, s' =>
      ent (r t ζ.1) b.1 a.1 * margCoeff w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 b.2 s s'

/-- **The controlled marginal map** of the vector `ρ` of a word at its slot `i`. -/
def marginalMap (conj : L.K →+* L.K) {w : List (Fin S.types)} (ρ : SiteTensor L S [] w)
    (i : Fin w.length) : SiteTensor L S w [w[i]] :=
  mulM (B := WordSiteIdx S (w ++ w))
    (mulM (B := WordSiteIdx S [w[i], w[i]]) (siteMul w[i])
      (siteKron (traceExcept L w i)
        (mulM (B := WordSiteIdx S (w ++ w)) (contractExcept L w i)
          (siteKron ρ (1 : SiteTensor L S w w)))))
    (copyW r conj w)

variable {C : ActualCollection L S conj} {r}

/-- The controlled marginal map of an actual state is actual. -/
theorem marginalMap_mem (hr : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    {ρ : SiteTensor L S [] w} (hρ : ρ ∈ C.actual [] w) (i : Fin w.length) :
    marginalMap r conj ρ i ∈ C.actual w [w[i]] :=
  C.comp_mem _ _ (copyW_mem hr w)
    (C.comp_mem _ _
      (C.tensor_mem _ _ (traceExcept_mem C w i)
        (C.comp_mem _ _ (C.tensor_mem _ _ hρ (C.id_mem w)) (contractExcept_mem C w i)))
      (C.mul_mem _))

/-- The full trace of a code point is its code norm. -/
theorem traceAll_codePt : ∀ (w : List (Fin S.types)) (ζ : CodeIdx m w),
    traceAll L w * codePt r w ζ = codeNorm r w ζ • (1 : SiteTensor L S [] [])
  | [], _ => by
    simp only [traceAll, codePt, codeNorm, one_smul]
    exact Matrix.one_mul _
  | t :: w, ζ => by
    rw [codePt_cons, codeNorm]
    unfold traceAll
    erw [siteKron_mul_siteKron, trace_mul (r := r t) ζ.1, traceAll_codePt w ζ.2, kron_scalar_scalar]

/-- Tracing out all slots but `i` of a code point gives its trace coefficient times the resolution
    vector at `i`. -/
theorem traceExcept_codePt : ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w),
    traceExcept L w i * codePt r w ζ = traceCoeff r w i ζ • r w[i] (codeAt w i ζ)
  | t :: w, ⟨0, _⟩, ζ => by
    rw [codePt_cons]
    unfold traceExcept traceCoeff codeAt
    erw [siteKron_mul_siteKron, Matrix.one_mul, traceAll_codePt w ζ.2, kron_smul_right, kron_one_nil]
    rfl
  | t :: w, ⟨i + 1, h⟩, ζ => by
    rw [codePt_cons]
    unfold traceExcept traceCoeff codeAt
    erw [siteKron_mul_siteKron, trace_mul (r := r t) ζ.1,
      traceExcept_codePt w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2, kron_smul_right, scalar_kron, smul_smul,
      mul_comm]
    rfl

/-- Contracting the resolution entries at slot `i` with the contraction coefficients gives the
    marginal coefficients. -/
theorem sum_contractCoeff : ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w)
    (a b : SpinIdx S w) (s s' : Fin (S.spin w[i])),
    ∑ x, ent (r w[i] (codeAt w i ζ)) s x * contractCoeff r w i ζ a b x s' = margCoeff r w i ζ a b s s'
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s' => by
    change ∑ x, ent (r t ζ.1) s x * ((if x = a.1 then 1 else 0) * ent (r t ζ.1) b.1 s' *
      pairCoeff r w ζ.2 a.2 b.2) = ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  | t :: w, ⟨i + 1, h⟩, ζ, a, b, s, s' => by
    change ∑ x, ent (r w[(⟨i, Nat.lt_of_succ_lt_succ h⟩ : Fin w.length)]
        (codeAt w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2)) s x *
      (ent (r t ζ.1) b.1 a.1 * contractCoeff r w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 b.2 x s') =
      ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 b.2 s s'
    rw [← sum_contractCoeff w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 b.2 s s', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- **The controlled marginal map at a product of points.** -/
theorem marginalMap_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    (ρ : SiteTensor L S [] w) (i : Fin w.length) (ζ : CodeIdx m w) (s s' : Fin (S.spin w[i])) :
    (marginalMap r conj ρ i * codePt r w ζ) ((s, s'), ()) () =
      codeNorm r w ζ * traceCoeff r w i ζ *
        ∑ a, ∑ b, ρ (unitOf a b) () * margCoeff r w i ζ a b s s' := by
  unfold marginalMap mulM
  rw [Matrix.mul_assoc, copyW_mul_codePt hr, Matrix.mul_smul, Matrix.mul_assoc]
  erw [siteKron_mul_siteKron, traceExcept_codePt w i ζ, Matrix.mul_assoc]
  have hU : mulM (B := WordSiteIdx S w) (siteKron ρ (1 : SiteTensor L S w w)) (codePt r w ζ) =
      siteKron ρ (codePt r w ζ) := by
    unfold mulM
    conv_lhs => rw [← siteKron_nil_left (codePt r w ζ)]
    erw [siteKron_mul_siteKron, Matrix.mul_one, Matrix.one_mul]
  unfold mulM at hU
  erw [hU, kron_smul_left]
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hk := mul_kron_apply (r w[i] (codeAt w i ζ))
    (contractExcept L w i * siteKron ρ (codePt r w ζ)) s s'
  unfold mulT at hk
  erw [hk]
  have hc : ∀ x, ent (contractExcept L w i * siteKron ρ (codePt r w ζ)) x s' =
      ∑ a, ∑ b, ρ (unitOf a b) () * contractCoeff r w i ζ a b x s' := fun x =>
    contract_codePt hr w i ρ ζ x s'
  simp_rw [hc]
  rw [← mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp_rw [← sum_contractCoeff (r := r) w i ζ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring

end Refine

end SymPlGH.Evaluation.Odd.Overlap
