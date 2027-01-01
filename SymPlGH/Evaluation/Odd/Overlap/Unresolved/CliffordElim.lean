module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.Perm.Basic
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotReorder

/-!
# Products of paired Clifford generators on a common eigenvector

See Section 15.

Let `C_a` be pairwise anticommuting self-adjoint involutions, paired by a fixed-point-free involution
`a ↦ a'`, and `χ` an eigenvector of every `J_a = i C_a C_{a'}`. For a list of distinct generators:

* if the list is closed under the pairing, its ordered product acts on `χ` by a scalar of modulus
  one (`clifford_phase`);
* if it contains some `C_a` but not `C_{a'}`, then for every `Y` supercommuting with all `C_b` by one
  sign, `⟨χ, Y ∏ C χ⟩ = 0` (`clifford_zero`): the product anticommutes with `J_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [DecidableEq A]
  (Cm : A → Matrix ι ι ℂ) (pa : A → A)

/-- The hypotheses: self-adjoint involutions, pairwise anticommuting, paired without fixed points. -/
structure CliffordFamily : Prop where
  sq : ∀ a, Cm a * Cm a = 1
  anti : ∀ a c, a ≠ c → Cm a * Cm c = -(Cm c * Cm a)
  herm : ∀ a, (Cm a)ᴴ = Cm a
  invol : ∀ a, pa (pa a) = a
  nofix : ∀ a, pa a ≠ a

variable {Cm pa}

/-- Moving one generator of a product of distinct generators to the front. -/
theorem prod_move_front (hC : CliffordFamily Cm pa) {c : A} :
    ∀ l : List A, l.Nodup → c ∈ l →
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (l.map Cm).prod = s • (Cm c * ((l.erase c).map Cm).prod)
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, nd, h => by
    rw [List.nodup_cons] at nd
    by_cases hb : b = c
    · subst hb
      exact ⟨1, Or.inl rfl, by simp⟩
    · have hc : c ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hb)
      obtain ⟨s, hs, e⟩ := prod_move_front hC l nd.2 hc
      refine ⟨-s, ?_, ?_⟩
      · rcases hs with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg 1)
      · rw [List.map_cons, List.prod_cons, e, List.erase_cons_tail (by simpa using hb),
          List.map_cons, List.prod_cons, Matrix.mul_smul, ← Matrix.mul_assoc, hC.anti b c hb]
        simp [Matrix.mul_assoc]

/-- A sign has modulus one. -/
theorem norm_of_sign {s : ℂ} (h : s = 1 ∨ s = -1) : ‖s‖ = 1 := by
  rcases h with rfl | rfl <;> simp

/-- A number squaring to one has modulus one. -/
theorem norm_of_sq {μ : ℂ} (h : μ * μ = 1) : ‖μ‖ = 1 := by
  have h2 : ‖μ‖ * ‖μ‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg μ]

omit [DecidableEq A] [DecidableEq ι] in
/-- If `i C a C (pa a)` has a common eigenvector with a square-one eigenvalue, then `C a C (pa a)`
    acts on it by a unimodular scalar. -/
theorem pair_mulVec (a : A) {χ : ι → ℂ} (hJa : ∃ μ : ℂ, μ * μ = 1 ∧ (Complex.I • (Cm a * Cm (pa a))) *ᵥ χ = μ • χ) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ (Cm a * Cm (pa a)) *ᵥ χ = ν • χ := by
  obtain ⟨μ, hμ, h⟩ := hJa
  refine ⟨-Complex.I * μ, ?_, ?_⟩
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_of_sq hμ]
  · rw [smul_mulVec] at h
    have := congrArg (fun v => (-Complex.I) • v) h
    simp only [smul_smul] at this
    rwa [show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul] at this

/-- **A pair-closed product acts on the common eigenvector by a phase.** -/
theorem clifford_phase (hC : CliffordFamily Cm pa) (χ : ι → ℂ)
    (hJ : ∀ a, ∃ μ : ℂ, μ * μ = 1 ∧ (Complex.I • (Cm a * Cm (pa a))) *ᵥ χ = μ • χ) :
    ∀ (l : List A), l.Nodup → (∀ a ∈ l, pa a ∈ l) →
      ∃ ν : ℂ, ‖ν‖ = 1 ∧ (l.map Cm).prod *ᵥ χ = ν • χ := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro nd hcl
    match l, hlen, nd, hcl with
    | [], _, _, _ => exact ⟨1, by simp, by simp⟩
    | a :: l, hlen, nd, hcl =>
      have nd' := List.nodup_cons.mp nd
      have hpa : pa a ∈ l :=
        (List.mem_cons.mp (hcl a List.mem_cons_self)).resolve_left (hC.nofix a)
      obtain ⟨s, hs, e⟩ := prod_move_front hC l nd'.2 hpa
      have hl' : ∀ b ∈ l.erase (pa a), pa b ∈ l.erase (pa a) := by
        intro b hb
        obtain ⟨hbpa, hbl⟩ := (nd'.2.mem_erase_iff).mp hb
        refine (nd'.2.mem_erase_iff).mpr ⟨fun h => ?_, ?_⟩
        · have hba : b = a := by rw [← hC.invol b, h, hC.invol]
          exact nd'.1 (hba ▸ hbl)
        · have hpb := hcl b (List.mem_cons_of_mem _ hbl)
          refine (List.mem_cons.mp hpb).resolve_left fun h => hbpa ?_
          rw [← h, hC.invol]
      have hlt : (l.erase (pa a)).length < n := by
        rw [List.length_erase_of_mem hpa, ← hlen]; simp
      obtain ⟨ν', hν', hrest⟩ := ih _ hlt (l.erase (pa a)) rfl (nd'.2.erase _) hl'
      obtain ⟨ν, hν, hpair⟩ := pair_mulVec a (hJ a)
      refine ⟨s * ν * ν', ?_, ?_⟩
      · rw [norm_mul, norm_mul, norm_of_sign hs, hν, hν', one_mul, one_mul]
      · rw [List.map_cons, List.prod_cons, e, Matrix.mul_smul, ← Matrix.mul_assoc, smul_mulVec,
          ← mulVec_mulVec, hrest, mulVec_smul, hpair, smul_smul, smul_smul]
        ring_nf

/-- The sign of moving a product of distinct generators past `J_a`. -/
theorem prod_mul_pair (hC : CliffordFamily Cm pa) (a : A) :
    ∀ l : List A, l.Nodup →
      (l.map Cm).prod * (Cm a * Cm (pa a)) =
        (if (a ∈ l) = (pa a ∈ l) then (1 : ℂ) else -1) • ((Cm a * Cm (pa a)) * (l.map Cm).prod)
  | [], _ => by simp
  | b :: l, nd => by
    have nd' := List.nodup_cons.mp nd
    have ih := prod_mul_pair hC a l nd'.2
    have hb : Cm b * (Cm a * Cm (pa a)) =
        (if b = a ∨ b = pa a then (-1 : ℂ) else 1) • ((Cm a * Cm (pa a)) * Cm b) := by
      by_cases h1 : b = a
      · subst h1
        rw [ite_of (Or.inl rfl), ← Matrix.mul_assoc, hC.sq, Matrix.one_mul,
          Matrix.mul_assoc, hC.anti _ _ (hC.nofix b), Matrix.mul_neg, ← Matrix.mul_assoc, hC.sq,
          Matrix.one_mul]
        simp
      · by_cases h2 : b = pa a
        · subst h2
          rw [ite_of (Or.inr rfl), ← Matrix.mul_assoc, hC.anti (pa a) a (hC.nofix a), Matrix.neg_mul,
            Matrix.mul_assoc, hC.sq, Matrix.mul_one]
          simp
        · rw [ite_of_not (by tauto), one_smul, ← Matrix.mul_assoc, hC.anti _ _ h1, Matrix.neg_mul,
            Matrix.mul_assoc, hC.anti _ _ h2, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, hb,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have hna : a ≠ pa a := Ne.symm (hC.nofix a)
    by_cases h1 : b = a
    · subst h1
      have : pa b ≠ b := hC.nofix b
      simp [nd'.1, this]
      by_cases h3 : pa b ∈ l <;> simp [h3]
    · by_cases h2 : b = pa a
      · subst h2
        simp [h1, nd'.1, hna]
        by_cases h3 : a ∈ l <;> simp [h3]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **A product with an unpaired generator has expectation zero.** -/
theorem clifford_zero (hC : CliffordFamily Cm pa) (χ : ι → ℂ) (a : A)
    (hJa : ∃ μ : ℂ, μ * μ = 1 ∧ (Complex.I • (Cm a * Cm (pa a))) *ᵥ χ = μ • χ)
    (Y : Matrix ι ι ℂ) (σ : ℂ) (hσ : σ * σ = 1) (hY : ∀ b, Y * Cm b = σ • (Cm b * Y))
    (l : List A) (nd : l.Nodup) (ha : a ∈ l) (hpa : pa a ∉ l) :
    star χ ⬝ᵥ ((Y * (l.map Cm).prod) *ᵥ χ) = 0 := by
  obtain ⟨μ, hμ, hJ⟩ := hJa
  set J := Complex.I • (Cm a * Cm (pa a))
  have hYJ : Y * J = J * Y := by
    simp only [J, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, hY, Matrix.smul_mul, Matrix.mul_assoc, hY, Matrix.mul_smul, smul_smul,
      hσ, one_smul, Matrix.mul_assoc]
  have hKJ : (l.map Cm).prod * J = -(J * (l.map Cm).prod) := by
    simp only [J, Matrix.mul_smul, Matrix.smul_mul]
    rw [prod_mul_pair hC a l nd, ite_of_not (by simp [ha, hpa])]
    simp
  have hXJ : (Y * (l.map Cm).prod) * J = -(J * (Y * (l.map Cm).prod)) := by
    rw [Matrix.mul_assoc, hKJ, Matrix.mul_neg, ← Matrix.mul_assoc, hYJ, Matrix.mul_assoc]
  have hJh : Jᴴ = J := by
    simp only [J, conjTranspose_smul, conjTranspose_mul, hC.herm, Complex.star_def, Complex.conj_I]
    rw [hC.anti _ _ (hC.nofix a), neg_smul, smul_neg, neg_neg]
  have hμr : star μ = μ := by
    have : μ = 1 ∨ μ = -1 := by
      have h2 : (μ - 1) * (μ + 1) = 0 := by ring_nf; rw [sq, hμ]; ring
      rcases mul_eq_zero.mp h2 with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    rcases this with rfl | rfl <;> simp
  set X := Y * (l.map Cm).prod
  have e1 : μ * (star χ ⬝ᵥ (X *ᵥ χ)) = -(μ * (star χ ⬝ᵥ (X *ᵥ χ))) := by
    calc μ * (star χ ⬝ᵥ (X *ᵥ χ)) = star χ ⬝ᵥ (X *ᵥ (μ • χ)) := by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
      _ = star χ ⬝ᵥ ((X * J) *ᵥ χ) := by rw [← hJ, mulVec_mulVec]
      _ = -(star χ ⬝ᵥ ((J * X) *ᵥ χ)) := by rw [hXJ, neg_mulVec, dotProduct_neg]
      _ = -(star (J *ᵥ χ) ⬝ᵥ (X *ᵥ χ)) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, hJh]
      _ = -(μ * (star χ ⬝ᵥ (X *ᵥ χ))) := by
          rw [hJ, star_smul, smul_dotProduct, smul_eq_mul, hμr]
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have : (2 : ℂ) * (μ * (star χ ⬝ᵥ (X *ᵥ χ))) = 0 := by rw [two_mul]; nth_rw 1 [e1]; ring
  have h2 := (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact (mul_eq_zero.mp h2).resolve_left hμ0

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
