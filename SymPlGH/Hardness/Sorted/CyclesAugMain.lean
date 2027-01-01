module

public import SymPlGH.Hardness.Sorted.CyclesAugRel

/-!
# The factorization of every plane network

Theorem 27.6 for the networks of Lemma 27.9. The network
polynomial of `N` is that of its plane augmentation `aug N P` with the
halves `a⁺` at the identity (parameters one) and the spokes at the
projection (parameters zero) (`Z_eq_aeval`). On the augmentation no prime
factor of `Z` mixes two groups (`noMixedPrime_aug`), so it has a
factorization (`Net.nonempty_factorization_of_noMixedPrime`), and the
specialization of a factorization, renormalized at `Z(0) = 1`, is one of
`N` (`nonempty_factorization_of_aug`). Hence every plane network over a
class with cut binaries has a factorization (`nonempty_factorization`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial
open SymPlGH.Hardness.Sorted
open scoped Classical

/-- Degree in `w` after a substitution that is free of `w` except at `w'`,
where it has degree at most `k`. -/
theorem degreeOf_aeval_le_of {σ τ K : Type} [Field K] (f : σ → MvPolynomial τ K) (w : τ) (w' : σ)
    (k : ℕ) (hf : ∀ v, v ≠ w' → degreeOf w (f v) = 0) (hw : degreeOf w (f w') ≤ k)
    (p : MvPolynomial σ K) : degreeOf w (aeval f p) ≤ k * degreeOf w' p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun mono hm => ?_)
  rw [aeval_monomial]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [algebraMap_eq, degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  have hterm : ∀ i ∈ mono.support, degreeOf w (f i ^ mono i) ≤ if i = w' then k * mono w' else 0 := by
    intro i _
    refine (degreeOf_pow_le _ _ _).trans ?_
    by_cases hi : i = w'
    · subst hi
      simp only [↓reduceIte]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hw
    · simp only [hi, ↓reduceIte]
      rw [hf i hi, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact Nat.mul_le_mul_left _ (monomial_le_degreeOf w' hm)
  · exact Nat.zero_le _

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Aug

variable [DecidableEq Lk] (N : Net Lk Cn V) (P : PlaneNet N) {group : Fin e → G}

/-! ### The links with an end of degree one carry the zero label -/

/-- With cut binaries, every labelling of nonzero weight vanishes on the exceptional links. -/
theorem forced_exc {K : PlaneClass group} (hcut : CutBinaries K)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) :
    ∀ η, (aug N P).wt A η ≠ 0 → ∀ ℓ, Exc N P ℓ → η ℓ = cube0 := by
  intro η hη ℓ hℓ
  rcases ℓ with a | a | d
  · have hfix : (augRows N P).rotation (lift (a, true)) = lift (a, true) := by
      rw [augRows_rotation_lift]
      exact congrArg lift hℓ
    rcases hs : N.src a with c | v
    · exact Net.forced_of_fixed_con hcut (augRows N P) hfix (c := c)
        (by change vmap N P (N.src a) = _; rw [hs]; rfl) A (hQ c) (hA c) η hη
    · exact Net.forced_of_fixed_var (augRows N P) hfix (v := .inl v)
        (by change vmap N P (N.src a) = _; rw [hs]; rfl) A η hη
  · have hfix : (augRows N P).rotation (lift (a, false)) = lift (a, false) := by
      rw [augRows_rotation_lift]
      exact congrArg lift hℓ
    exact Net.forced_of_fixed_var (augRows N P) hfix (v := .inl (N.tgt a)) rfl A η hη
  · have hinv : (face N P)⁻¹ d = d := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact hℓ.symm
    have hfix : (augRows N P).rotation (spH d) = spH d := by
      rw [augRows_rotation_spH, hinv]
    exact Net.forced_of_fixed_var (augRows N P) hfix (v := .inr (.inr (Quotient.mk _ d))) rfl A η hη

/-- **No prime factor mixes two groups** on the plane augmentation. -/
theorem noMixedPrime_aug [Fintype G] {K : PlaneClass group} (hcut : CutBinaries K) (he : 0 < e)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) : NoMixedPrime ((aug N P).Z group A) :=
  Net.noMixedPrime_of_shared (planeNet_aug N P) A hQ hA hcut he (Exc N P)
    (forced_exc N P hcut A hQ hA) fun x a b ha hb hia hib => rel_shared N P x a b ha hb hia hib

/-! ### The network as a specialization of its augmentation -/

/-- The halves `a` keep their parameters, the halves `a⁺` are put at one and
the spokes at zero. -/
def sub : ALk Lk × G → MvPolynomial (Lk × G) ℂ
  | (.inl a, g) => X (a, g)
  | (.inr (.inl _), _) => 1
  | (.inr (.inr _), _) => 0

/-- A labelling of the augmentation that is `η₁` on the lifted links, `η₂` on the middle links and
    zero on the spokes is admissible exactly when `η₂ = η₁` and `η₁` is admissible. -/
theorem aug_varOK_iff (η₁ η₂ : Lk → Cube e) :
    (aug N P).VarOK (Sum.elim η₁ (Sum.elim η₂ fun _ => cube0)) ↔ η₂ = η₁ ∧ N.VarOK η₁ := by
  let η : ALk Lk → Cube e := Sum.elim η₁ (Sum.elim η₂ fun _ => cube0)
  have hold : ∀ (v : V) (i : Fin e), (∑ ℓ, (aug N P).endCount (.inl v) ℓ * (if η ℓ i then 1 else 0)) =
      ∑ a, ((if N.src a = .inr v then 1 else 0) * (if η₁ a i then 1 else 0) +
        (if N.tgt a = v then 1 else 0) * (if η₂ a i then 1 else 0)) := by
    intro v i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun d : Dart Lk =>
      (aug N P).endCount (.inl v) (.inr (.inr d)) * (if η (.inr (.inr d)) i then 1 else 0))
      fun d _ => by simp [η, cube0], add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (aug N P).endCount (.inl v) (.inl a) = if N.src a = .inr v then 1 else 0 := by
      unfold Net.endCount
      rcases hs : N.src a with c | v'
      · simp [aug, vmap, hs]
      · simp [aug, vmap, hs]
    have e2 : (aug N P).endCount (.inl v) (.inr (.inl a)) = if N.tgt a = v then 1 else 0 := by
      unfold Net.endCount
      simp [aug]
    rw [e1, e2]
    rfl
  have hm : ∀ (a₀ : Lk) (i : Fin e),
      (∑ ℓ, (aug N P).endCount (.inr (.inl a₀)) ℓ * (if η ℓ i then 1 else 0)) =
        (if η₁ a₀ i then 1 else 0) + (if η₂ a₀ i then 1 else 0) := by
    intro a₀ i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun d : Dart Lk =>
      (aug N P).endCount (.inr (.inl a₀)) (.inr (.inr d)) * (if η (.inr (.inr d)) i then 1 else 0))
      fun d _ => by simp [η, cube0], add_zero]
    have e1 : ∀ a, (aug N P).endCount (.inr (.inl a₀)) (.inl a) = if a = a₀ then 1 else 0 := by
      intro a
      unfold Net.endCount
      rcases hs : N.src a with c | v'
      · simp [aug, vmap, hs]
      · simp [aug, vmap, hs]
    have e2 : ∀ a, (aug N P).endCount (.inr (.inl a₀)) (.inr (.inl a)) = if a = a₀ then 1 else 0 := by
      intro a
      unfold Net.endCount
      simp [aug]
    simp only [e1, e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hh : ∀ (F : Face N P) (i : Fin e),
      (∑ ℓ, (aug N P).endCount (.inr (.inr F)) ℓ * (if η ℓ i then 1 else 0)) = 0 := by
    intro F i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : ∀ a, (aug N P).endCount (.inr (.inr F)) (.inl a) = 0 := by
      intro a
      unfold Net.endCount
      rcases hs : N.src a with c | v'
      · simp [aug, vmap, hs]
      · simp [aug, vmap, hs]
    have e2 : ∀ a, (aug N P).endCount (.inr (.inr F)) (.inr (.inl a)) = 0 := by
      intro a
      unfold Net.endCount
      simp [aug]
    simp [e1, e2, η, cube0]
  constructor
  · intro h
    have heq : η₂ = η₁ := by
      funext a i
      have := h (.inr (.inl a)) i
      rw [hm] at this
      cases h1 : η₁ a i <;> cases h2 : η₂ a i <;> simp_all
    refine ⟨heq, fun v i => ?_⟩
    have := h (.inl v) i
    rw [hold, heq] at this
    convert this using 2 with a
    unfold Net.endCount
    split_ifs <;> simp
  · rintro ⟨rfl, hv⟩
    intro v i
    rcases v with v | a₀ | F
    · rw [hold]
      convert hv v i using 2 with a
      unfold Net.endCount
      split_ifs <;> simp
    · rw [hm]
      cases η₂ a₀ i <;> simp
    · rw [hh]
      exact ⟨0, rfl⟩

/-- The weight of the labelling of the augmentation that is `η₁` on the lifted links, `η₂` on the
    middle links and zero on the spokes is the original weight of `η₁` when `η₂ = η₁`, and zero
    otherwise. -/
theorem aug_wt (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (η₁ η₂ : Lk → Cube e) :
    (aug N P).wt A (Sum.elim η₁ (Sum.elim η₂ fun _ => cube0)) = if η₂ = η₁ then N.wt A η₁ else 0 := by
  unfold Net.wt
  rw [aug_varOK_iff]
  by_cases h : η₂ = η₁
  · simp only [h, true_and, ↓reduceIte]
    rfl
  · simp [h]

/-- A sum over the labellings of the augmentation, by parts. -/
theorem sum_aug_split {M : Type} [AddCommMonoid M] {inst : Fintype (ALk Lk → Cube e)}
    (F : (ALk Lk → Cube e) → M) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) F = ∑ η₁ : Lk → Cube e, ∑ η₂ : Lk → Cube e,
      ∑ η₃ : Dart Lk → Cube e, F (Sum.elim η₁ (Sum.elim η₂ η₃)) := by
  refine (Finset.sum_nbij' (g := fun p : (Lk → Cube e) × (Lk ⊕ Dart Lk → Cube e) =>
      F (Sum.elim p.1 p.2)) (t := Finset.univ) (fun η => (η ∘ Sum.inl, η ∘ Sum.inr))
      (fun p => Sum.elim p.1 p.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun η _ => Sum.elim_comp_inl_inr η)
      (fun p _ => Prod.ext (Sum.elim_comp_inl p.1 p.2) (Sum.elim_comp_inr p.1 p.2))
      (fun η _ => congrArg F (Sum.elim_comp_inl_inr η).symm)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η₁ _ => ?_
  refine (Finset.sum_nbij' (g := fun p : (Lk → Cube e) × (Dart Lk → Cube e) =>
      F (Sum.elim η₁ (Sum.elim p.1 p.2))) (t := Finset.univ) (fun η => (η ∘ Sum.inl, η ∘ Sum.inr))
      (fun p => Sum.elim p.1 p.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun η _ => Sum.elim_comp_inl_inr η)
      (fun p _ => Prod.ext (Sum.elim_comp_inl p.1 p.2) (Sum.elim_comp_inr p.1 p.2))
      (fun η _ => congrArg (fun r => F (Sum.elim η₁ r)) (Sum.elim_comp_inl_inr η).symm)).trans ?_
  rw [Fintype.sum_prod_type]

/-- **The network polynomial of `N` is a specialization of that of its
augmentation.** -/
theorem Z_eq_aeval (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) :
    N.Z group A = aeval (sub (G := G)) ((aug N P).Z group A) := by
  apply MvPolynomial.funext
  intro y
  have hev : eval y (aeval (sub (G := G)) ((aug N P).Z group A)) =
      eval (fun v => eval y (sub v)) ((aug N P).Z group A) := by
    rw [← aeval_eq_eval, comp_aeval_apply]
    rfl
  rw [hev, Net.eval_Z_eq]
  refine Eq.trans ?_ ((aug N P).eval_Z_eq A (fun v => eval y (sub v))).symm
  rw [sum_aug_split]
  refine Finset.sum_congr (by ext; simp) fun η₁ _ => ?_
  rw [Finset.sum_eq_single η₁]
  · rw [Finset.sum_eq_single fun _ => cube0]
    · rw [aug_wt, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      congr 1
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [sub, cube0]
    · intro η₃ _ h3
      obtain ⟨d, i, hdi⟩ : ∃ d i, η₃ d i = true := by
        by_contra h
        push Not at h
        exact h3 (funext fun d => funext fun i => by simpa [cube0] using h d i)
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      rw [Finset.prod_eq_zero (s := Finset.univ) (i := d) (Finset.mem_univ d)
        (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdi, sub]))]
      simp
    · simp
  · intro η₂ _ h2
    refine Finset.sum_eq_zero fun η₃ _ => ?_
    by_cases h3 : η₃ = fun _ => cube0
    · subst h3
      simp only [aug_wt, h2, ↓reduceIte, zero_mul]
    · obtain ⟨d, i, hdi⟩ : ∃ d i, η₃ d i = true := by
        by_contra h
        push Not at h
        exact h3 (funext fun d => funext fun i => by simpa [cube0] using h d i)
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      rw [Finset.prod_eq_zero (s := Finset.univ) (i := d) (Finset.mem_univ d)
        (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hdi, sub]))]
      simp
  · simp

/-- The substitution polynomial of another variable has degree zero in `(a, h)`. -/
theorem degreeOf_sub (a : Lk) (h : G) (v : ALk Lk × G) (hv : v ≠ (.inl a, h)) :
    degreeOf (a, h) (sub v) = 0 := by
  rcases v with ⟨b | b | d, g⟩
  · simp only [sub]
    rw [degreeOf_X_of_ne]
    intro hab
    apply hv
    simp only [Prod.mk.injEq] at hab ⊢
    rw [hab.1, hab.2]
    exact ⟨rfl, rfl⟩
  · simp [sub]
  · simp [sub]

/-- **A factorization of the augmentation gives one of `N`** (Lemma 27.8: the
added edges are set to `J` and the companion halves to `I`), renormalized by
`Z(0) = 1` (Section 27). -/
theorem nonempty_factorization_of_aug (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (F : (aug N P).Factorization group A) :
    Nonempty (N.Factorization group A) := by
  have hZ : N.Z group A = C 1 * ∏ g, (aeval (sub (G := G)) (F.L g)) ^ mult group g.1 := by
    rw [Z_eq_aeval N P A, F.eq, map_prod, map_one, one_mul]
    simp only [map_pow]
  obtain ⟨L', heq, hL'⟩ := normalize_factorization hZ (N.constantCoeff_Z hA)
  have hdeg : ∀ g a h, degreeOf (a, h) (aeval (sub (G := G)) (F.L g)) ≤
      degreeOf (.inl a, h) (F.L g) := by
    intro g a h
    have := degreeOf_aeval_le_of (sub (G := G)) (a, h) (.inl a, h) 1 (degreeOf_sub a h)
      (by simp [sub, degreeOf_X]) (F.L g)
    simpa using this
  exact ⟨⟨L', heq, fun g => (hL' g).1, fun g a => ((hL' g).2 (a, g.1)).trans
    ((hdeg g a g.1).trans (F.affine g (.inl a))),
    fun g a h hh => Nat.le_zero.mp (((hL' g).2 (a, h)).trans ((hdeg g a h).trans
      (le_of_eq (F.free g (.inl a) h hh))))⟩⟩

end Aug

/-- **(Theorem 27.6) for every plane network over a class with cut
binaries**: the factorization `Z = ∏_g L_g^{m_g}` with `L_g(0) = 1`, `L_g`
multi-affine in the parameters of its group and free of the others. -/
theorem nonempty_factorization [Fintype G] {group : Fin e → G} {K : PlaneClass group}
    (hcut : CutBinaries K) (he : 0 < e) [DecidableEq Lk] (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) : Nonempty (N.Factorization group A) := by
  obtain ⟨F⟩ := Net.nonempty_factorization_of_noMixedPrime (Aug.planeNet_aug N P) A hQ hA hcut he
    (Aug.noMixedPrime_aug N P hcut he A hQ hA)
  exact Aug.nonempty_factorization_of_aug N P A hA F

end SymPlGH.Hardness.Sorted.Cycles
