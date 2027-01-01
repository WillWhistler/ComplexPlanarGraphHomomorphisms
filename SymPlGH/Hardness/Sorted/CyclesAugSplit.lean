module

public import SymPlGH.Hardness.Sorted.PolynomialsNoMix
public import SymPlGH.Hardness.Sorted.CyclesGraph
public import SymPlGH.Hardness.Sorted.CyclesNetPlane

/-!
# Pendant links, separated parts, and prime factors within one group

Theorem 27.6, for the networks of Lemma 27.9. Links whose
label vanishes in every labelling of nonzero weight do not occur in `Z`;
networks whose links split into two parts meeting at no vertex have `Z`
equal to the product of the two parts; and on a plane network in which
any two links sharing a vertex are connected through simple cycles, no
prime factor of `Z` involves parameters of two groups.

* `Net.degreeOf_Z_eq_zero_of_forced`: a link whose label is zero in every
  labelling of nonzero weight does not occur in `Z`.
* `Net.forced_of_pendant`: the link at a variable with a single end.
* `unary_eq_zero`: a normalized unary constraint vanishes off the zero
  label, from the cut binary of the one-leg network (Lemma 27.2: in the
  unary case the Gram matrix has rank one, so the transform is supported
  on just one constant label, here for every label).
* `Net.z_eq_zOn_mul`: the network polynomial of two parts meeting at no
  vertex, besides links forced to zero, is the product of the two parts.
* `Net.noMixedPrime_of_shared`: if any two links sharing a vertex, other than links forced to zero,
  are connected through simple cycles, no prime factor of `Z` involves parameters of two groups (Lemma 27.7:
  a prime involving `z_{ag}` must divide `A_g+B_gz_{ag}`. By degree it has degree one there,
  involves no other variable of the same edge and occurs exactly once in that linear factor; the
  factors for different groups are distinct by the same-edge calculation; with the linkage of Theorem 27.6
  along cycles).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial SymPlGH.TwoSorted
open SymPlGH.Hardness.Sorted
open scoped Classical

variable {e : ℕ} {G : Type}

/-! ### Linkage along a chain -/

section Chain

variable {E Γ K : Type} [Field K] [Fintype Γ]

/-- Linkage carries the involvement of a prime factor along a chain of
edges (Theorem 27.6, by the uniqueness of the factor containing any occurring
variable). -/
theorem degreeOf_ne_zero_iff_of_linked {m : Γ → ℕ} {Z : MvPolynomial (E × Γ) K} (hZ : Z ≠ 0)
    (form : ∀ a, OneEdgeForm m Z a) {g : Γ} {a b : E} (h : Relation.EqvGen (Linked Z g) a b)
    {P : MvPolynomial (E × Γ) K} (hP : Prime P) (hPZ : P ∣ Z) :
    degreeOf (a, g) P ≠ 0 ↔ degreeOf (b, g) P ≠ 0 := by
  induction h generalizing P with
  | rel x y hxy =>
      obtain ⟨Q, hQ, hQZ, hQx, hQy⟩ := hxy
      refine ⟨fun hPx => ?_, fun hPy => ?_⟩
      · have := (prime_factor_of_oneEdgeForm hZ (form x) hP hPZ hPx).2.2.2.2 Q hQ hQZ hQx
        rwa [degreeOf_eq_of_associated this]
      · have := (prime_factor_of_oneEdgeForm hZ (form y) hP hPZ hPy).2.2.2.2 Q hQ hQZ hQy
        rwa [degreeOf_eq_of_associated this]
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact (ih hP hPZ).symm
  | trans x y z _ _ ih1 ih2 => exact (ih1 hP hPZ).trans (ih2 hP hPZ)

end Chain

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V) {group : Fin e → G}

/-! ### Links forced to zero -/

/-- A link whose label is zero in every labelling of nonzero weight does
not occur in `Z`. -/
theorem degreeOf_Z_eq_zero_of_forced (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) {b : Lk}
    (hb : ∀ η, N.wt A η ≠ 0 → η b = cube0) (g : G) : degreeOf (b, g) (N.Z group A) = 0 := by
  rw [degreeOf_eq_sup]
  refine Nat.le_zero.mp (Finset.sup_le fun m hm => ?_)
  have hc := mem_support_iff.mp hm
  rw [coeff_Z] at hc
  obtain ⟨η, hη, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [← (Finset.mem_filter.mp hη).2, deg_apply]
  refine le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_))
  have := congrFun (hb η hw) i
  rw [hi.2] at this
  simp [cube0] at this

/-- The link at a variable with a single end carries the zero label. -/
theorem forced_of_pendant {v : V} {b0 : Lk} (h0 : N.endCount v b0 = 1)
    (h1 : ∀ b, b ≠ b0 → N.endCount v b = 0) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (η : Lk → Cube e) (hη : N.wt A η ≠ 0) : η b0 = cube0 := by
  have hv : N.VarOK η := by
    by_contra h
    exact hη (by simp [wt, h])
  funext i
  have := hv v i
  rw [Finset.sum_eq_single b0 (fun b _ hb => by rw [h1 b hb, zero_mul]) (by simp), h0,
    one_mul] at this
  by_contra hi
  have hi' : η b0 i = true := by simpa [cube0] using hi
  simp [hi'] at this

end Net

/-! ### Normalized unary constraints -/

/-- A cut labelling of the one-leg network is admissible exactly when the boundary label is zero. -/
theorem oneNet_one_varOKcut (β : Cube e) (η : Fin 1 → Cube e) :
    (oneNet 1).VarOKcut 0 β η ↔ β = cube0 := by
  unfold Net.VarOKcut
  simp only [Fin.sum_univ_one, oneNet, reduceCtorEq, ↓reduceIte, zero_mul, zero_add, one_mul]
  constructor
  · intro h
    funext i
    have := h () i
    by_contra hi
    have hi' : β i = true := by simpa [cube0] using hi
    simp [hi'] at this
  · rintro rfl v i
    simp [cube0]

/-- The cut Walsh value of the one-leg network is the constraint value when the boundary label is
    zero. -/
theorem oneNet_one_cutWalsh (group : Fin e → G) (A : (Fin 1 → Cube e) → ℂ) (x β : Cube e) :
    (oneNet 1).cutWalsh group (fun _ => A) 0 0 x β = if β = cube0 then A (fun _ => x) else 0 := by
  unfold Net.cutWalsh
  rw [Finset.sum_eq_single (fun _ => x)]
  · simp only [oneNet_one_varOKcut, true_and]
    have hb : ∀ b : Fin 1, b = 0 := fun b => Subsingleton.elim b 0
    split_ifs with h
    · simp only [Finset.univ_unique, Finset.prod_singleton, oneNet, Function.comp_id]
      rw [Finset.prod_eq_one fun i _ => by simp [hb]]
      simp
    · rfl
  · intro η _ hη
    have : η 0 ≠ x := fun h => hη (funext fun b => by rw [Subsingleton.elim b 0, h])
    simp [this]
  · simp

/-- **A normalized unary constraint vanishes off the zero label** (Lemma 27.8, the unary case): the
one-leg network cut at its link is the binary
`A(α) [β = 0]`, which pairs with the kernel at `z = 0` to `A(0) = 1`, so
by the cut binaries it is diagonal. -/
theorem unary_eq_zero {group : Fin e → G} {K : PlaneClass group} (hcut : CutBinaries K)
    {A : (Fin 1 → Cube e) → ℂ} (hQ : ∃ Q ∈ K.mem 1, A = fun α => walshL (List.ofFn α) Q)
    (hA : A (fun _ => cube0) = 1) (α : Fin 1 → Cube e) (hα : α 0 ≠ cube0) : A α = 0 := by
  have hP := planeNetOneNet (n := 1) le_rfl
  have hpair : walshPairing group (binaryFourier (Matrix.of
      ((oneNet 1).cutWalsh group (fun _ => A) 0 0))) (fun _ => 0) ≠ 0 := by
    rw [walshPairing, Finset.sum_eq_single cube0]
    · rw [binaryFourier_involution]
      simp [oneNet_one_cutWalsh, hA, cube0]
    · intro γ _ hγ
      obtain ⟨i, hi⟩ : ∃ i, γ i = true := by
        by_contra h
        push Not at h
        exact hγ (funext fun i => by simpa [cube0] using h i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · simp
  obtain ⟨κ, w, hw⟩ := hcut (oneNet 1) hP (fun _ => A) (fun _ => hQ) 0 0
    (fun _ => zero_mem K.coeff) ⟨_, hpair⟩
  have h := congrFun (congrFun hw (α 0)) cube0
  simp only [Matrix.of_apply, oneNet_one_cutWalsh, ↓reduceIte, Matrix.diagonal_apply_ne _ hα] at h
  rw [← h]
  congr 1
  funext k
  rw [Subsingleton.elim k 0]

namespace Net

variable (N : Net Lk Cn V) {group : Fin e → G}

/-! ### Two parts meeting at no vertex -/

/-- The part of `Z` from the labellings supported on the links `T`. -/
def zOn (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (T : Lk → Prop) :
    MvPolynomial (Lk × G) ℂ :=
  ∑ η : Lk → Cube e, if ∀ b, ¬ T b → η b = cube0 then monomial (deg group η) (N.wt A η) else 0

/-- The restricted network polynomial has degree zero in links outside the restriction. -/
theorem degreeOf_zOn (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (T : Lk → Prop) {b : Lk}
    (hb : ¬ T b) (g : G) : degreeOf (b, g) (N.zOn group A T) = 0 := by
  rw [degreeOf_eq_sup]
  refine Nat.le_zero.mp (Finset.sup_le fun m hm => ?_)
  have hc := mem_support_iff.mp hm
  rw [zOn, coeff_sum] at hc
  obtain ⟨η, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  split_ifs at hw with hT
  · rw [coeff_monomial] at hw
    split_ifs at hw with hd
    · first | rw [← hd, deg_apply] | rw [hd, deg_apply]
      refine le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_))
      have := congrFun (hT b hb) i
      rw [hi.2] at this
      simp [cube0] at this
    · exact absurd rfl hw
  · simp at hw

/-- Combining two labellings along a split of the links. -/
def comb (S : Lk → Prop) (η₁ η₂ : Lk → Cube e) : Lk → Cube e := fun b => if S b then η₁ b else η₂ b

/-- The degree of a combined labelling is the sum of the degrees. -/
theorem deg_comb (S : Lk → Prop) {η₁ η₂ : Lk → Cube e} (h₁ : ∀ b, ¬ S b → η₁ b = cube0)
    (h₂ : ∀ b, S b → η₂ b = cube0) :
    deg group (comb S η₁ η₂) = deg group η₁ + deg group η₂ := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hS : S a
  · simp [comb, hS, h₂ a hS, cube0]
  · simp [comb, hS, h₁ a hS, cube0]

/-- If every constraint has value one at the zero labelling, every labelling of nonzero weight
    vanishes on `X`, and no vertex is incident to both a link in `S` and a link outside `S` off
    `X`, then the weight of the labelling combined from `η₁`, supported on `S`, and `η₂`, supported
    off `S`, is the product of their weights. -/
theorem wt_comb (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hA1 : ∀ c, A c (fun _ => cube0) = 1) (X S : Lk → Prop)
    (hX : ∀ η, N.wt A η ≠ 0 → ∀ b, X b → η b = cube0)
    (hsep : ∀ x a b, ¬ X a → ¬ X b → S a → ¬ S b → N.Inc a x → N.Inc b x → False)
    {η₁ η₂ : Lk → Cube e} (h₁ : ∀ b, ¬ S b → η₁ b = cube0) (h₂ : ∀ b, S b → η₂ b = cube0) :
    N.wt A (comb S η₁ η₂) = N.wt A η₁ * N.wt A η₂ := by
  by_cases hz : ∀ b, X b → η₁ b = cube0 ∧ η₂ b = cube0
  · -- the side of each vertex
    have hside : ∀ x, (∀ b, N.Inc b x → ¬ X b → S b) ∨ (∀ b, N.Inc b x → ¬ X b → ¬ S b) := by
      intro x
      by_contra h
      push Not at h
      obtain ⟨⟨b₁, hb₁, hX₁, hS₁⟩, ⟨b₂, hb₂, hX₂, hS₂⟩⟩ := h
      exact hsep x b₂ b₁ hX₂ hX₁ hS₂ hS₁ hb₂ hb₁
    have hinc : ∀ (v : V) b, N.endCount v b ≠ 0 → N.Inc b (.inr v) := fun v b h => by
      unfold endCount at h
      unfold Inc
      by_cases h1 : N.src b = .inr v
      · exact Or.inl h1
      · by_cases h2 : N.tgt b = v
        · exact Or.inr (by rw [h2])
        · simp [h1, h2] at h
    -- on a vertex of the first side
    have side1 : ∀ x, (∀ b, N.Inc b x → ¬ X b → S b) → ∀ b, N.Inc b x →
        comb S η₁ η₂ b = η₁ b ∧ η₂ b = cube0 := by
      intro x hx b hb
      by_cases hXb : X b
      · obtain ⟨z1, z2⟩ := hz b hXb
        by_cases hS : S b
        · exact ⟨by simp [comb, hS], z2⟩
        · exact ⟨by simp [comb, hS, z1, z2], z2⟩
      · have hS := hx b hb hXb
        exact ⟨by simp [comb, hS], h₂ b hS⟩
    have side2 : ∀ x, (∀ b, N.Inc b x → ¬ X b → ¬ S b) → ∀ b, N.Inc b x →
        comb S η₁ η₂ b = η₂ b ∧ η₁ b = cube0 := by
      intro x hx b hb
      by_cases hXb : X b
      · obtain ⟨z1, z2⟩ := hz b hXb
        by_cases hS : S b
        · exact ⟨by simp [comb, hS, z1, z2], z1⟩
        · exact ⟨by simp [comb, hS], z1⟩
      · have hS := hx b hb hXb
        exact ⟨by simp [comb, hS], h₁ b hS⟩
    have hsum : ∀ (η η' : Lk → Cube e) (v : V) (i : Fin e),
        (∀ b, N.endCount v b ≠ 0 → η b = η' b) →
        (∑ b, N.endCount v b * (if η b i then 1 else 0)) =
          ∑ b, N.endCount v b * (if η' b i then 1 else 0) := by
      intro η η' v i h
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : N.endCount v b = 0
      · simp [hb]
      · rw [h b hb]
    have hzero : ∀ (η : Lk → Cube e) (v : V) (i : Fin e), (∀ b, N.endCount v b ≠ 0 → η b = cube0) →
        Even (∑ b, N.endCount v b * (if η b i then 1 else 0)) := by
      intro η v i h
      rw [hsum η (fun _ => cube0) v i h]
      simp [cube0]
    have hvar : N.VarOK (comb S η₁ η₂) ↔ N.VarOK η₁ ∧ N.VarOK η₂ := by
      have per : ∀ v i, Even (∑ b, N.endCount v b * (if comb S η₁ η₂ b i then 1 else 0)) ↔
          Even (∑ b, N.endCount v b * (if η₁ b i then 1 else 0)) ∧
            Even (∑ b, N.endCount v b * (if η₂ b i then 1 else 0)) := by
        intro v i
        rcases hside (.inr v) with hx | hx
        · have e1 := hsum _ _ v i fun b hb => (side1 _ hx b (hinc v b hb)).1
          rw [e1]
          exact ⟨fun h => ⟨h, hzero _ v i fun b hb => (side1 _ hx b (hinc v b hb)).2⟩,
            fun h => h.1⟩
        · have e2 := hsum _ _ v i fun b hb => (side2 _ hx b (hinc v b hb)).1
          rw [e2]
          exact ⟨fun h => ⟨hzero _ v i fun b hb => (side2 _ hx b (hinc v b hb)).2, h⟩,
            fun h => h.2⟩
      unfold VarOK
      exact ⟨fun h => ⟨fun v i => ((per v i).mp (h v i)).1, fun v i => ((per v i).mp (h v i)).2⟩,
        fun h v i => (per v i).mpr ⟨h.1 v i, h.2 v i⟩⟩
    have hcon : ∀ c, A c (comb S η₁ η₂ ∘ N.leg c) = A c (η₁ ∘ N.leg c) * A c (η₂ ∘ N.leg c) := by
      intro c
      have hleg : ∀ k, N.Inc (N.leg c k) (.inl c) := fun k => Or.inl (N.src_leg c k)
      rcases hside (.inl c) with hx | hx
      · have e1 : comb S η₁ η₂ ∘ N.leg c = η₁ ∘ N.leg c :=
          funext fun k => (side1 _ hx _ (hleg k)).1
        have e2 : η₂ ∘ N.leg c = fun _ => cube0 := funext fun k => (side1 _ hx _ (hleg k)).2
        rw [e1, e2, hA1, mul_one]
      · have e1 : comb S η₁ η₂ ∘ N.leg c = η₂ ∘ N.leg c :=
          funext fun k => (side2 _ hx _ (hleg k)).1
        have e2 : η₁ ∘ N.leg c = fun _ => cube0 := funext fun k => (side2 _ hx _ (hleg k)).2
        rw [e1, e2, hA1, one_mul]
    unfold wt
    rw [Finset.prod_congr rfl fun c _ => hcon c, Finset.prod_mul_distrib]
    by_cases h1 : N.VarOK η₁ <;> by_cases h2 : N.VarOK η₂ <;> simp [hvar, h1, h2]
  · push Not at hz
    obtain ⟨b, hXb, hb⟩ := hz
    have hcomb : comb S η₁ η₂ b ≠ cube0 := by
      by_cases hS : S b
      · have := h₂ b hS
        simp only [comb, hS, ↓reduceIte]
        exact fun h => hb h this
      · have := h₁ b hS
        simp only [comb, hS, ↓reduceIte]
        exact fun h => hb this h
    have hw : N.wt A (comb S η₁ η₂) = 0 := by
      by_contra h
      exact hcomb (hX _ h b hXb)
    rw [hw]
    by_cases h1 : η₁ b = cube0
    · have h2 : η₂ b ≠ cube0 := hb h1
      have : N.wt A η₂ = 0 := by
        by_contra h
        exact h2 (hX _ h b hXb)
      rw [this, mul_zero]
    · have : N.wt A η₁ = 0 := by
        by_contra h
        exact h1 (hX _ h b hXb)
      rw [this, zero_mul]

/-- **Two parts meeting at no vertex.** If the links other than those
forced to zero split into `S` and its complement with no vertex meeting
both, the network polynomial is the product of the two parts. -/
theorem z_eq_zOn_mul (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hA1 : ∀ c, A c (fun _ => cube0) = 1) (X S : Lk → Prop)
    (hX : ∀ η, N.wt A η ≠ 0 → ∀ b, X b → η b = cube0)
    (hsep : ∀ x a b, ¬ X a → ¬ X b → S a → ¬ S b → N.Inc a x → N.Inc b x → False) :
    N.Z group A = N.zOn group A S * N.zOn group A (fun b => ¬ S b) := by
  unfold zOn
  rw [Finset.sum_mul_sum]
  simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, monomial_mul_monomial, ← ite_and]
  rw [← Finset.sum_product', ← Finset.sum_filter]
  let r₁ : (Lk → Cube e) → Lk → Cube e := fun η b => if S b then η b else cube0
  let r₂ : (Lk → Cube e) → Lk → Cube e := fun η b => if S b then cube0 else η b
  have hr₁ : ∀ η b, ¬ S b → r₁ η b = cube0 := fun η b hb => by simp [r₁, hb]
  have hr₂ : ∀ η b, S b → r₂ η b = cube0 := fun η b hb => by simp [r₂, hb]
  have hcomb : ∀ η, comb S (r₁ η) (r₂ η) = η := fun η => funext fun b => by
    by_cases hb : S b <;> simp [comb, r₁, r₂, hb]
  rw [Z]
  refine Finset.sum_nbij' (fun η => (r₁ η, r₂ η)) (fun p => comb S p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro η _
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hr₁ η, fun b hb => hr₂ η b (not_not.mp hb)⟩
  · intro p _
    exact Finset.mem_univ _
  · intro η _
    exact hcomb η
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    ext b
    · by_cases hb : S b
      · simp [r₁, comb, hb]
      · simp [r₁, comb, hb, hp.1 b hb]
    · by_cases hb : S b
      · simp [r₂, comb, hb, hp.2 b (not_not.mpr hb)]
      · simp [r₂, comb, hb]
  · intro η _
    dsimp only
    conv_lhs => rw [← hcomb η]
    rw [deg_comb S (hr₁ η) (hr₂ η), N.wt_comb A hA1 X S hX hsep (hr₁ η) (hr₂ η)]

end Net

/-! ### No mixed prime factor -/

namespace Net

variable {N : Net Lk Cn V} {group : Fin e → G}

/-- **No prime factor mixes two groups** (for Lemma 27.8) on a plane network over the
class in which any two links sharing a vertex, other than links forced to
zero, are connected through simple cycles. Within one class of links the
linkage of Theorem 27.6 along cycles puts both parameters of a mixed factor on one
edge, which the one-edge form excludes; two classes meet at no vertex, so
`Z` is the product of their parts (`z_eq_zOn_mul`). -/
theorem noMixedPrime_of_shared [Fintype G] [DecidableEq Lk] {K : PlaneClass group}
    (P : PlaneNet N) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (hcut : CutBinaries K) (he : 0 < e)
    (X : Lk → Prop) (hX : ∀ η, N.wt A η ≠ 0 → ∀ b, X b → η b = cube0)
    (hrel : ∀ x a b, ¬ X a → ¬ X b → N.Inc a x → N.Inc b x → Relation.EqvGen N.OnCycle a b) :
    NoMixedPrime (N.Z group A) := by
  have h1 : constantCoeff (N.Z group A) = 1 := N.constantCoeff_Z hA
  have hZ : N.Z group A ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  have form := N.oneEdgeForm P A hQ hcut he hZ
  intro Pr hPr hPrZ ⟨a, g⟩ ⟨b, h⟩ hag hbh
  have hocc : ∀ x k, degreeOf (x, k) Pr ≠ 0 → degreeOf (x, k) (N.Z group A) ≠ 0 :=
    fun x k hx => by
      have := degreeOf_le_of_dvd hPrZ hZ (v := (x, k))
      omega
  have hXa : ¬ X a := fun hx =>
    hocc a g hag (N.degreeOf_Z_eq_zero_of_forced A (fun η hη => hX η hη a hx) g)
  have hXb : ¬ X b := fun hx =>
    hocc b h hbh (N.degreeOf_Z_eq_zero_of_forced A (fun η hη => hX η hη b hx) h)
  -- the class of `a`
  let S : Lk → Prop := fun l => ¬ X l ∧ Relation.EqvGen N.OnCycle a l
  have hsep : ∀ x l l', ¬ X l → ¬ X l' → S l → ¬ S l' → N.Inc l x → N.Inc l' x → False := by
    intro x l l' hl hl' hS hS' hlx hl'x
    exact hS' ⟨hl', Relation.EqvGen.trans _ _ _ hS.2 (hrel x l l' hl hl' hlx hl'x)⟩
  have hsplit := N.z_eq_zOn_mul (group := group) A (fun c => (hA c).one) X S hX hsep
  have hZS : N.zOn group A S ≠ 0 := fun h0 => hZ (by rw [hsplit, h0, zero_mul])
  have hZS' : N.zOn group A (fun l => ¬ S l) ≠ 0 := fun h0 => hZ (by rw [hsplit, h0, mul_zero])
  have haS : S a := ⟨hXa, Relation.EqvGen.refl _⟩
  have hbS : S b := by
    rw [hsplit] at hPrZ
    rcases hPr.dvd_or_dvd hPrZ with hd | hd
    · by_contra hbS
      have := degreeOf_le_of_dvd hd hZS (v := (b, h))
      rw [N.degreeOf_zOn A S hbS h] at this
      omega
    · have := degreeOf_le_of_dvd hd hZS' (v := (a, g))
      rw [N.degreeOf_zOn A _ (not_not.mpr haS) g] at this
      omega
  -- the group of `g` is in use
  have hg : ∃ i, group i = g := by
    by_contra hng
    exact hocc a g hag (degreeOf_Z_of_not_image A a hng)
  have hlink : Relation.EqvGen (Linked (N.Z group A) g) a b :=
    Relation.EqvGen.mono (fun x y hxy => linked_of_onCycle hA hxy hg) a b hbS.2
  have hbg : degreeOf (b, g) Pr ≠ 0 :=
    (degreeOf_ne_zero_iff_of_linked hZ form hlink hPr hPrZ).mp hag
  by_contra hgh
  have := (prime_factor_of_oneEdgeForm hZ (form b) hPr hPrZ hbg).2.1 h (Ne.symm hgh)
  exact hbh this

end Net

end SymPlGH.Hardness.Sorted.Cycles
