module

public import SymPlGH.Hardness.Sorted.CyclesTwoLeg
public import SymPlGH.Hardness.Sorted.Polynomials

/-!
# (Lemma 27.9): networks and the one-constraint polynomial

See Lemma 27.9. A network (`Net`) has constraint vertices
`Cn`, variable vertices `V` and links `Lk`. Every leg `k` of a
constraint `c` has its own link `leg c k`, whose other end `tgt` is a
variable; the remaining links join two variables (a loop is allowed).
Each constraint carries a function `A c` of the labels of its legs (the
Walsh transform of `Q` or of its conjugate mirror). With Walsh
eigenvalues `(1, z_{ag})` on every bit of the group `g` of the link `a`,
the scalar of the network, divided by `q^{v-l}`, is the polynomial

  `Z = ∑_η [labels sum to zero at every variable] ∏_c A_c(η|_c) ∏_{a,g} z_{ag}^{|η_a|_{G_g}}`

Lemma 27.9; it is `Net.Z` here, in `MvPolynomial (Lk × G) ℂ`.

* `Net.coeff_Z`: the coefficient of a monomial is the sum of the
  weights of the labellings with that degree.
* `deg_eq_nsmul_iff`: the only labelling of degree `m_g • e_S` puts the
  full group `G_g` on the links of `S` and zero elsewhere (`etaS`).
* `NormalFn`: the properties of a normalized constraint from Section 27
  (nonzero diagonal exactly on even tuples, value one at zero, two-leg
  slices).
* `Net.Factorization`: the factorization `Z = ∏_g L_g^{m_g}` of
  Theorem 27.6 with `L_g` normalized, multi-affine in the
  parameters of its group and free of the others.
* `Net.coeff_pow_eq` and `Net.coeff_ne_zero_iff` Lemma 27.9: the
  coefficient `L_g[S]` has `m_g`-th power the weight of `etaS g S`, and
  it is nonzero exactly when `S` has even degree at every vertex,
  constraints included.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial
open PlaneClass
open scoped Classical

variable {e : ℕ} {G : Type}

/-! ### Normalized constraints -/

/-- The sum of a tuple of labels. -/
def fsum {n : ℕ} (α : Fin n → Cube e) : Cube e := listSum (List.ofFn α)

/-- **A normalized constraint** (Section 27): its diagonal is nonzero
exactly on the even tuples of constant labels, it is one at the zero
tuple, and every two-leg slice at constant pins vanishes off `b = a + d`
and is a nonzero tied product along it. -/
structure NormalFn (group : Fin e → G) (n : ℕ) (A : (Fin n → Cube e) → ℂ) : Prop where
  even : ∀ α : Fin n → Cube e, (∀ k, IsConst group (α k)) → (A α ≠ 0 ↔ fsum α = cube0)
  one : A (fun _ => cube0) = 1
  two : ∀ (p q : Fin n), p ≠ q → ∀ α : Fin n → Cube e, (∀ k, IsConst group (α k)) →
    ∃ (κ : ℂ) (w : G → Bool → ℂ), κ ≠ 0 ∧ (∀ i β, w (group i) β ≠ 0) ∧
      ∀ a b : Cube e, A (Function.update (Function.update α p a) q b) =
        if b = cadd a (cadd (fsum α) (cadd (α p) (α q))) then κ * ∏ i, w (group i) (a i) else 0

/-! ### Networks -/

/-- A network of Lemma 27.9. -/
structure Net (Lk Cn V : Type) where
  ar : Cn → ℕ
  leg : (c : Cn) → Fin (ar c) → Lk
  leg_inj : ∀ c, Function.Injective (leg c)
  src : Lk → Cn ⊕ V
  tgt : Lk → V
  src_leg : ∀ c k, src (leg c k) = .inl c
  leg_of_src : ∀ a c, src a = .inl c → ∃ k, leg c k = a

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V)

/-- The number of ends of the link `a` at the variable `v` (two for a loop). -/
def endCount (v : V) (a : Lk) : ℕ :=
  (if N.src a = .inr v then 1 else 0) + (if N.tgt a = v then 1 else 0)

/-- The labels sum to zero at every variable, bit by bit. -/
def VarOK (η : Lk → Cube e) : Prop :=
  ∀ (v : V) (i : Fin e), Even (∑ a, N.endCount v a * (if η a i then 1 else 0))

/-- The weight of a labelling. -/
def wt (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (η : Lk → Cube e) : ℂ :=
  if N.VarOK η then ∏ c, A c (η ∘ N.leg c) else 0

end Net

/-- The degree of a labelling: the exponent of `z_{ag}` is the number of
ones of `η a` in the group `g`. -/
def deg (group : Fin e → G) (η : Lk → Cube e) : Lk × G →₀ ℕ :=
  ∑ a, ∑ i, if η a i then Finsupp.single (a, group i) 1 else 0

namespace Net

variable (N : Net Lk Cn V)

/-- **The network polynomial** (Lemma 27.9). -/
def Z (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) :
    MvPolynomial (Lk × G) ℂ :=
  ∑ η : Lk → Cube e, monomial (deg group η) (N.wt A η)

/-- The coefficient of a monomial in the network polynomial is the sum of the weights of the
    labellings of that degree. -/
theorem coeff_Z (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (n : Lk × G →₀ ℕ) :
    (N.Z group A).coeff n = ∑ η ∈ Finset.univ.filter (fun η => deg group η = n), N.wt A η := by
  rw [Z, coeff_sum, Finset.sum_filter]
  simp only [coeff_monomial, @eq_comm _ n]

end Net

/-- The degree of a labelling at a link and a group counts the bits of that group set on the link. -/
theorem deg_apply (group : Fin e → G) (η : Lk → Cube e) (a : Lk) (h : G) :
    deg group η (a, h) = (Finset.univ.filter fun i => group i = h ∧ η a i = true).card := by
  have hterm : ∀ b i, ((if η b i then Finsupp.single (b, group i) 1 else 0 : Lk × G →₀ ℕ)
      (a, h)) = if b = a ∧ (group i = h ∧ η a i = true) then 1 else 0 := by
    intro b i
    by_cases hb : b = a
    · subst hb
      by_cases hi : η b i = true <;> by_cases hg : group i = h <;>
        simp [hi, hg, Finsupp.single_apply]
    · by_cases hi : η b i = true <;> simp [hi, hb, Finsupp.single_apply, Ne.symm hb]
  rw [deg, Finsupp.finsetSum_apply]
  simp only [Finsupp.finsetSum_apply, hterm]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.card_filter]
  simp

/-- The multiplicity `m_g`: the number of bits in the group `g`. -/
def mult (group : Fin e → G) (g : G) : ℕ := (Finset.univ.filter fun i => group i = g).card

/-- The squarefree monomial `∏_{a ∈ S} z_{ag}`. -/
def eS (g : G) (S : Finset Lk) : Lk × G →₀ ℕ := ∑ a ∈ S, Finsupp.single (a, g) 1

/-- The labelling with the full group `G_g` on `S` and zero elsewhere. -/
def etaS (group : Fin e → G) (g : G) (S : Finset Lk) : Lk → Cube e :=
  fun a => if a ∈ S then groupInd group g else cube0

/-- The exponent vector `eS g S` is one on the links of `S` at group `g` and zero elsewhere. -/
theorem eS_apply (g : G) (S : Finset Lk) (a : Lk) (h : G) :
    eS g S (a, h) = if a ∈ S ∧ h = g then 1 else 0 := by
  rw [eS, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  by_cases ha : a ∈ S
  · rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb, Ne.symm hb]) (fun h' => absurd ha h')]
    by_cases hh : h = g
    · simp [ha, hh]
    · simp [ha, hh, Ne.symm hh]
  · rw [Finset.sum_eq_zero fun b hb => ?_]
    · simp [ha]
    · have : b ≠ a := fun h' => ha (h' ▸ hb)
      simp [this, Ne.symm this]

/-- **The unique labelling of degree `m_g • e_S`** (Lemma 27.9). -/
theorem deg_eq_nsmul_iff (group : Fin e → G) {g : G} (hg : ∃ i, group i = g) (S : Finset Lk)
    (η : Lk → Cube e) : deg group η = mult group g • eS g S ↔ η = etaS group g S := by
  constructor
  · intro h
    funext a i
    have hc := congrArg (fun f => f (a, group i)) h
    simp only [deg_apply, Finsupp.smul_apply, smul_eq_mul, eS_apply] at hc
    by_cases hgi : group i = g
    · subst hgi
      by_cases ha : a ∈ S
      · have hc' : (Finset.univ.filter fun j => group j = group i ∧ η a j = true).card =
            (Finset.univ.filter fun j => group j = group i).card := by
          rw [hc]; simp [ha, mult]
        have hsub := Finset.eq_of_subset_of_card_le
          (s := Finset.univ.filter fun j => group j = group i ∧ η a j = true)
          (t := Finset.univ.filter fun j => group j = group i)
          (fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
          hc'.ge
        have hi : i ∈ Finset.univ.filter fun j => group j = group i ∧ η a j = true := by
          rw [hsub]; simp
        simp only [Finset.mem_filter] at hi
        simp [etaS, ha, groupInd, hi.2.2]
      · have hc' : (Finset.univ.filter fun j => group j = group i ∧ η a j = true).card = 0 := by
          rw [hc]; simp [ha]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc'
        have := hc' (Finset.mem_univ i)
        simp only [true_and, Bool.not_eq_true] at this
        simp [etaS, ha, cube0, this]
    · have hz : (Finset.univ.filter fun j => group j = group i ∧ η a j = true).card = 0 := by
        rw [hc]; simp [hgi]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      have := hz (Finset.mem_univ i)
      simp only [true_and, Bool.not_eq_true] at this
      by_cases ha : a ∈ S
      · simp [etaS, ha, groupInd, hgi, this]
      · simp [etaS, ha, cube0, this]
  · rintro rfl
    ext ⟨a, h⟩
    simp only [deg_apply, Finsupp.smul_apply, smul_eq_mul, eS_apply, etaS, mult]
    by_cases ha : a ∈ S
    · by_cases hh : h = g
      · subst hh
        simp [ha, groupInd]
      · simp only [ha, ↓reduceIte, true_and, hh, mul_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨h1, h2⟩
        simp only [groupInd, decide_eq_true_eq] at h2
        exact hh (h1.symm.trans h2)
    · simp [ha, cube0]

namespace Net

variable (N : Net Lk Cn V)

/-- Even degree at every vertex, constraints included. -/
def EvenSet (S : Finset Lk) : Prop :=
  (∀ c, Even (Finset.univ.filter fun k => N.leg c k ∈ S).card) ∧
    ∀ v, Even (∑ a ∈ S, N.endCount v a)

/-- The coefficient of `m_g eS g S` in the network polynomial is the weight of the labelling of `S`
    by the full group. -/
theorem coeff_diag (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) {g : G}
    (hg : ∃ i, group i = g) (S : Finset Lk) :
    (N.Z group A).coeff (mult group g • eS g S) = N.wt A (etaS group g S) := by
  have hset : (Finset.univ.filter fun η : Lk → Cube e => deg group η = mult group g • eS g S) =
      {etaS group g S} := by
    ext η
    simp [deg_eq_nsmul_iff group hg S η]
  rw [coeff_Z, hset, Finset.sum_singleton]

/-- The sum of a tuple of labels is its first entry plus the sum of the tail. -/
theorem fsum_succ {n : ℕ} (α : Fin (n + 1) → Cube e) :
    fsum α = cadd (α 0) (fsum (Fin.tail α)) := by
  simp only [fsum, List.ofFn_succ, listSum_cons]
  rfl

/-- The sum of a tuple, bit by bit: the parity of the number of ones. -/
theorem fsum_apply : ∀ {n : ℕ} (α : Fin n → Cube e) (i : Fin e),
    fsum α i = decide (Odd (Finset.univ.filter fun k => α k i = true).card)
  | 0, α, i => by simp [fsum, cube0]
  | n + 1, α, i => by
    rw [fsum_succ, cadd_apply, fsum_apply (Fin.tail α) i, Fin.card_filter_univ_succ']
    simp only [Fin.tail]
    by_cases h0 : α 0 i = true
    · simp only [h0, ↓reduceIte, Bool.true_xor, Nat.add_comm 1, Nat.odd_add_one, decide_not]
      congr
    · simp only [Bool.not_eq_true] at h0
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, zero_add]
      congr

/-- The sum of the full-group labelling along a leg map is zero for an even number of legs in `S`
    and the group indicator otherwise. -/
theorem fsum_etaS_comp {n : ℕ} (group : Fin e → G) (g : G) (S : Finset Lk) (f : Fin n → Lk) :
    fsum (etaS group g S ∘ f) =
      if Even (Finset.univ.filter fun k => f k ∈ S).card then cube0 else groupInd group g := by
  funext i
  rw [fsum_apply]
  by_cases hgi : group i = g
  · have hf : (Finset.univ.filter fun k => (etaS group g S ∘ f) k i = true) =
        Finset.univ.filter fun k => f k ∈ S := by
      refine Finset.filter_congr fun k _ => ?_
      by_cases hk : f k ∈ S <;> simp [Function.comp_apply, etaS, hk, groupInd, hgi, cube0]
    rw [hf]
    by_cases hev : Even (Finset.univ.filter fun k => f k ∈ S).card
    · simp [hev, cube0, Nat.not_odd_iff_even.mpr hev]
    · simp [hev, groupInd, hgi, Nat.not_even_iff_odd.mp hev]
  · have hf : (Finset.univ.filter fun k => (etaS group g S ∘ f) k i = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _
      by_cases hk : f k ∈ S <;> simp [Function.comp_apply, etaS, hk, groupInd, hgi, cube0]
    rw [hf]
    split_ifs <;> simp [cube0, groupInd, hgi]

/-- The labelling of `S` by the full group `g` is admissible exactly when every variable has even
    degree in `S`. -/
theorem varOK_etaS_iff (group : Fin e → G) {g : G} (hg : ∃ i, group i = g) (S : Finset Lk) :
    N.VarOK (etaS group g S) ↔ ∀ v, Even (∑ a ∈ S, N.endCount v a) := by
  obtain ⟨i0, hi0⟩ := hg
  have hsum : ∀ (v : V) (i : Fin e), (∑ a, N.endCount v a * (if etaS group g S a i then 1 else 0)) =
      if group i = g then ∑ a ∈ S, N.endCount v a else 0 := by
    intro v i
    by_cases hgi : group i = g
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgi),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ S) fun a ha => by
        simp [etaS, (Finset.mem_filter.mp ha).2, cube0], add_zero]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp [etaS, ha, groupInd, hgi]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgi)]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ S
      · simp [etaS, ha, groupInd, hgi]
      · simp [etaS, ha, cube0]
  constructor
  · intro h v
    have := h v i0
    rwa [hsum, ite_eq_left_of_eq_true _ _ (eq_true hi0)] at this
  · intro h v i
    rw [hsum]
    split_ifs
    · exact h v
    · exact ⟨0, rfl⟩

/-- **(Lemma 27.9), weight form**: the weight of `etaS g S` is nonzero
exactly when `S` is even at every vertex. -/
theorem wt_etaS_ne_zero_iff (group : Fin e → G) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {g : G} (hg : ∃ i, group i = g) (S : Finset Lk) :
    N.wt A (etaS group g S) ≠ 0 ↔ N.EvenSet S := by
  have hind : groupInd group g ≠ cube0 := by
    obtain ⟨i, hi⟩ := hg
    intro h
    have := congrFun h i
    simp [groupInd, cube0, hi] at this
  have hconst : ∀ c k, IsConst group ((etaS group g S ∘ N.leg c) k) := fun c k => by
    simp only [Function.comp_apply, etaS]
    split_ifs
    · exact isConst_groupInd group g
    · exact isConst_cube0 group
  have hcon : ∀ c, A c (etaS group g S ∘ N.leg c) ≠ 0 ↔
      Even (Finset.univ.filter fun k => N.leg c k ∈ S).card := fun c => by
    rw [(hA c).even _ (hconst c), fsum_etaS_comp]
    split_ifs with h
    · simp [h]
    · simp [h, hind]
  unfold wt EvenSet
  rw [← N.varOK_etaS_iff group hg S]
  by_cases hv : N.VarOK (etaS group g S)
  · simp only [hv, ↓reduceIte, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      not_exists, and_true]
    exact ⟨fun h c => (hcon c).mp (h c), fun h c => (hcon c).mpr (h c)⟩
  · simp [hv]

/-! ### The factorization of Theorem 27.6 -/

/-- The groups in use, as a finite type. -/
abbrev Grp (group : Fin e → G) := {g : G // ∃ i, group i = g}

instance (group : Fin e → G) : Fintype (Grp group) := by
  classical
  exact Fintype.ofSurjective (fun i : Fin e => (⟨group i, i, rfl⟩ : Grp group))
    (fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩)

/-- **The factorization** of the network polynomial Theorem 27.6:
`Z = ∏_g L_g^{m_g}` with `L_g(0) = 1`, `L_g` multi-affine in the
parameters of its group and free of the parameters of the others. -/
structure Factorization (group : Fin e → G) (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) where
  L : Grp group → MvPolynomial (Lk × G) ℂ
  eq : N.Z group A = ∏ g, L g ^ mult group g.1
  one : ∀ g, constantCoeff (L g) = 1
  affine : ∀ g a, degreeOf (a, g.1) (L g) ≤ 1
  free : ∀ g a h, h ≠ g.1 → degreeOf (a, h) (L g) = 0

variable {N}

/-- The support of `eS g S` lies in group `g`. -/
theorem mem_support_eS {g : G} {S : Finset Lk} {v : Lk × G} (hv : v ∈ (eS g S).support) :
    v.2 = g := by
  obtain ⟨a, h⟩ := v
  have := Finsupp.mem_support_iff.mp hv
  rw [eS_apply] at this
  by_contra hne
  exact this (by simp [hne])

/-- Every entry of `eS g S` is at most one. -/
theorem eS_le_one (g : G) (S : Finset Lk) (v : Lk × G) : eS g S v ≤ 1 := by
  obtain ⟨a, h⟩ := v
  rw [eS_apply]
  split_ifs <;> omega

/-- **(Lemma 27.9), coefficient form**: `L_g[S]^{m_g}` is the weight of
`etaS g S`. -/
theorem Factorization.coeff_pow_eq {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F : N.Factorization group A) (g : Grp group) (S : Finset Lk) :
    (F.L g).coeff (eS g.1 S) ^ mult group g.1 = N.wt A (etaS group g.1 S) := by
  rw [← N.coeff_diag group A g.2 S, F.eq]
  have := coeff_groupMonomial F.L (fun h => mult group h.1) g (eS g.1 S)
    (eS_le_one g.1 S)
    (fun v hv => by
      obtain ⟨a, h⟩ := v
      have := mem_support_eS hv
      simp only at this
      subst this
      exact F.affine g a)
    (fun h hne v hv => by
      obtain ⟨a, h'⟩ := v
      have := mem_support_eS hv
      simp only at this
      subst this
      exact F.free h a g.1 (fun e' => hne (Subtype.ext e'.symm)))
  rw [this, Finset.prod_eq_one fun h _ => by rw [F.one, one_pow], mul_one]

/-- **(Lemma 27.9)**: `L_g[S] ≠ 0` exactly when `S` has even degree at
every vertex, constraints included. -/
theorem Factorization.coeff_ne_zero_iff {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (g : Grp group) (S : Finset Lk) :
    (F.L g).coeff (eS g.1 S) ≠ 0 ↔ N.EvenSet S := by
  rw [← N.wt_etaS_ne_zero_iff group hA g.2 S, ← F.coeff_pow_eq g S]
  have hm : mult group g.1 ≠ 0 := by
    obtain ⟨i, hi⟩ := g.2
    exact Finset.card_ne_zero.mpr ⟨i, by simp [hi]⟩
  exact (pow_ne_zero_iff hm).symm

end Net

end SymPlGH.Hardness.Sorted.Cycles
