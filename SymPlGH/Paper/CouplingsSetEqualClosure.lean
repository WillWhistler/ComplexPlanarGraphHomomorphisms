module

public import SymPlGH.Hardness.Ordinary.Chart.IsoAdjoinable
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# All couplings set equal: the closure of the words

Let `Y` be an even gadget value on indices that is real, has nonnegative entries, is positive
semidefinite and has no zero row, at a host that is not `#P`-hard, and fix a nonnegative endpoint
`E` of `Y` (the bijections of the Ising test: the components `E.supp`, the bit vectors `E.φ`, the
couplings `E.ρ`, the row classes of `E.t` indices).

For a function `τ` from the couplings to `ℂ` the matrix `Y^[τ]` (`couplingKernel`) is, on each
component, `(J/t) ⊗ ⊗_l S(τ(κ_l))` with `S(τ) = ½ (1+τ, 1−τ; 1−τ, 1+τ)`, and it vanishes between
components; `τ` is a tuple indexed by the distinct couplings, read through its values at the
couplings. `Y^(z)` (`isoKernel`) is `(1/t) z^{|s + s'|}` on each component. A word in the
entrywise powers of `Y` is a product `Y^{∘ n₁} ⋯ Y^{∘ n_k}` with `k ≥ 1` and all `n_i ≥ 1`
(`entrywiseWords`, with their complex multiples), and the closure is the polynomial closure.

* `couplingKernel_mem_closure`: `Y^[τ]` lies in the closure for every `τ`.
* `isoKernel_mem_closure`: `Y^(z)` lies in the closure for every complex `z`, `z = −1` included
  (`isoKernel_neg_one_mem_closure`: by polynomial dependence on `z`).

The proof is that of the paper: the normalised entrywise powers are kernels `Y^[ϑ(n)]`, their
products are kernels at products of the parameters, the logarithms of these span, and a
polynomial vanishing at all these products is zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CouplingsSetEqual

open SymPlGH SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix
open Classical

/-! ### Density over `ℂ` of a multiplicative family of real points -/

/-- A complex polynomial in `g` variables vanishing at every real point
`(∏_u t_{j,u}^{n_u + 1})_j` is zero, when the `t` are positive and the matrix of their
logarithms is invertible. -/
theorem eq_zero_of_eval_powersC {g : ℕ} (t : Fin g → Fin g → ℝ) (ht : ∀ j u, 0 < t j u)
    (hdet : (Matrix.of fun u j => Real.log (t j u)).det ≠ 0) (P : MvPolynomial (Fin g) ℂ)
    (hP : ∀ n : Fin g → ℕ,
      MvPolynomial.eval (fun j => ((∏ u, t j u ^ (n u + 1) : ℝ) : ℂ)) P = 0) :
    P = 0 := by
  let lam : (Fin g →₀ ℕ) → Fin g → ℝ := fun k u => ∏ j, t j u ^ k j
  let lamC : (Fin g →₀ ℕ) → Fin g → ℂ := fun k u => (lam k u : ℂ)
  have lam_pos : ∀ k u, 0 < lam k u := fun k u => Finset.prod_pos fun j _ => pow_pos (ht j u) _
  have hlam : ∀ (k : Fin g →₀ ℕ) (n : Fin g → ℕ),
      ∏ j, (∏ u, t j u ^ (n u + 1)) ^ k j = ∏ u, lam k u ^ (n u + 1) := by
    intro k n
    simp only [lam, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => ?_
    ring
  have hsum : ∀ n : Fin g → ℕ, ∑ k ∈ P.support,
      (P.coeff k * ∏ u, lamC k u) * ∏ u, lamC k u ^ n u = 0 := by
    intro n
    rw [← hP n, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∏ j, ((∏ u, t j u ^ (n u + 1) : ℝ) : ℂ) ^ k j =
        (∏ u, lamC k u) * ∏ u, lamC k u ^ n u := by
      have h1 : (∏ j, ((∏ u, t j u ^ (n u + 1) : ℝ) : ℂ) ^ k j) =
          ((∏ j, (∏ u, t j u ^ (n u + 1)) ^ k j : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, hlam k n, ← Finset.prod_mul_distrib]
      push_cast
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [lamC]
      ring
    rw [e, mul_assoc]
  have inj : ∀ k k' : Fin g →₀ ℕ, lamC k = lamC k' → k = k' := by
    intro k k' hkkC
    have hkk : lam k = lam k' := funext fun u => Complex.ofReal_injective (congrFun hkkC u)
    let M : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun u j => Real.log (t j u)
    have hv : M.mulVec (fun j => (k j : ℝ) - k' j) = 0 := by
      funext u
      have e := congrArg Real.log (congrFun hkk u)
      simp only [lam] at e
      rw [Real.log_prod (fun j _ => (pow_pos (ht j u) _).ne'),
        Real.log_prod (fun j _ => (pow_pos (ht j u) _).ne')] at e
      simp only [Real.log_pow] at e
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [← sub_eq_zero] at e
      rw [← e, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
    ext j
    have := congrFun h0 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  apply MvPolynomial.ext
  intro k
  rw [AddMonoidAlgebra.coeff_zero]; change P.coeff k = 0
  by_contra hk
  have hks : k ∈ P.support := MvPolynomial.mem_support_iff.mpr hk
  have := sum_fibre_eq_zero_of_multiPowerSums g P.support lamC
    (fun k => P.coeff k * ∏ u, lamC k u) hsum (lamC k)
  have hf : P.support.filter (fun k' => lamC k' = lamC k) = {k} := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, e⟩; exact inj _ _ e
    · rintro rfl; exact ⟨hks, rfl⟩
  rw [hf, Finset.sum_singleton] at this
  have hne : (∏ u, lamC k u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => Complex.ofReal_ne_zero.mpr (lam_pos k u).ne'
  exact hk ((mul_eq_zero.mp this).resolve_right hne)

/-- **Closure from density over `ℂ`.** -/
theorem mem_polynomialClosure_of_denseC {ι : Type} {g : ℕ} (pts : (Fin g → ℕ) → (Fin g → ℂ))
    (dense : ∀ P : MvPolynomial (Fin g) ℂ, (∀ n, MvPolynomial.eval (pts n) P = 0) → P = 0)
    (p : ι → MvPolynomial (Fin g) ℂ) (y : Fin g → ℂ) :
    (fun i => MvPolynomial.eval y (p i)) ∈
      polynomialClosure (Set.range fun n => fun i => MvPolynomial.eval (pts n) (p i)) := by
  intro Q hQ
  have hzero : MvPolynomial.bind₁ p Q = 0 := by
    apply dense
    intro n
    have e := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) (pts n) p Q
    simp only [MvPolynomial.coe_eval₂Hom] at e
    change MvPolynomial.eval₂ (RingHom.id ℂ) (pts n) _ = 0
    rw [e]
    exact hQ _ ⟨n, rfl⟩
  have e := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) y p Q
  simp only [MvPolynomial.coe_eval₂Hom, hzero, MvPolynomial.eval₂_zero] at e
  exact e.symm

/-! ### The matrices -/

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}

/-- **The matrix `Y^[τ]`**: on each component of the endpoint `(J/t) ⊗ ⊗_l S(τ(κ_l))`, where
`κ_l` is the coupling of the bit `l` of that component, and zero between components. -/
def couplingKernel (E : NonnegEndpoint X) (τ : ℝ → ℂ) : Matrix n n ℂ := fun u v =>
  if E.supp u v then ((E.t : ℂ))⁻¹ *
    ∏ l, (1 + (CubeChart.agree (E.φ u l) (E.φ v l) : ℂ) * τ (E.ρ u l)) / 2 else 0

/-- **The matrix `Y^(z)`**: `(1/t) z^{|s + s'|}` on each component of the endpoint, zero between
components. -/
def isoKernel (E : NonnegEndpoint X) (z : ℂ) : Matrix n n ℂ := fun u v =>
  if E.supp u v then ((E.t : ℂ))⁻¹ * ∏ l, (if E.φ u l = E.φ v l then 1 else z) else 0

/-- The complex multiples of the words in the entrywise powers `Y^{∘ m}`, `m ≥ 1`, of a real
matrix, as functions of the pairs of indices. -/
def entrywiseWords (X : Matrix n n ℝ) : Set (n × n → ℂ) :=
  {f | ∃ (c : ℂ) (ms : List ℕ), ms ≠ [] ∧
    f = fun p => c * (((ms.map fun m => Matrix.of fun a b => X a b ^ (m + 1)).prod p.1 p.2 : ℝ) : ℂ)}

theorem isoKernel_eq_smul_couplingKernel (E : NonnegEndpoint X) (z : ℂ) (hz : z ≠ -1) :
    isoKernel E z = (1 + z) ^ E.e • couplingKernel E (fun _ => (1 - z) / (1 + z)) := by
  have h1 : (1 + z) ≠ 0 := fun h => hz (by linear_combination h)
  ext u v
  simp only [isoKernel, couplingKernel, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · have hfac : ∀ l, (1 + (CubeChart.agree (E.φ u l) (E.φ v l) : ℂ) * ((1 - z) / (1 + z))) / 2 =
        (if E.φ u l = E.φ v l then 1 else z) / (1 + z) := by
      intro l
      unfold CubeChart.agree
      split_ifs <;> push_cast <;> field_simp <;> ring
    rw [Finset.prod_congr rfl (fun l _ => hfac l), Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    field_simp
  · simp

theorem entrywiseWords_smul (c : ℂ) {f : n × n → ℂ} (hf : f ∈ entrywiseWords X) :
    (fun p => c * f p) ∈ entrywiseWords X := by
  obtain ⟨d, ms, hms, rfl⟩ := hf
  exact ⟨c * d, ms, hms, by funext p; ring⟩

/-- The polynomial closure of the words is closed under multiplication by numbers. -/
theorem smul_mem_closure_words (c : ℂ) {f : n × n → ℂ}
    (hf : f ∈ polynomialClosure (entrywiseWords X)) :
    (fun p => c * f p) ∈ polynomialClosure (entrywiseWords X) := by
  let coord : n × n → MvPolynomial (n × n) ℂ := fun p => MvPolynomial.C c * MvPolynomial.X p
  have h := polynomialTupleMap_closure_image coord _ ⟨f, hf, rfl⟩
  have e : polynomialTupleMap coord f = fun p => c * f p := by
    funext p
    simp [polynomialTupleMap, coord]
  rw [e] at h
  refine polynomialClosure_mono ?_ h
  rintro _ ⟨w, hw, rfl⟩
  have e' : polynomialTupleMap coord w = fun p => c * w p := by
    funext p
    simp [polynomialTupleMap, coord]
  rw [e']
  exact entrywiseWords_smul c hw

end Matrices

/-! ### The words of the normalised powers -/

section Words

variable {C : Type} [Fintype C] {e : ℕ} (K : CubeChart C e)

/-- The kernel of a cube chart with complex parameters. -/
def kernC (T : C → Fin e → ℂ) : Matrix C C ℂ := fun u v =>
  if K.F u v then ((K.h : ℂ))⁻¹ * ∏ l, (1 + (CubeChart.agree (K.φ u l) (K.φ v l) : ℂ) * T u l) / 2
  else 0

theorem kernC_ofReal (T : C → Fin e → ℝ) (u v : C) :
    kernC K (fun u l => (T u l : ℂ)) u v = (K.kern T u v : ℂ) := by
  simp only [kernC, CubeChart.kern]
  split_ifs <;> push_cast <;> rfl

end Words

/-- A product of a list of multiples is the product of the numbers times the product. -/
theorem list_prod_map_smul {α m : Type} [Fintype m] [DecidableEq m] (l : List α) (c : α → ℝ)
    (A : α → Matrix m m ℝ) :
    (l.map fun i => c i • A i).prod = (l.map c).prod • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The core of the closure step.** There are exponents `a_k` such that `Y^[τ]` lies, for every
`τ`, in the polynomial closure of the products of powers of the normalised entrywise powers
`σ_{a_k}⁻¹ Y^{∘ (a_k + 1)}`. -/
theorem exists_couplingKernel_mem_closure (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b)
    (E : NonnegEndpoint X) :
    ∃ (g : ℕ) (a : Fin (g + 1) → ℕ), ∀ τ : ℝ → ℂ,
      (fun p : Fin L.order × Fin L.order => couplingKernel E τ p.1 p.2) ∈
        polynomialClosure (Set.range fun m : Fin (g + 1) → ℕ => fun p : Fin L.order × Fin L.order =>
          (((List.ofFn fun k => IsingOn.powerMatrix X ⟨0, L.order_pos⟩ (a k) ^ (m k + 1)).prod
            p.1 p.2 : ℝ) : ℂ)) := by
  set K := endChart E
  set I := endIsingOn E
  let u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have hpos : ∀ a, 0 < X a a := fun a => by rw [E.diag]; exact E.c_pos
  have rows : ∀ m : ℕ, ∀ u, ∑ v, X u v ^ (m + 1) = ∑ v, X u₀ v ^ (m + 1) := fun m u =>
    classActual_rowMoments_eq nh hX nn hpos (m + 1) (Nat.succ_pos m) u u₀
  -- the slopes
  let S : Finset ℝ := Finset.univ.image (fun p : Fin L.order × Fin E.e => E.ρ p.1 p.2) ∪ {1 / 2}
  have hS : ∀ x ∈ S, 0 < x ∧ x < 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨E.ρ_pos _ _, E.ρ_lt_one _ _⟩
    · rw [Finset.mem_singleton.mp h]; norm_num
  obtain ⟨g, hg⟩ : ∃ g, S.card = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨1 / 2, by simp [S]⟩)
  let rr : Fin (g + 1) → ℝ := fun k => (S.equivFin.symm (Fin.cast hg.symm k)).val
  have hrr : ∀ j, 0 < rr j ∧ rr j < 1 := fun j => hS _ (S.equivFin.symm _).2
  have hinj : Function.Injective rr := by
    intro j j' h
    have := Subtype.ext h
    have := S.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  have hcover : ∀ u l, ∃ j, rr j = I.ρ u l := by
    intro u l
    have hmem : E.ρ u l ∈ S := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(u, l), Finset.mem_univ _, rfl⟩)
    refine ⟨Fin.cast hg (S.equivFin ⟨_, hmem⟩), ?_⟩
    simp [rr]
    rfl
  obtain ⟨a, ha, hdet⟩ := exists_logDet_ne_zero rr hrr hinj
  let b : Fin (g + 1) → ℕ := fun k => a k - 1
  have hab : ∀ k, a k = b k + 1 := fun k => by have := ha k; show a k = a k - 1 + 1; omega
  refine ⟨g, b, fun τ => ?_⟩
  let idx : Fin L.order → Fin E.e → Fin (g + 1) := fun u l => Classical.choose (hcover u l)
  have hidx : ∀ u l, rr (idx u l) = I.ρ u l := fun u l => Classical.choose_spec (hcover u l)
  let t : Fin (g + 1) → Fin (g + 1) → ℝ := fun j k => stackRatio (rr j) (a k)
  have ht : ∀ j k, 0 < t j k := by
    intro j k
    have h1 : 0 < rr j ^ a k := pow_pos (hrr j).1 _
    have h2 : rr j ^ a k < 1 := pow_lt_one₀ (hrr j).1.le (hrr j).2 (by have := ha k; omega)
    exact div_pos (by linarith) (by linarith)
  let ptsR : (Fin (g + 1) → ℕ) → Fin (g + 1) → ℝ := fun m j => ∏ k, t j k ^ (m k + 1)
  let pts : (Fin (g + 1) → ℕ) → Fin (g + 1) → ℂ := fun m j => (ptsR m j : ℂ)
  have dense : ∀ Q : MvPolynomial (Fin (g + 1)) ℂ, (∀ m, MvPolynomial.eval (pts m) Q = 0) →
      Q = 0 := fun Q hQ => eq_zero_of_eval_powersC t ht hdet Q hQ
  let poly : Fin L.order × Fin L.order → MvPolynomial (Fin (g + 1)) ℂ := fun p =>
    if K.F p.1 p.2 then MvPolynomial.C ((K.h : ℂ)⁻¹) * ∏ l, (MvPolynomial.C (1 / 2 : ℂ) *
      (1 + MvPolynomial.C (CubeChart.agree (K.φ p.1 l) (K.φ p.2 l) : ℂ) *
        MvPolynomial.X (idx p.1 l))) else 0
  have eval_poly : ∀ (y : Fin (g + 1) → ℂ) (p : Fin L.order × Fin L.order),
      MvPolynomial.eval y (poly p) = kernC K (fun u l => y (idx u l)) p.1 p.2 := by
    intro y p
    simp only [poly, kernC]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, map_one, MvPolynomial.eval_X]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      ring
    · simp
  have hclos := mem_polynomialClosure_of_denseC pts dense poly (fun j => τ (rr j))
  have hleft : (fun p : Fin L.order × Fin L.order =>
      MvPolynomial.eval (fun j => τ (rr j)) (poly p)) = fun p => couplingKernel E τ p.1 p.2 := by
    funext p
    rw [eval_poly]
    simp only [kernC, couplingKernel, hidx]
    rfl
  have hT : ∀ k, K.ClassConst (fun u l => stackRatio (I.ρ u l) (b k + 1)) := by
    intro k u w huw
    funext l
    show stackRatio (I.ρ u l) _ = stackRatio (I.ρ w l) _
    rw [I.ρ_const u w huw]
  have hright : (fun m => fun p : Fin L.order × Fin L.order =>
      MvPolynomial.eval (pts m) (poly p)) = fun m => fun p : Fin L.order × Fin L.order =>
        (((List.ofFn fun k => IsingOn.powerMatrix X u₀ (b k) ^ (m k + 1)).prod p.1 p.2 : ℝ) : ℂ) := by
    funext m p
    rw [eval_poly]
    have hw : (List.ofFn fun k => IsingOn.powerMatrix X u₀ (b k) ^ (m k + 1)) =
        List.ofFn fun k => K.kern (fun u l => stackRatio (I.ρ u l) (b k + 1)) ^ (m k + 1) := by
      congr 1
      funext k
      rw [I.powerMatrix_eq_kern u₀ (b k) (rows (b k))]
    rw [hw]
    have hk := congrFun (congrFun (K.word_eq_kern g _ hT m) p.1) p.2
    have e1 : kernC K (fun u l => pts m (idx u l)) p.1 p.2 =
        ((K.kern (fun u l => ptsR m (idx u l)) p.1 p.2 : ℝ) : ℂ) := kernC_ofReal K _ p.1 p.2
    rw [e1]
    congr 1
    convert hk.symm using 2
    · funext u l
      simp only [ptsR, t, Finset.prod_apply, Pi.pow_apply]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hidx, hab]
    all_goals (congr; all_goals (try funext k); all_goals (try congr); all_goals
      exact Subsingleton.elim _ _)
  rw [hleft, hright] at hclos
  exact hclos

/-- The products of powers of the normalised entrywise powers are multiples of words. -/
theorem powerWords_subset_entrywiseWords {X : Matrix (Fin L.order) (Fin L.order) ℝ} {g : ℕ}
    (a : Fin (g + 1) → ℕ) :
    (Set.range fun m : Fin (g + 1) → ℕ => fun p : Fin L.order × Fin L.order =>
      (((List.ofFn fun k => IsingOn.powerMatrix X ⟨0, L.order_pos⟩ (a k) ^ (m k + 1)).prod
        p.1 p.2 : ℝ) : ℂ)) ⊆ entrywiseWords X := by
  rintro _ ⟨m, rfl⟩
  set u₀ : Fin L.order := ⟨0, L.order_pos⟩ with hu₀
  let l : List (Fin (g + 1)) := (List.ofFn fun k => List.replicate (m k + 1) k).flatten
  have hmem : (0 : Fin (g + 1)) ∈ l :=
    List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨0, rfl⟩, List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have hl : (List.ofFn fun k => IsingOn.powerMatrix X u₀ (a k) ^ (m k + 1)).prod =
      (l.map fun k => IsingOn.powerMatrix X u₀ (a k)).prod := by
    simp only [l, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def,
      List.map_replicate, List.prod_replicate]
  have hpm : ∀ k, IsingOn.powerMatrix X u₀ (a k) =
      (∑ v, X u₀ v ^ (a k + 1))⁻¹ • Matrix.of fun x y => X x y ^ (a k + 1) := fun k => rfl
  refine ⟨((l.map fun k => (∑ v, X u₀ v ^ (a k + 1))⁻¹).prod : ℝ), l.map a,
    by simpa using List.ne_nil_of_mem hmem, ?_⟩
  funext p
  dsimp only
  rw [hl]
  simp only [hpm]
  rw [list_prod_map_smul, List.map_map]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Function.comp_def]

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **`Y^[τ]` lies in the closure of the words** in the entrywise powers of `Y`, for every `τ`
(every tuple of complex numbers indexed by the couplings). -/
theorem couplingKernel_mem_closure (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (τ : ℝ → ℂ) :
    (fun p : Fin L.order × Fin L.order => couplingKernel E τ p.1 p.2) ∈
      polynomialClosure (entrywiseWords X) := by
  obtain ⟨g, a, h⟩ := exists_couplingKernel_mem_closure nh hX nn E
  exact polynomialClosure_mono (powerWords_subset_entrywiseWords a) (h τ)

theorem isoKernel_mem_closure_of_ne (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (z : ℂ) (hz : z ≠ -1) :
    (fun p : Fin L.order × Fin L.order => isoKernel E z p.1 p.2) ∈
      polynomialClosure (entrywiseWords X) := by
  have h := smul_mem_closure_words ((1 + z) ^ E.e)
    (couplingKernel_mem_closure nh hX nn E (fun _ => (1 - z) / (1 + z)))
  rw [isoKernel_eq_smul_couplingKernel E z hz]
  simpa only [Matrix.smul_apply, smul_eq_mul] using h

/-- **`Y^(−1)` lies in the closure of the words**: the entries of `Y^(z)` are polynomials in `z`,
and `Y^(z)` lies in the closure for all `z ≠ −1`. -/
theorem isoKernel_neg_one_mem_closure (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) :
    (fun p : Fin L.order × Fin L.order => isoKernel E (-1) p.1 p.2) ∈
      polynomialClosure (entrywiseWords X) := by
  let coord : Fin L.order × Fin L.order → MvPolynomial Unit ℂ := fun p =>
    if E.supp p.1 p.2 then MvPolynomial.C ((E.t : ℂ)⁻¹) *
      ∏ l, (if E.φ p.1 l = E.φ p.2 l then 1 else MvPolynomial.X ()) else 0
  have hcoord : ∀ w : Unit → ℂ, polynomialTupleMap coord w =
      fun p => isoKernel E (w ()) p.1 p.2 := by
    intro w
    funext p
    simp only [polynomialTupleMap, coord, isoKernel]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> simp
    · simp
  let D : Set (Unit → ℂ) := {w | w () ≠ -1}
  have hpt : (fun _ : Unit => (-1 : ℂ)) ∈ polynomialClosure D := by
    intro Q hQ
    have hQ0 : Q = 0 := by
      apply MvPolynomial.funext_set (fun _ => {z : ℂ | z ≠ -1})
        (fun _ => (Set.finite_singleton (-1 : ℂ)).infinite_compl)
      intro x hx
      rw [map_zero]
      exact hQ x (hx () (Set.mem_univ _))
    rw [hQ0, map_zero]
  have h := polynomialTupleMap_closure_image coord D ⟨_, hpt, rfl⟩
  rw [hcoord] at h
  rw [← polynomialClosure_idempotent]
  refine polynomialClosure_mono ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rw [hcoord]
  exact isoKernel_mem_closure_of_ne nh hX nn E (w ()) hw

/-- **`Y^(z)` lies in the closure of the words** in the entrywise powers of `Y`, for every
complex number `z`. -/
theorem isoKernel_mem_closure (nh : ¬ IsTuringHard P) (hX : ClassActual P L X)
    (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (z : ℂ) :
    (fun p : Fin L.order × Fin L.order => isoKernel E z p.1 p.2) ∈
      polynomialClosure (entrywiseWords X) := by
  by_cases hz : z = -1
  · subst hz
    exact isoKernel_neg_one_mem_closure nh hX nn E
  · exact isoKernel_mem_closure_of_ne nh hX nn E z hz

end SymPlGH.Paper.CouplingsSetEqual
