module

public import SymPlGH.FiniteType.Rays
public import SymPlGH.Util.SharedFacts

/-!
# Overlaps, cap factors and finitely many rays

This file proves the array part of Lemmas 7.7, 7.8 and 7.10, and the two
binary readings of Lemma 7.9.

* A normalized squared overlap is the Frobenius pairing of two
  normalized rank-one matrices. A basis of the span of these matrices
  inside a space of dimension `(card ι)^2` shows that finitely many
  overlap values give finitely many normalized matrices.
* At a word of length `w` the disk of `F` and the reflection of `G` is
  capped in `w` adjacent steps, starting with the last slot of `F`.
  The squared norms telescope from `‖F‖²‖G‖²` to `|⟨F,G⟩|²`, and a zero
  intermediate stays zero. If the factors of exactly these caps lie in
  a finite set, the rays at the word are finite.
* The factor of one cap is the entry sum of the second reading `D` of
  the reduced Gram divided by the norm, the first reading `B` has the
  norm as entry sum, and the diagonals of `B` and `D` agree. Flat
  readings over a finite set of roots of unity give finitely many cap
  factors, including the zero case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open scoped ComplexConjugate BigOperators

section Pairing

variable {ι : Type*} [Fintype ι]

/-- The Frobenius pairing, linear in the first and conjugate linear in
the second matrix. -/
def frob (X Y : Matrix ι ι ℂ) : ℂ := ∑ i, ∑ j, X i j * conj (Y i j)

/-- The normalized squared overlap of two arrays; zero if either
array is zero. -/
def overlap (F G : ι → ℂ) : ℝ :=
  Complex.normSq (∑ i, F i * conj (G i)) / (sqNorm F * sqNorm G)

/-- The Frobenius pairing of normalised rays is the overlap. -/
theorem frob_normRay (F G : ι → ℂ) :
    frob (normRay F) (normRay G) = (overlap F G : ℂ) := by
  unfold frob overlap
  simp only [normRay_apply, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have hs : (Complex.normSq (∑ i, F i * conj (G i)) : ℂ) =
      (∑ i, F i * conj (G i)) * ∑ j, conj (F j) * G j := by
    rw [← Complex.mul_conj, map_sum]
    simp only [map_mul, Complex.conj_conj]
  rw [Complex.ofReal_div, hs, Complex.ofReal_mul, Finset.sum_mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hF : (sqNorm F : ℂ) = 0
  · simp [hF]
  · by_cases hG : (sqNorm G : ℂ) = 0
    · simp [hG]
    · field_simp

/-- The Frobenius pairing is additive in its second argument. -/
theorem frob_add_right (X Y Y' : Matrix ι ι ℂ) :
    frob X (Y + Y') = frob X Y + frob X Y' := by
  simp only [frob, Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- The Frobenius pairing is conjugate linear in its second argument. -/
theorem frob_smul_right (X Y : Matrix ι ι ℂ) (c : ℂ) :
    frob X (c • Y) = conj c * frob X Y := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Frobenius pairing is additive on differences in its first argument. -/
theorem frob_sub_left (X X' Y : Matrix ι ι ℂ) :
    frob (X - X') Y = frob X Y - frob X' Y := by
  simp only [frob, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- A disk with zero Frobenius norm is zero. -/
theorem eq_zero_of_frob_self (X : Matrix ι ι ℂ) (h : frob X X = 0) : X = 0 := by
  have hreal : frob X X = ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
    simp only [frob, Complex.mul_conj, Complex.ofReal_sum]
  rw [hreal, Complex.ofReal_eq_zero] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (X i j)).mp h
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (X i j)).mp
    (h1 i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))

/-- A matrix in the span of a family that pairs to zero with every
member of the family is zero. -/
theorem eq_zero_of_frob_span (P : Set (Matrix ι ι ℂ)) {X : Matrix ι ι ℂ}
    (hX : X ∈ Submodule.span ℂ P) (h : ∀ Y ∈ P, frob X Y = 0) : X = 0 := by
  let Z : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := {Y | frob X Y = 0}
      add_mem' := by
        intro Y Y' hY hY'
        simp only [Set.mem_ofPred_eq] at hY hY' ⊢
        rw [frob_add_right, hY, hY', add_zero]
      zero_mem' := by simp [frob]
      smul_mem' := by
        intro c Y hY
        simp only [Set.mem_ofPred_eq] at hY ⊢
        rw [frob_smul_right, hY, mul_zero] }
  have hle : Submodule.span ℂ P ≤ Z := Submodule.span_le.mpr h
  exact eq_zero_of_frob_self X (hle hX)

/-- S3.2, basis step. If all normalized squared overlaps of members of
`S` lie in a finite set `Ω`, then `S` has finitely many normalized
matrices, at most `|Ω|^((card ι)^2)`. -/
theorem normRay_image_finite_of_overlaps (S : Set (ι → ℂ)) (Ω : Set ℝ) (hΩ : Ω.Finite)
    (hov : ∀ F ∈ S, ∀ G ∈ S, overlap F G ∈ Ω) :
    (normRay '' S).Finite ∧ (normRay '' S).ncard ≤ Ω.ncard ^ (Fintype.card ι ^ 2) := by
  classical
  let P : Set (Matrix ι ι ℂ) := normRay '' S
  obtain ⟨b, hbP, hspan, hli⟩ := exists_linearIndependent ℂ P
  have : Finite b := hli.finite
  have : Finite Ω := hΩ.to_subtype
  have hval : ∀ X ∈ P, ∀ Y ∈ P, ∃ r ∈ Ω, frob X Y = (r : ℂ) := by
    rintro X ⟨F, hF, rfl⟩ Y ⟨G, hG, rfl⟩
    exact ⟨overlap F G, hov F hF G hG, frob_normRay F G⟩
  let ψ : P → (b → Ω) := fun X y =>
    ⟨(frob X.1 y.1).re, by
      obtain ⟨r, hr, he⟩ := hval X.1 X.2 y.1 (hbP y.2)
      rw [he, Complex.ofReal_re]
      exact hr⟩
  have hψ : Function.Injective ψ := by
    intro X X' hXX'
    apply Subtype.ext
    have hsame : ∀ y ∈ b, frob X.1 y = frob X'.1 y := by
      intro y hy
      have hre := congrArg Subtype.val (congrFun hXX' ⟨y, hy⟩)
      obtain ⟨r, _, hr⟩ := hval X.1 X.2 y (hbP hy)
      obtain ⟨r', _, hr'⟩ := hval X'.1 X'.2 y (hbP hy)
      simp only [ψ, hr, hr', Complex.ofReal_re] at hre
      rw [hr, hr', hre]
    have hmem : X.1 - X'.1 ∈ Submodule.span ℂ b := by
      rw [hspan]
      exact Submodule.sub_mem _ (Submodule.subset_span X.2) (Submodule.subset_span X'.2)
    have hzero := eq_zero_of_frob_span b hmem fun y hy => by
      rw [frob_sub_left, hsame y hy, sub_self]
    exact sub_eq_zero.mp hzero
  have : Finite P := Finite.of_injective ψ hψ
  refine ⟨Set.toFinite P, ?_⟩
  have hcard : Nat.card P ≤ Nat.card (b → Ω) := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_coe_set_eq, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  have hb : b.ncard ≤ Fintype.card ι ^ 2 := by
    have h1 := hli.cardinalMk_le_finrank
    rw [Module.finrank_matrix, Module.finrank_self, mul_one] at h1
    have h2 : (Nat.card b : Cardinal) ≤ (Fintype.card ι * Fintype.card ι : ℕ) := by
      rw [Nat.cast_card]
      exact h1
    rw [← Nat.card_coe_set_eq, sq]
    exact_mod_cast h2
  rcases S.eq_empty_or_nonempty with hS | ⟨F, hF⟩
  · simp [hS]
  · have hpos : 0 < Ω.ncard := (Set.ncard_pos hΩ).mpr ⟨_, hov F hF F hF⟩
    exact hcard.trans (Nat.pow_le_pow_right hpos hb)

end Pairing

section Caps

variable {C : Type*} [Fintype C]

/-- A sum over tuples of length `m + 1` splits as a sum over the initial part and the last entry. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} (f : (Fin (m + 1) → C) → M) :
    ∑ x, f x = ∑ a : Fin m → C, ∑ c : C, f (Fin.snoc a c) := by
  rw [← (Fin.snocEquiv (fun _ => C)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- A fourfold sum over `a, x, b, y` can be reordered to sum over `x` and `y` first. -/
theorem sum_swap4 {M α β γ δ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ x, ∑ b, ∑ y, f a x b y = ∑ x, ∑ y, ∑ a, ∑ b, f a x b y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ a, ∑ b, ∑ y, f a x b y = ∑ a, ∑ y, ∑ b, f a x b y :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ b, f a x b y := Finset.sum_comm

/-- A fourfold sum can be reordered to sum over the last two indices first. -/
theorem sum_swap22 {M α β γ δ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ x, ∑ y, f a b x y = ∑ x, ∑ y, ∑ a, ∑ b, f a b x y := by
  calc ∑ a, ∑ b, ∑ x, ∑ y, f a b x y = ∑ a, ∑ x, ∑ b, ∑ y, f a b x y :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, ∑ b, f a b x y := sum_swap4 _

/-- A disk on a word of length `m` together with a reflected word: the
entry `X a b` has `a` on the forward word and `b` on the reflected one,
so that the last slots of `a` and `b` are cyclically adjacent. -/
abbrev Disk (C : Type*) (m : ℕ) := (Fin m → C) → (Fin m → C) → ℂ

/-- The disjoint product of `F` and the conjugate reflection of `G`. -/
def pairDisk {w : ℕ} (F G : (Fin w → C) → ℂ) : Disk C w := fun a b => F a * conj (G b)

/-- The adjacent cap of the last forward slot and the first reflected
slot, summing their common colour. -/
def capLast {m : ℕ} (X : Disk C (m + 1)) : Disk C m :=
  fun a b => ∑ c, X (Fin.snoc a c) (Fin.snoc b c)

/-- The squared norm of a disk on all assignments. -/
def diskNorm {m : ℕ} (X : Disk C m) : ℝ := ∑ a, ∑ b, Complex.normSq (X a b)

/-- The closed value after all `m` caps. -/
def capAll : (m : ℕ) → Disk C m → ℂ
  | 0, X => X Fin.elim0 Fin.elim0
  | m + 1, X => capAll m (capLast X)

/-- The local premise of S3.2: the factor of each of the `m` adjacent
caps, taken in order, lies in `A` whenever the disk before the cap is
nonzero. -/
def CapFactorsIn (A : Set ℝ) : (m : ℕ) → Disk C m → Prop
  | 0, _ => True
  | m + 1, X => (diskNorm X ≠ 0 → diskNorm (capLast X) / diskNorm X ∈ A) ∧
      CapFactorsIn A m (capLast X)

/-- Products of `m` elements of `A`. -/
def prodSet (A : Set ℝ) (m : ℕ) : Set ℝ :=
  (fun a : Fin m → A => ∏ i, (a i : ℝ)) '' Set.univ

/-- The disk norm vanishes exactly at zero. -/
theorem diskNorm_eq_zero_iff {m : ℕ} (X : Disk C m) : diskNorm X = 0 ↔ X = 0 := by
  unfold diskNorm
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (X a b)).mp h
    funext a b
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg (X a b)).mp
      (h1 a (Finset.mem_univ a))
    exact Complex.normSq_eq_zero.mp (h2 b (Finset.mem_univ b))
  · rintro rfl
    simp

/-- Capping all ports takes the trace. -/
theorem capAll_eq_sum : ∀ (m : ℕ) (X : Disk C m), capAll m X = ∑ x, X x x
  | 0, X => by
    rw [capAll, Fintype.sum_unique]
    congr
  | m + 1, X => by
    rw [capAll, capAll_eq_sum m, sum_snoc]
    rfl

/-- Capping the zero disk gives zero. -/
theorem capAll_zero (m : ℕ) : capAll m (0 : Disk C m) = 0 := by
  rw [capAll_eq_sum]
  simp

/-- The norm of a pair disk is the product of the squared norms. -/
theorem diskNorm_pairDisk {w : ℕ} (F G : (Fin w → C) → ℂ) :
    diskNorm (pairDisk F G) = sqNorm F * sqNorm G := by
  simp only [diskNorm, pairDisk, sqNorm, Complex.normSq_mul, Complex.normSq_conj,
    Finset.sum_mul_sum]

/-- Capping a pair disk gives the inner product. -/
theorem capAll_pairDisk {w : ℕ} (F G : (Fin w → C) → ℂ) :
    capAll w (pairDisk F G) = ∑ x, F x * conj (G x) := by
  rw [capAll_eq_sum]
  rfl

/-- The norm of a disk of length zero is the squared modulus of its cap. -/
theorem diskNorm_zero_length (X : Disk C 0) :
    diskNorm X = Complex.normSq (capAll 0 X) := by
  rw [diskNorm, Fintype.sum_unique, Fintype.sum_unique, capAll]
  congr

/-- The telescoping identity of S3.2: after all caps the normalized
squared value is zero or a product of the `m` cap factors. -/
theorem ratio_mem_of_capFactorsIn (A : Set ℝ) :
    ∀ (m : ℕ) (X : Disk C m), CapFactorsIn A m X →
      Complex.normSq (capAll m X) / diskNorm X ∈ insert (0 : ℝ) (prodSet A m)
  | 0, X, _ => by
    rw [diskNorm_zero_length]
    by_cases h : Complex.normSq (capAll 0 X) = 0
    · simp [h]
    · rw [div_self h]
      exact Or.inr ⟨fun i => Fin.elim0 i, Set.mem_univ _, by simp⟩
  | m + 1, X, ⟨hfac, hrest⟩ => by
    by_cases hX : diskNorm X = 0
    · simp [hX]
    have ha := hfac hX
    have ih := ratio_mem_of_capFactorsIn A m (capLast X) hrest
    rw [capAll]
    by_cases hY : diskNorm (capLast X) = 0
    · rw [(diskNorm_eq_zero_iff _).mp hY, capAll_zero]
      simp
    have hsplit : Complex.normSq (capAll m (capLast X)) / diskNorm X =
        (diskNorm (capLast X) / diskNorm X) *
          (Complex.normSq (capAll m (capLast X)) / diskNorm (capLast X)) := by
      field_simp
    rw [hsplit]
    rcases ih with h0 | ⟨p, _, hp⟩
    · rw [h0, mul_zero]
      exact Set.mem_insert _ _
    · refine Or.inr ⟨Fin.cons ⟨_, ha⟩ p, Set.mem_univ _, ?_⟩
      rw [← hp]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The product set is finite with bounded size. -/
theorem prodSet_finite (A : Set ℝ) (hA : A.Finite) (m : ℕ) :
    (prodSet A m).Finite ∧ (prodSet A m).ncard ≤ A.ncard ^ m := by
  have : Finite A := hA.to_subtype
  refine ⟨by unfold prodSet; exact Set.finite_univ.image _, ?_⟩
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **(Lemma 7.10) with the local premise** (Lemma 7.10).
At a word of length `w`, if the factors of the `w` adjacent caps of each
pair of tables, one of them reflected, lie in a finite set `A`, then
there are finitely many rays, at most `(1 + |A|^w)^((card C^w)^2)`
including zero. -/
theorem finite_rays_of_capFactors {w : ℕ} (S : Set ((Fin w → C) → ℂ)) (A : Set ℝ)
    (hA : A.Finite) (caps : ∀ F ∈ S, ∀ G ∈ S, CapFactorsIn A w (pairDisk F G)) :
    (projectiveRay ℂ '' S).Finite ∧
      (projectiveRay ℂ '' S).ncard ≤ (1 + A.ncard ^ w) ^ ((Fintype.card C ^ w) ^ 2) := by
  obtain ⟨hPf, hPc⟩ := prodSet_finite A hA w
  let Ω : Set ℝ := insert 0 (prodSet A w)
  have hΩ : Ω.Finite := hPf.insert 0
  have hov : ∀ F ∈ S, ∀ G ∈ S, overlap F G ∈ Ω := by
    intro F hF G hG
    have h := ratio_mem_of_capFactorsIn A w (pairDisk F G) (caps F hF G hG)
    rwa [capAll_pairDisk, diskNorm_pairDisk] at h
  obtain ⟨hfin, hcard⟩ := normRay_image_finite_of_overlaps S Ω hΩ hov
  refine ⟨(finite_projectiveRay_iff_normRay S).mpr hfin, ?_⟩
  rw [ncard_projectiveRay_eq_normRay]
  refine hcard.trans ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  refine (Set.ncard_insert_le 0 _).trans ?_
  omega

end Caps

section Readings

variable {C : Type*} [Fintype C]

/-- The first binary reading of the reduced Gram at the last cap,
`B(x,y) = R(x,y,y,x)` times the squared norm Lemma 7.9. -/
def readB {m : ℕ} (X : Disk C (m + 1)) : Matrix C C ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, X (Fin.snoc a x) (Fin.snoc b y) *
    conj (X (Fin.snoc a x) (Fin.snoc b y))

/-- The second binary reading, `D(x,x') = R(x,x,x',x')` times the
squared norm Lemma 7.9. -/
def readD {m : ℕ} (X : Disk C (m + 1)) : Matrix C C ℂ :=
  Matrix.of fun x x' => ∑ a, ∑ b, X (Fin.snoc a x) (Fin.snoc b x) *
    conj (X (Fin.snoc a x') (Fin.snoc b x'))

/-- The diagonal of the B reading is the D reading. -/
theorem readB_diag_eq_readD {m : ℕ} (X : Disk C (m + 1)) (x : C) :
    readB X x x = readD X x x := rfl

/-- The `B` readout of a disk as a real sum. -/
theorem readB_apply_real {m : ℕ} (X : Disk C (m + 1)) (x y : C) :
    readB X x y = ((∑ a, ∑ b, Complex.normSq (X (Fin.snoc a x) (Fin.snoc b y)) : ℝ) : ℂ) := by
  simp only [readB, Matrix.of_apply, Complex.mul_conj, Complex.ofReal_sum]

/-- The entry sum of the first reading is the squared norm. -/
theorem sum_readB {m : ℕ} (X : Disk C (m + 1)) :
    ∑ x, ∑ y, readB X x y = (diskNorm X : ℂ) := by
  simp only [readB_apply_real, ← Complex.ofReal_sum]
  congr 1
  unfold diskNorm
  rw [sum_snoc]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    sum_snoc (fun b => Complex.normSq (X (Fin.snoc a x) b))]
  exact (sum_swap4 _).symm

/-- The entry sum of the second reading is the squared norm after the
cap, so that the cap factor is this sum divided by the norm (Lemma 7.9). -/
theorem sum_readD {m : ℕ} (X : Disk C (m + 1)) :
    ∑ x, ∑ x', readD X x x' = (diskNorm (capLast X) : ℂ) := by
  unfold diskNorm capLast readD
  simp only [Matrix.of_apply, Complex.ofReal_sum]
  have h : ∀ a b, (Complex.normSq (∑ c, X (Fin.snoc a c) (Fin.snoc b c)) : ℂ) =
      ∑ x, ∑ x', X (Fin.snoc a x) (Fin.snoc b x) * conj (X (Fin.snoc a x') (Fin.snoc b x')) := by
    intro a b
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  simp only [h]
  exact (sum_swap22 _).symm

/-- If the first reading vanishes on the whole diagonal then the
second reading is zero. -/
theorem readD_eq_zero_of_diag {m : ℕ} (X : Disk C (m + 1)) (h : ∀ x, readB X x x = 0) :
    readD X = 0 := by
  have hz : ∀ x a b, X (Fin.snoc a x) (Fin.snoc b x) = 0 := by
    intro x a b
    have hx := h x
    rw [readB_apply_real, Complex.ofReal_eq_zero] at hx
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hx a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Complex.normSq_nonneg _).mp h1 b (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp h2
  ext x x'
  simp [readD, hz]

/-- All ratios of nonzero entries lie in `U`. -/
def RatiosIn (U : Set ℂ) (T : Matrix C C ℂ) : Prop :=
  ∀ x y x' y', T x y ≠ 0 → T x' y' ≠ 0 → T x y / T x' y' ∈ U

/-- The possible cap factors from flat readings over `U`: a support of
the uniform first reading and a normalized second reading with entries
in `U` or zero. -/
def factorSet (C : Type*) [Fintype C] (U : Set ℂ) : Set ℝ :=
  (fun p : Finset (C × C) × (C → C → (insert (0 : ℂ) U : Set ℂ)) =>
    (∑ x, ∑ y, ((p.2 x y : ℂ))).re / (p.1.card : ℝ)) '' Set.univ

/-- The factor set is finite with bounded size. -/
theorem factorSet_finite (U : Set ℂ) (hU : U.Finite) :
    (factorSet C U).Finite ∧
      (factorSet C U).ncard ≤ 2 ^ (Fintype.card C ^ 2) * (1 + U.ncard) ^ (Fintype.card C ^ 2) := by
  classical
  have : Finite (insert (0 : ℂ) U : Set ℂ) := (hU.insert 0).to_subtype
  refine ⟨by unfold factorSet; exact Set.finite_univ.image _, ?_⟩
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card (α := Finset (C × C)),
    Fintype.card_finset, Fintype.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, ← sq, ← pow_mul, ← sq]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  refine (Set.ncard_insert_le 0 _).trans ?_
  omega

private alias eq_one_of_pos_real_finOrder := SymPlGH.Shared.eq_one_of_pos_of_finOrder

/-- **Two readings fix the cap factor** (Lemmas 7.9 and 26.4). If both readings of a nonzero disk have all
ratios of nonzero entries in a set `U` of roots of unity, the factor of
the last cap lies in `factorSet C U`. The first reading is uniform on
its support; a nonzero diagonal entry fixes the scale of the second,
and a zero diagonal makes the second reading and the factor zero. -/
theorem capFactor_mem_factorSet (U : Set ℂ) (hU : ∀ u ∈ U, IsOfFinOrder u) {m : ℕ}
    (X : Disk C (m + 1)) (hX : diskNorm X ≠ 0) (hB : RatiosIn U (readB X))
    (hD : RatiosIn U (readD X)) :
    diskNorm (capLast X) / diskNorm X ∈ factorSet C U := by
  classical
  -- real form of the first reading
  let b : C → C → ℝ := fun x y => ∑ a, ∑ c, Complex.normSq (X (Fin.snoc a x) (Fin.snoc c y))
  have hbB : ∀ x y, readB X x y = (b x y : ℂ) := readB_apply_real X
  have hb0 : ∀ x y, 0 ≤ b x y := fun x y =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _
  by_cases hdiag : ∃ x0, readB X x0 x0 ≠ 0
  · obtain ⟨x0, hx0⟩ := hdiag
    let β : ℝ := b x0 x0
    have hβ : 0 < β := lt_of_le_of_ne (hb0 x0 x0) (fun h => hx0 (by rw [hbB]; exact_mod_cast h.symm))
    -- positive entries of the first reading all equal β
    have hconst : ∀ x y, b x y ≠ 0 → b x y = β := by
      intro x y hxy
      have hne : readB X x y ≠ 0 := by rw [hbB]; exact_mod_cast hxy
      have hr := hU _ (hB x y x0 x0 hne hx0)
      rw [hbB, hbB, ← Complex.ofReal_div] at hr
      have hpos : 0 < b x y / β := div_pos (lt_of_le_of_ne (hb0 x y) (Ne.symm hxy)) hβ
      have := eq_one_of_pos_real_finOrder hpos hr
      field_simp at this
      exact this
    let s : Finset (C × C) := Finset.univ.filter fun p => b p.1 p.2 ≠ 0
    have hsumB : (∑ x, ∑ y, b x y) = β * s.card := by
      have h1 : ∀ x y, b x y = if b x y ≠ 0 then β else 0 := by
        intro x y
        by_cases h : b x y ≠ 0
        · rw [ite_eq_left h, hconst x y h]
        · rw [ite_eq_right h]
          exact not_not.mp h
      rw [← Finset.sum_product' (f := fun x y => b x y)]
      simp only [Finset.univ_product_univ]
      rw [Finset.sum_congr rfl fun p _ => h1 p.1 p.2, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have hN : diskNorm X = β * s.card := by
      have h := sum_readB X
      simp only [hbB, ← Complex.ofReal_sum] at h
      rw [← hsumB]
      exact_mod_cast h.symm
    -- normalized second reading
    have hDx0 : readD X x0 x0 = (β : ℂ) := by rw [← readB_diag_eq_readD, hbB]
    have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    let E : C → C → (insert (0 : ℂ) U : Set ℂ) := fun x y =>
      ⟨readD X x y / β, by
        by_cases h : readD X x y = 0
        · rw [h, zero_div]
          exact Set.mem_insert _ _
        · have := hD x y x0 x0 h (by rw [hDx0]; exact hβc)
          rw [hDx0] at this
          exact Set.mem_insert_of_mem _ this⟩
    refine ⟨(s, E), Set.mem_univ _, ?_⟩
    have hsD := sum_readD X
    have hcard : (s.card : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hN
      exact hX hN
    simp only [E]
    have hE : (∑ x, ∑ y, readD X x y / (β : ℂ)) = (diskNorm (capLast X) : ℂ) / β := by
      rw [← hsD, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_div]
    rw [hE, ← Complex.ofReal_div, Complex.ofReal_re, hN]
    field_simp
  · push Not at hdiag
    have hD0 := readD_eq_zero_of_diag X hdiag
    have hcap : diskNorm (capLast X) = 0 := by
      have h := sum_readD X
      rw [hD0] at h
      simp only [Matrix.zero_apply, Finset.sum_const_zero] at h
      exact_mod_cast h.symm
    refine ⟨(∅, fun _ _ => ⟨0, Set.mem_insert _ _⟩), Set.mem_univ _, ?_⟩
    simp [hcap]

/-- Both readings satisfy `P` at every cap of the chain where the disk
before the cap is nonzero. -/
def ReadingsIn (P : Matrix C C ℂ → Prop) : (m : ℕ) → Disk C m → Prop
  | 0, _ => True
  | m + 1, X => (diskNorm X ≠ 0 → P (readB X) ∧ P (readD X)) ∧ ReadingsIn P m (capLast X)

/-- If every table satisfying `P` satisfies `Q`, readings in `P` are readings in `Q`. -/
theorem ReadingsIn.mono {P Q : Matrix C C ℂ → Prop} (hPQ : ∀ T, P T → Q T) :
    ∀ (m : ℕ) (X : Disk C m), ReadingsIn P m X → ReadingsIn Q m X
  | 0, _, _ => trivial
  | m + 1, X, ⟨h, hrest⟩ =>
    ⟨fun hX => ⟨hPQ _ (h hX).1, hPQ _ (h hX).2⟩, ReadingsIn.mono hPQ m (capLast X) hrest⟩

/-- Flat readings at every cap of the chain, over `U`. -/
abbrev FlatReadings (U : Set ℂ) : (m : ℕ) → Disk C m → Prop := ReadingsIn (RatiosIn U)

/-- Flat readings have cap factors in the factor set. -/
theorem capFactorsIn_of_flatReadings (U : Set ℂ) (hU : ∀ u ∈ U, IsOfFinOrder u) :
    ∀ (m : ℕ) (X : Disk C m), FlatReadings U m X → CapFactorsIn (factorSet C U) m X
  | 0, _, _ => trivial
  | m + 1, X, ⟨hflat, hrest⟩ =>
    ⟨fun hX => capFactor_mem_factorSet U hU X hX (hflat hX).1 (hflat hX).2,
      capFactorsIn_of_flatReadings U hU m (capLast X) hrest⟩

/-- **Finitely many rays from flat readings** (Theorem 26.5, Lemma 7.9 and Corollary 7.12). At a
word of length `w`, if the two binary
readings at each of the `w` caps of every comparison have all ratios of
nonzero entries in a finite set `U` of roots of unity, the rays are
finite, and their number including zero is at most
`(1 + (2^(q^2) (1 + |U|)^(q^2))^w)^((q^w)^2)` with `q = card C`. -/
theorem finite_rays_of_flatReadings {w : ℕ} (S : Set ((Fin w → C) → ℂ)) (U : Set ℂ)
    (hU : U.Finite) (hroots : ∀ u ∈ U, IsOfFinOrder u)
    (flat : ∀ F ∈ S, ∀ G ∈ S, FlatReadings U w (pairDisk F G)) :
    (projectiveRay ℂ '' S).Finite ∧
      (projectiveRay ℂ '' S).ncard ≤
        (1 + (2 ^ (Fintype.card C ^ 2) * (1 + U.ncard) ^ (Fintype.card C ^ 2)) ^ w) ^
          ((Fintype.card C ^ w) ^ 2) := by
  obtain ⟨hAf, hAc⟩ := factorSet_finite (C := C) U hU
  obtain ⟨hfin, hcard⟩ := finite_rays_of_capFactors S (factorSet C U) hAf
    fun F hF G hG => capFactorsIn_of_flatReadings U hroots w _ (flat F hF G hG)
  refine ⟨hfin, hcard.trans ?_⟩
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_left hAc w

end Readings

end SymPlGH.FiniteType
