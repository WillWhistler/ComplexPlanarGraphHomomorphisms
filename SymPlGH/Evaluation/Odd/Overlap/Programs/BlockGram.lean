module

public import SymPlGH.Evaluation.Odd.Overlap.Positive

/-!
# Reduced operators on one site, block by corner

Theorem 15.22 (at step `j` the next two legs are permuted to the front, and the positive
reduced operator `M_z` is taken there. For example `w_j` is reshaped as a matrix with those legs as rows and the
remaining legs as columns, and the matrix times its adjoint is used; if two end corners differ they are
disjoint for this site resolution, so the pairing vanishes) and Lemmas 12.7 and 12.8.

The site `j` of the compressed word carries a corner `c` that depends on the labels. All reduced
operators are read on one fixed space: the pairs of letters of every corner,
`Σ c, Fin (spin c) × Fin (spin c)`; the operator of a tuple lives on the block of its corner
(`blockMat`). With entries `G e f = Σ_r U e r · conj U f r` (`gramE`) it is a Gram matrix
(`isGram_blockMat_gramE`), the trace of a product of two of them vanishes unless the corners agree and
is then the trace of the product of the entry tables (`trace_blockMat_mul`), it vanishes exactly when
all `U e r` vanish (`blockMat_gramE_eq_zero_iff`), and the sum of its entries at the diagonal pairs
`(e, e), (e', e')` is the squared norm of the contraction `Σ_e U (e, e) r` (`diagSum_blockMat_gramE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace CapBlocks

open Matrix
open scoped BigOperators ComplexOrder

variable {E : Type} [CommRing E] (emb : E →+* ℂ) (σ : E →+* E)
variable {T : ℕ} (spin : Fin T → ℕ)

/-- The pairs of letters of every corner. -/
abbrev BIdx := Σ c : Fin T, Fin (spin c) × Fin (spin c)

/-- The pairs of letters below `s`. -/
def pairs (s : ℕ) : Finset (ℕ × ℕ) := Finset.range s ×ˢ Finset.range s

/-- The entry table `G e f = Σ_r U e r · conj U f r`. -/
def gramE {ρ : Type} (R : Finset ρ) (U : ℕ → ℕ → ρ → E) (e f : ℕ × ℕ) : E :=
  ∑ r ∈ R, U e.1 e.2 r * σ (U f.1 f.2 r)

/-- The operator on the block of the corner `c` with the entry table `G`. -/
def blockMat (c : Fin T) (G : ℕ × ℕ → ℕ × ℕ → E) : Matrix (BIdx spin) (BIdx spin) ℂ :=
  fun a b => if a.1 = c ∧ b.1 = c then emb (G (a.2.1, a.2.2) (b.2.1, b.2.2)) else 0

variable {emb σ}

/-- If `σ` embeds as complex conjugation, the embedding of `∑ u σ(u)` is the sum of the squared
    moduli. -/
theorem emb_sum_mul_conj (hσ : ∀ z, emb (σ z) = star (emb z)) {ρ : Type} (R : Finset ρ) (u : ρ → E) :
    emb (∑ r ∈ R, u r * σ (u r)) = ∑ r ∈ R, ((Complex.normSq (emb (u r)) : ℝ) : ℂ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, hσ, Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- `Σ_r u r · conj u r = 0` exactly when all `u r` vanish. -/
theorem sum_mul_conj_eq_zero_iff (hσ : ∀ z, emb (σ z) = star (emb z)) (hinj : Function.Injective emb)
    {ρ : Type} (R : Finset ρ) (u : ρ → E) :
    ∑ r ∈ R, u r * σ (u r) = 0 ↔ ∀ r ∈ R, u r = 0 := by
  constructor
  · intro h r hr
    have h1 := congrArg emb h
    rw [emb_sum_mul_conj hσ, map_zero] at h1
    have h2 : ∑ r ∈ R, Complex.normSq (emb (u r)) = 0 := by exact_mod_cast h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Complex.normSq_nonneg _)).mp h2 r hr
    rw [Complex.normSq_eq_zero] at h3
    exact (map_eq_zero_iff emb hinj).mp h3
  · intro h
    exact Finset.sum_eq_zero fun r hr => by rw [h r hr, zero_mul]

/-- Finite sums of Gram matrices are Gram matrices. -/
theorem isGram_sum {ρ : Type} {n : Type} (R : Finset ρ) (A : ρ → Matrix n n ℂ) (h : ∀ r ∈ R, IsGram (A r)) :
    IsGram (∑ r ∈ R, A r) := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using IsGram.zero
  | insert r R hr ih =>
    rw [Finset.sum_insert hr]
    exact (h r (Finset.mem_insert_self _ _)).add (ih fun r' h' => h r' (Finset.mem_insert_of_mem h'))

/-- **The reduced operator is positive**: a sum of rank-one Gram matrices. -/
theorem isGram_blockMat_gramE (hσ : ∀ z, emb (σ z) = star (emb z)) (c : Fin T) {ρ : Type} (R : Finset ρ)
    (U : ℕ → ℕ → ρ → E) : IsGram (blockMat emb spin c (gramE σ R U)) := by
  classical
  let v : ρ → BIdx spin → ℂ := fun r a => if a.1 = c then emb (U a.2.1 a.2.2 r) else 0
  have e : blockMat emb spin c (gramE σ R U) = ∑ r ∈ R, vecMulVec (v r) (star (v r)) := by
    ext a b
    simp only [blockMat, gramE, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, v]
    by_cases ha : a.1 = c <;> by_cases hb : b.1 = c <;> simp [ha, hb, map_sum, hσ]
  rw [e]
  exact isGram_sum R _ fun r _ => isGram_vecMulVec (v r)

/-- A sum over pairs in `Fin s` is the sum over the pair set of `s`. -/
theorem sum_fin_pairs {M : Type} [AddCommMonoid M] (s : ℕ) (F : ℕ × ℕ → M) :
    ∑ e : Fin s × Fin s, F (e.1.val, e.2.val) = ∑ e ∈ pairs s, F e := by
  unfold pairs
  rw [Finset.sum_product, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range s, F (a, b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun b => F (a.val, b)) s

/-- **The trace of a product of two reduced operators**: zero unless the corners agree, then the trace
of the product of the entry tables. -/
theorem trace_blockMat_mul (c c' : Fin T) (G G' : ℕ × ℕ → ℕ × ℕ → E) :
    (blockMat emb spin c G * blockMat emb spin c' G').trace =
      if c = c' then emb (∑ e ∈ pairs (spin c), ∑ f ∈ pairs (spin c), G e f * G' f e) else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockMat]
  by_cases hc : c = c'
  · subst hc
    simp only [↓reduceIte, map_sum, map_mul]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single c (fun a _ ha => by simp [ha]) (by simp)]
    simp only [true_and]
    rw [← sum_fin_pairs (spin c) (fun e => ∑ f ∈ pairs (spin c), emb (G e f) * emb (G' f e))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single c (fun a _ ha => by simp [ha]) (by simp)]
    simp only [and_self, ↓reduceIte]
    exact sum_fin_pairs (spin c) (fun f => emb (G (e.1.val, e.2.val) f) * emb (G' f (e.1.val, e.2.val)))
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : a.1 = c
    · by_cases hb : b.1 = c
      · have : ¬ (b.1 = c' ∧ a.1 = c') := fun h => hc (hb ▸ h.1)
        simp [this]
      · simp [hb]
    · simp [ha]

/-- **The reduced operator vanishes exactly when the reshaped vector does.** -/
theorem blockMat_gramE_eq_zero_iff (hσ : ∀ z, emb (σ z) = star (emb z)) (hinj : Function.Injective emb)
    (c : Fin T) {ρ : Type} (R : Finset ρ) (U : ℕ → ℕ → ρ → E) :
    blockMat emb spin c (gramE σ R U) = 0 ↔ ∀ e ∈ pairs (spin c), ∀ r ∈ R, U e.1 e.2 r = 0 := by
  constructor
  · intro h e he r hr
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp he
    have := congrFun (congrFun h ⟨c, (⟨e.1, Finset.mem_range.mp h1⟩, ⟨e.2, Finset.mem_range.mp h2⟩)⟩)
      ⟨c, (⟨e.1, Finset.mem_range.mp h1⟩, ⟨e.2, Finset.mem_range.mp h2⟩)⟩
    simp only [blockMat, and_self, ↓reduceIte, Matrix.zero_apply] at this
    have hz := (map_eq_zero_iff emb hinj).mp this
    exact (sum_mul_conj_eq_zero_iff hσ hinj R (fun r => U e.1 e.2 r)).mp hz r hr
  · intro h
    ext a b
    simp only [blockMat, Matrix.zero_apply]
    split_ifs with hab
    · obtain ⟨ha, hb⟩ := hab
      have hmem : ∀ a : BIdx spin, a.1 = c → ((a.2.1 : ℕ), (a.2.2 : ℕ)) ∈ pairs (spin c) := by
        intro a ha
        subst ha
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr a.2.1.isLt, Finset.mem_range.mpr a.2.2.isLt⟩
      rw [gramE, Finset.sum_eq_zero fun r hr => by rw [h _ (hmem a ha) r hr, zero_mul], map_zero]
    · rfl

/-- **The diagonal pairs**: the sum of the entries at `(e, e), (e', e')` is the squared norm of the
contraction `Σ_e U (e, e)`. -/
theorem diagSum_blockMat_gramE (c : Fin T) {ρ : Type} (R : Finset ρ) (U : ℕ → ℕ → ρ → E) :
    ∑ a : Fin T, ∑ e : Fin (spin a), ∑ e' : Fin (spin a),
      blockMat emb spin c (gramE σ R U) ⟨a, (e, e)⟩ ⟨a, (e', e')⟩ =
      emb (∑ r ∈ R, (∑ e ∈ Finset.range (spin c), U e e r) *
        σ (∑ e ∈ Finset.range (spin c), U e e r)) := by
  classical
  rw [Finset.sum_eq_single c (fun a _ ha => by simp [blockMat, ha]) (by simp)]
  simp only [blockMat, and_self, ↓reduceIte, gramE]
  have hr : ∀ r, ∑ e ∈ Finset.range (spin c), U e e r = ∑ e : Fin (spin c), U e e r :=
    fun r => (Fin.sum_univ_eq_sum_range (fun e => U e e r) _).symm
  simp_rw [hr]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ e : Fin (spin c), ∑ r ∈ R, ∑ e' : Fin (spin c), emb (U e e r) * emb (σ (U e' e' r)) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ r ∈ R, ∑ e : Fin (spin c), ∑ e' : Fin (spin c), emb (U e e r) * emb (σ (U e' e' r)) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm

end CapBlocks

end SymPlGH.Evaluation.Odd.Overlap
