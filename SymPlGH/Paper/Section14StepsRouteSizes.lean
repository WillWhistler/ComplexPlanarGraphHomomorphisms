module

public import SymPlGH.Paper.Section14StepsRouteNumbered

/-!
# The matchings of the numbered parts keep the sizes (Lemma 14.38(a), the counting of Lemma 14.32)

For Morita lines `M` of a record datum and a letter `a`:

* `reader_apply`: a reader is the sum of the projections onto its identifications;
* `trace_reader`: its trace is `∑_{b,c} m(a, i, b, c) n_b n_c`;
* `rdim_eq`: the dimension of the regular summand is `∑_b n_b²`;
* `sum_mult_sizes`: `∑_i ∑_{b,c} m(a, i, b, c) n_b n_c = (∑_b n_b²) dim Y_a` (the readers sum to one);
* `sizes_of_matchings` (**the sizes of the matching**): if every numbered part of `a` has a matching `e_i`
  and `a` has as many numbers as its dimension, every `e_i` keeps the sizes of the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsRouteSizes

open SymPlGH.Evaluation.Odd.Record Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- The identifications of a reader, as one family. -/
abbrev LineIdx (a : Fin R.letters) (i : Fin (R.readerCount a)) :=
  Σ b : Fin M.blocks, Σ c : Fin M.blocks, Fin (M.mult a i b c) × Fin (M.size b) × Fin (M.size c)

/-- The identification of an index. -/
def lineOf (a : Fin R.letters) (i : Fin (R.readerCount a)) (l : LineIdx M a i) :
    R.Reg × Fin (R.letterDim a) → L.K :=
  M.line a i l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2

theorem inner_lineOf (a : Fin R.letters) (i : Fin (R.readerCount a)) (l : LineIdx M a i) :
    R.inner (lineOf M a i l) (lineOf M a i l) = 1 := by
  obtain ⟨b, c, μ, j, k⟩ := l
  have h := M.line_orthonormal a i b c μ j k b c μ j k
  simpa [lineOf] using h

/-- **A reader is the sum of the projections onto its identifications.** -/
theorem reader_apply (a : Fin R.letters) (i : Fin (R.readerCount a)) (p q : R.Reg × Fin (R.letterDim a)) :
    R.reader a i p q = ∑ l : LineIdx M a i, lineOf M a i l p * R.conj (lineOf M a i l q) := by
  have h := congrFun (M.reader_expand a i (Pi.single q 1)) p
  have lhs : (R.reader a i *ᵥ Pi.single q 1) p = R.reader a i p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have inn : ∀ v : R.Reg × Fin (R.letterDim a) → L.K, R.inner v (Pi.single q 1) = R.conj (v q) := by
    intro v
    simp [RecordDatum.inner, Pi.single_apply]
  rw [lhs] at h
  rw [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inn]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, lineOf]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The trace of a reader** is the number of its identifications, `∑_{b,c} m(a, i, b, c) n_b n_c`. -/
theorem trace_reader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    (R.reader a i).trace = ((∑ b, ∑ c, M.mult a i b c * M.size b * M.size c : ℕ) : L.K) := by
  have e : (R.reader a i).trace = ∑ l : LineIdx M a i, R.inner (lineOf M a i l) (lineOf M a i l) := by
    simp only [Matrix.trace, Matrix.diag, reader_apply M a i, RecordDatum.inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  simp only [inner_lineOf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp [LineIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, mul_assoc]

theorem inner_unit_self (b : Fin M.blocks) (j k : Fin (M.size b)) :
    R.inner (M.unit b j k) (M.unit b j k) = (M.size b : L.K) := by
  have h := M.unit_inner b j k b j k
  simpa using h

theorem linesCharZero_K : CharZero L.K := charZero_of_injective_algebraMap (algebraMap ℚ L.K).injective

theorem linesSize_ne_zero (b : Fin M.blocks) : (M.size b : L.K) ≠ 0 := by
  haveI := linesCharZero_K (L := L)
  exact_mod_cast (M.size_pos b).ne'

theorem inner_sum_right {ι : Type} [Fintype ι] {X : Type} [Fintype X] (u : X → L.K) (f : ι → X → L.K) :
    R.inner u (∑ x, f x) = ∑ x, R.inner u (f x) := by
  simp only [RecordDatum.inner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem inner_smul_right {X : Type} [Fintype X] (u : X → L.K) (c : L.K) (v : X → L.K) :
    R.inner u (c • v) = c * R.inner u v := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The coordinates of an element are its inner products with the matrix units, divided by the size. -/
theorem inner_unit (z : R.Reg → L.K) (b : Fin M.blocks) (j k : Fin (M.size b)) :
    R.inner (M.unit b j k) z = M.coord z b j k * M.size b := by
  conv_lhs => rw [M.expand z]
  simp only [inner_sum_right, inner_smul_right, M.unit_inner]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk; simp [Ne.symm hk]
      · simp
    · intro j' _ hj; simp [Ne.symm hj]
    · simp
  · intro b' _ hb
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
    simp [Ne.symm hb]
  · simp

/-- **The dimension of the regular summand is `∑_b n_b²`.** -/
theorem rdim_eq : ((R.rdim : ℕ) : L.K) = ((∑ b, M.size b * M.size b : ℕ) : L.K) := by
  have coordv : ∀ (p : R.Reg) b (j k : Fin (M.size b)),
      M.coord (Pi.single p 1) b j k = R.conj (M.unit b j k p) / M.size b := by
    intro p b j k
    have h := inner_unit M (Pi.single p 1) b j k
    have e : R.inner (M.unit b j k) (Pi.single p 1) = R.conj (M.unit b j k p) := by
      simp [RecordDatum.inner, Pi.single_apply]
    rw [e] at h
    rw [h, mul_div_cancel_right₀ _ (linesSize_ne_zero M b)]
  have key : ∀ p : R.Reg, (1 : L.K) =
      ∑ b, ∑ j, ∑ k, R.conj (M.unit b j k p) * M.unit b j k p / M.size b := by
    intro p
    have h := congrFun (M.expand (Pi.single p 1)) p
    simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordv] at h
    rw [h]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have tot : ((R.rdim : ℕ) : L.K) = ∑ p : R.Reg, (1 : L.K) := by simp
  rw [tot, Finset.sum_congr rfl fun p _ => key p]
  have inner_eq : ∀ b (j k : Fin (M.size b)),
      ∑ p : R.Reg, R.conj (M.unit b j k p) * M.unit b j k p / M.size b = 1 := by
    intro b j k
    rw [← Finset.sum_div]
    change R.inner (M.unit b j k) (M.unit b j k) / M.size b = 1
    rw [inner_unit_self, div_self (linesSize_ne_zero M b)]
  calc ∑ p : R.Reg, ∑ b, ∑ j, ∑ k, R.conj (M.unit b j k p) * M.unit b j k p / M.size b
      = ∑ b, ∑ j, ∑ k, ∑ p : R.Reg, R.conj (M.unit b j k p) * M.unit b j k p / M.size b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ b, ∑ j : Fin (M.size b), ∑ k : Fin (M.size b), (1 : L.K) := by simp only [inner_eq]
    _ = _ := by simp

/-- **The counting of the numbered parts**: `∑_i ∑_{b,c} m(a, i, b, c) n_b n_c = (∑_b n_b²) dim Y_a`, the
readers of a letter summing to the identity of `R ⊗ Y_a`. -/
theorem sum_mult_sizes (a : Fin R.letters) :
    ∑ i, ∑ b, ∑ c, M.mult a i b c * M.size b * M.size c = (∑ b, M.size b * M.size b) * R.letterDim a := by
  haveI := linesCharZero_K (L := L)
  apply Nat.cast_injective (R := L.K)
  have h : ∑ i, (R.reader a i).trace = ((R.rdim * R.letterDim a : ℕ) : L.K) := by
    rw [← Matrix.trace_sum, laws.reader_sum a, Matrix.trace_one]
    simp
  simp only [trace_reader M] at h
  push_cast at h ⊢
  rw [h]
  have r := rdim_eq M
  push_cast at r
  rw [r]

/-- **The matchings keep the sizes** (Lemma 14.38(a), the counting of the proof of Lemma 14.32): if every
numbered part of the letter `a` has a matching `e_i` (`mult a i b c = [b = e_i c]`) and `a` has as many
numbers as its dimension, then `n_{e_i(c)} = n_c` for every number `i` and every block `c`. -/
theorem sizes_of_matchings (a : Fin R.letters) (hdim : R.letterDim a = R.readerCount a)
    (E : Fin (R.readerCount a) → Equiv.Perm (Fin M.blocks))
    (hE : ∀ i b c, M.mult a i b c = if b = E i c then 1 else 0) (i : Fin (R.readerCount a)) (c : Fin M.blocks) :
    M.size (E i c) = M.size c := by
  set S := ∑ b, M.size b * M.size b with hS
  set A : Fin (R.readerCount a) → ℕ := fun i => ∑ c, M.size (E i c) * M.size c with hA
  have hrow : ∀ i, ∑ b, ∑ c, M.mult a i b c * M.size b * M.size c = A i := by
    intro i
    simp only [hE, ite_mul, one_mul, zero_mul, hA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  have total := sum_mult_sizes M a
  simp only [hrow] at total
  have sq : ∀ i, ∑ c, M.size (E i c) * M.size (E i c) = S := fun i =>
    Equiv.sum_comp (E i) (fun b => M.size b * M.size b)
  have le : ∀ i, A i ≤ S := by
    intro i
    have h2 : 2 * A i ≤ 2 * S := by
      calc 2 * A i = ∑ c, 2 * (M.size (E i c) * M.size c) := by rw [hA, Finset.mul_sum]
        _ ≤ ∑ c, (M.size (E i c) * M.size (E i c) + M.size c * M.size c) := by
            refine Finset.sum_le_sum fun c _ => ?_
            nlinarith [sq_nonneg ((M.size (E i c) : ℤ) - M.size c)]
        _ = 2 * S := by rw [Finset.sum_add_distrib, sq i, ← hS]; ring
    omega
  have eqA : ∀ i, A i = S := by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin (R.readerCount a))), A j ≤ S := fun j _ => le j
    have hsum : ∑ j, A j = ∑ _j : Fin (R.readerCount a), S := by
      rw [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, smul_eq_mul, mul_comm]
    intro j
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum j (Finset.mem_univ j)
  have zero : ∑ c, ((M.size (E i c) : ℤ) - M.size c) ^ 2 = 0 := by
    have e1 : ∑ c, ((M.size (E i c) : ℤ) - M.size c) ^ 2 =
        (∑ c, (M.size (E i c) * M.size (E i c) : ℕ) : ℤ) + (∑ c, (M.size c * M.size c : ℕ) : ℤ) -
          2 * (A i : ℤ) := by
      simp only [hA]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, ← Nat.cast_sum, ← Nat.cast_sum, sq i, ← hS, eqA i]
    ring
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (((M.size (E i c) : ℤ) - M.size c)))).mp
    zero c (Finset.mem_univ c)
  have : (M.size (E i c) : ℤ) - M.size c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp each
  omega

end SymPlGH.Paper.StepsRouteSizes
