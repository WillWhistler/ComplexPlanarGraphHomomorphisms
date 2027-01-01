module

public import SymPlGH.Problem.Nonplanar.NonplanarSupport

/-!
# Gram constructions in the nonplanar frame

Two copies of an actual function may share their final variable and
have that variable summed out. The resulting function of two ordered
rows is a Gram kernel. All steps use the nonplanar-realizable
operations: reindexing, pointwise multiplication, and summation.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {F : Type*} [Field F] {d n : ℕ}

/-- Send an old row coordinate to the first of two new row blocks,
and send the old last coordinate to the new shared last coordinate. -/
def gramLeftIndex (n : ℕ) : Fin (n + 1) → Fin (n + n + 1) :=
  Fin.lastCases (Fin.last (n + n))
    (fun i => (Fin.castAdd n i).castSucc)

/-- Send an old row coordinate to the second new row block. -/
def gramRightIndex (n : ℕ) : Fin (n + 1) → Fin (n + n + 1) :=
  Fin.lastCases (Fin.last (n + n))
    (fun i => (Fin.natAdd n i).castSucc)

/-- The two-row kernel obtained by contracting the shared final
variable of two copies of `f`. -/
def nonplanarGramKernel
    (f : (Fin (n + 1) → Fin d) → F) :
    (Fin (n + n) → Fin d) → F :=
  fun rows => ∑ z : Fin d,
    f (Fin.snoc rows z ∘ gramLeftIndex n) *
      f (Fin.snoc rows z ∘ gramRightIndex n)

/-- The same contraction with potentially different functions on the
two row blocks. This is the shape of the phase Gram construction. -/
def nonplanarCrossGramKernel
    (f g : (Fin (n + 1) → Fin d) → F) :
    (Fin (n + n) → Fin d) → F :=
  fun rows => ∑ z : Fin d,
    f (Fin.snoc rows z ∘ gramLeftIndex n) *
      g (Fin.snoc rows z ∘ gramRightIndex n)

/-- Reindexing along the left Gram index keeps the left block and the shared last variable. -/
theorem gramLeftIndex_append_snoc
    (left right : Fin n → Fin d) (z : Fin d) :
    Fin.snoc (Fin.append left right) z ∘ gramLeftIndex n =
      Fin.snoc left z := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [gramLeftIndex]
  | cast i =>
      simp [gramLeftIndex, Fin.snoc_castSucc, Fin.append_left]

/-- Reindexing along the right Gram index keeps the right block and the shared last variable. -/
theorem gramRightIndex_append_snoc
    (left right : Fin n → Fin d) (z : Fin d) :
    Fin.snoc (Fin.append left right) z ∘ gramRightIndex n =
      Fin.snoc right z := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [gramRightIndex]
  | cast i =>
      simp only [Function.comp_apply, gramRightIndex,
        Fin.lastCases_castSucc, Fin.snoc_castSucc]
      exact Fin.append_right left right i

/-- At two specified rows, the kernel is the familiar scalar
product over the shared colour. -/
theorem nonplanarGramKernel_append
    (f : (Fin (n + 1) → Fin d) → F)
    (left right : Fin n → Fin d) :
    nonplanarGramKernel f (Fin.append left right) =
      ∑ z : Fin d,
        f (Fin.snoc left z) * f (Fin.snoc right z) := by
  simp only [nonplanarGramKernel, gramLeftIndex_append_snoc,
    gramRightIndex_append_snoc]

/-- The cross Gram kernel of `f` and `g` at the concatenation of two rows `left`, `right` is `∑_z
    f(left, z) g(right, z)`. -/
theorem nonplanarCrossGramKernel_append
    (f g : (Fin (n + 1) → Fin d) → F)
    (left right : Fin n → Fin d) :
    nonplanarCrossGramKernel f g (Fin.append left right) =
      ∑ z : Fin d,
        f (Fin.snoc left z) * g (Fin.snoc right z) := by
  simp only [nonplanarCrossGramKernel, gramLeftIndex_append_snoc,
    gramRightIndex_append_snoc]

/-- The Gram kernel itself is an actual nonplanar function. -/
theorem NonplanarRealizable.gramKernel
    (L : WeightedLanguage F d)
    {f : (Fin (n + 1) → Fin d) → F}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarRealizable L (n + n) (nonplanarGramKernel f) := by
  have hleft : NonplanarRealizable L (n + n + 1)
      (fun rows => f (rows ∘ gramLeftIndex n)) :=
    hf.reindex (gramLeftIndex n)
  have hright : NonplanarRealizable L (n + n + 1)
      (fun rows => f (rows ∘ gramRightIndex n)) :=
    hf.reindex (gramRightIndex n)
  exact (hleft.mul hright).sumLast

/-- Reindex, parallel-place, and sum the shared colour of two
independently realized row functions. -/
theorem NonplanarRealizable.cross_gram_kernel
    (L : WeightedLanguage F d)
    {f g : (Fin (n + 1) → Fin d) → F}
    (hf : NonplanarRealizable L (n + 1) f)
    (hg : NonplanarRealizable L (n + 1) g) :
    NonplanarRealizable L (n + n)
      (nonplanarCrossGramKernel f g) := by
  have hleft : NonplanarRealizable L (n + n + 1)
      (fun rows => f (rows ∘ gramLeftIndex n)) :=
    hf.reindex (gramLeftIndex n)
  have hright : NonplanarRealizable L (n + n + 1)
      (fun rows => g (rows ∘ gramRightIndex n)) :=
    hg.reindex (gramRightIndex n)
  exact (hleft.mul hright).sumLast

/-- The first Gram kernel of the finite-type proof is actual:
the second factor is the penultimate Hadamard power. -/
theorem NonplanarRealizable.phase_gram_kernel
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarRealizable L (n + n)
      (nonplanarCrossGramKernel f
        (fun x => f x ^ (rootExponentOfPresentation P - 1))) := by
  exact hf.cross_gram_kernel L
    (hf.pointwisePow L (rootExponentOfPresentation P - 1))

/-- The fixed support power of a realizable function gives a second,
nonnegative-count Gram kernel without assuming conjugation is actual. -/
theorem NonplanarRealizable.support_gram_kernel
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarRealizable L (n + n)
      (nonplanarGramKernel
        (fun x => f x ^ rootExponentOfPresentation P)) := by
  exact (hf.pointwisePow L (rootExponentOfPresentation P)).gramKernel L

/-- Colours on which a specified row of a function is supported. -/
noncomputable def nonplanarRowSupport
    (f : (Fin (n + 1) → Fin d) → F)
    (row : Fin n → Fin d) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun colour => f (Fin.snoc row colour) ≠ 0)

/-- Number of colours shared by the supports of two rows. -/
noncomputable def nonplanarRowOverlap
    (f : (Fin (n + 1) → Fin d) → F)
    (left right : Fin n → Fin d) : ℕ :=
  (nonplanarRowSupport f left ∩
    nonplanarRowSupport f right).card

/-- A colour lies in the row support of `f` at a row exactly when `f` is nonzero at the row
    extended by that colour. -/
@[simp] theorem mem_nonplanarRowSupport
    (f : (Fin (n + 1) → Fin d) → F)
    (row : Fin n → Fin d) (colour : Fin d) :
    colour ∈ nonplanarRowSupport f row ↔
      f (Fin.snoc row colour) ≠ 0 := by
  classical
  simp [nonplanarRowSupport]

/-- The support Gram matrix is a common nonzero scalar times an
integer intersection count. -/
theorem NonplanarRealizable.supportGramKernel_append
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (left right : Fin n → Fin d) :
    nonplanarGramKernel
        (fun x => f x ^ rootExponentOfPresentation P)
        (Fin.append left right) =
      (nonplanarRowOverlap f left right : P.K) *
        (f pivot ^ rootExponentOfPresentation P) ^ 2 := by
  classical
  let scalar : P.K := f pivot ^ rootExponentOfPresentation P
  have hpower :=
    (hf.power_eq_scalar_support P L hfinite pivot hpivot).2.2
  have hterm (z : Fin d) :
      f (Fin.snoc left z) ^ rootExponentOfPresentation P *
        f (Fin.snoc right z) ^ rootExponentOfPresentation P =
      if z ∈ nonplanarRowSupport f left ∩
          nonplanarRowSupport f right
      then scalar ^ 2 else 0 := by
    by_cases hleft : f (Fin.snoc left z) = 0 <;>
      by_cases hright : f (Fin.snoc right z) = 0 <;>
      rw [hpower (Fin.snoc left z),
        hpower (Fin.snoc right z)] <;>
      simp [hleft, hright, scalar,
        nonplanarRowSupport, pow_two]
  rw [nonplanarGramKernel_append]
  calc
    (∑ z : Fin d,
        f (Fin.snoc left z) ^ rootExponentOfPresentation P *
          f (Fin.snoc right z) ^ rootExponentOfPresentation P) =
      ∑ z : Fin d,
        if z ∈ nonplanarRowSupport f left ∩
            nonplanarRowSupport f right
        then scalar ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro z _
          exact hterm z
    _ = (nonplanarRowOverlap f left right : P.K) *
        (f pivot ^ rootExponentOfPresentation P) ^ 2 := by
      have hfilter :
          (Finset.univ.filter (fun z : Fin d =>
            z ∈ nonplanarRowSupport f left ∩
              nonplanarRowSupport f right)) =
            nonplanarRowSupport f left ∩
              nonplanarRowSupport f right := by
        ext z
        simp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        hfilter, Finset.sum_const]
      simp only [nsmul_eq_mul, nonplanarRowOverlap, scalar]

/-- If a ratio of nonzero natural-number casts has finite order in a
characteristic-zero field, the two natural numbers are equal. -/
theorem naturalRatio_rootOfUnity_eq
    {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hb : b ≠ 0)
    (hroot : ∃ k : ℕ, 0 < k ∧ ((a : K) / (b : K)) ^ k = 1) :
    a = b := by
  obtain ⟨k, hk, hpow⟩ := hroot
  have hbn : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcast : (a : K) ^ k = (b : K) ^ k := by
    apply (div_eq_one_iff_eq (pow_ne_zero k hbn)).mp
    simpa only [div_pow] using hpow
  have hnat : a ^ k = b ^ k := by exact_mod_cast hcast
  exact Nat.pow_left_injective hk.ne' hnat

/-- A common nonzero scale cancels from the finite-order ratio test
for integer intersection counts. -/
theorem naturalScaledRatio_rootOfUnity_eq
    {K : Type*} [Field K] [CharZero K]
    (scale : K) (hscale : scale ≠ 0)
    {a b : ℕ} (hb : b ≠ 0)
    (hroot : ∃ k : ℕ, 0 < k ∧
      ((scale * (a : K)) / (scale * (b : K))) ^ k = 1) :
    a = b := by
  apply naturalRatio_rootOfUnity_eq (K := K) hb
  obtain ⟨k, hk, hpow⟩ := hroot
  refine ⟨k, hk, ?_⟩
  have hbn : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcancel :
      (scale * (a : K)) / (scale * (b : K)) =
        (a : K) / (b : K) := by
    field_simp
  simpa only [hcancel] using hpow

/-- Finite type at the square external arity makes every positive
support-overlap count of one actual function equal. -/
theorem NonplanarRealizable.positiveSupportOverlaps_equal
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (x y u v : Fin n → Fin d)
    (hxy : 0 < nonplanarRowOverlap f x y)
    (huv : 0 < nonplanarRowOverlap f u v) :
    nonplanarRowOverlap f x y =
      nonplanarRowOverlap f u v := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  let M := rootExponentOfPresentation P
  let scale : P.K := (f pivot ^ M) ^ 2
  have hscale : scale ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero M hpivot)
  let gram := nonplanarGramKernel (fun a => f a ^ M)
  have hgram : NonplanarRealizable L (n + n) gram :=
    hf.support_gram_kernel P L
  have hxyValue : gram (Fin.append x y) =
      (nonplanarRowOverlap f x y : P.K) * scale :=
    hf.supportGramKernel_append P L hfinite pivot hpivot x y
  have huvValue : gram (Fin.append u v) =
      (nonplanarRowOverlap f u v : P.K) * scale :=
    hf.supportGramKernel_append P L hfinite pivot hpivot u v
  have hxyNonzero : gram (Fin.append x y) ≠ 0 := by
    rw [hxyValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hxy.ne') hscale
  have huvNonzero : gram (Fin.append u v) ≠ 0 := by
    rw [huvValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr huv.ne') hscale
  obtain ⟨k, hk, hroot⟩ :=
    NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
      L hfinite hgram hxyNonzero huvNonzero
  apply naturalScaledRatio_rootOfUnity_eq
    (K := P.K) scale hscale huv.ne'
  exact ⟨k, hk, by
    simpa only [hxyValue, huvValue, mul_comm] using hroot⟩

/-- Two nonempty support rows of a finite-type actual function have
either identical or disjoint supports. This is the second Gram-matrix
step in row rigidity. -/
theorem NonplanarRealizable.rowSupports_equal_or_disjoint
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (x y : Fin n → Fin d) :
    nonplanarRowSupport f x = nonplanarRowSupport f y ∨
      Disjoint (nonplanarRowSupport f x)
        (nonplanarRowSupport f y) := by
  classical
  by_cases hdisjoint :
      Disjoint (nonplanarRowSupport f x)
        (nonplanarRowSupport f y)
  · exact Or.inr hdisjoint
  left
  have hcommon :
      (nonplanarRowSupport f x ∩
        nonplanarRowSupport f y).Nonempty := by
    obtain ⟨z, hx, hy⟩ := Finset.not_disjoint_iff.mp hdisjoint
    exact ⟨z, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
  obtain ⟨z, hz⟩ := hcommon
  have hx : f (Fin.snoc x z) ≠ 0 := by
    exact (mem_nonplanarRowSupport f x z).mp
      (Finset.mem_inter.mp hz).1
  let pivot : Fin (n + 1) → Fin d := Fin.snoc x z
  have hxy : 0 < nonplanarRowOverlap f x y := by
    exact Finset.card_pos.mpr ⟨z, hz⟩
  have hxx : 0 < nonplanarRowOverlap f x x := by
    exact Finset.card_pos.mpr
      ⟨z, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hz).1,
          (Finset.mem_inter.mp hz).1⟩⟩
  have hyy : 0 < nonplanarRowOverlap f y y := by
    exact Finset.card_pos.mpr
      ⟨z, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hz).2,
          (Finset.mem_inter.mp hz).2⟩⟩
  have hxyxx := hf.positiveSupportOverlaps_equal P L hfinite
    pivot hx x y x x hxy hxx
  have hxyyy := hf.positiveSupportOverlaps_equal P L hfinite
    pivot hx x y y y hxy hyy
  have hleft :
      nonplanarRowSupport f x ∩ nonplanarRowSupport f y =
        nonplanarRowSupport f x := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    simpa only [nonplanarRowOverlap, Finset.inter_self] using hxyxx.ge
  have hright :
      nonplanarRowSupport f x ∩ nonplanarRowSupport f y =
        nonplanarRowSupport f y := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    simpa only [nonplanarRowOverlap, Finset.inter_self] using hxyyy.ge
  exact hleft.symm.trans hright

/-- A presentation's common root exponent is at least two: it must
annihilate the root of unity `-1` in characteristic zero. -/
theorem rootExponentOfPresentation_two_le
    {d : ℕ} (P : Statement.Presentation d) :
    2 ≤ rootExponentOfPresentation P := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  let M := rootExponentOfPresentation P
  have hpos : 0 < M := rootExponentOfPresentation_pos P
  have hminus : (-1 : P.K) ^ M = 1 :=
    root_pow_rootExponentOfPresentation P (-1)
      ⟨2, by norm_num, by norm_num⟩
  have hne : M ≠ 1 := by
    intro heq
    rw [heq] at hminus
    norm_num at hminus
  omega

/-- The phase Gram diagonal is a nonzero common scalar times the size
of the row support. -/
theorem NonplanarRealizable.phaseGramKernel_diagonal
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (row : Fin n → Fin d) :
    nonplanarCrossGramKernel f
        (fun x => f x ^ (rootExponentOfPresentation P - 1))
        (Fin.append row row) =
      ((nonplanarRowSupport f row).card : P.K) *
        f pivot ^ rootExponentOfPresentation P := by
  classical
  let M := rootExponentOfPresentation P
  have hM : 1 ≤ M := rootExponentOfPresentation_pos P
  have hpower :=
    (hf.power_eq_scalar_support P L hfinite pivot hpivot).2.2
  rw [nonplanarCrossGramKernel_append]
  have hterm (z : Fin d) :
      f (Fin.snoc row z) * f (Fin.snoc row z) ^ (M - 1) =
      if z ∈ nonplanarRowSupport f row then f pivot ^ M else 0 := by
    have hpow :
        f (Fin.snoc row z) * f (Fin.snoc row z) ^ (M - 1) =
          f (Fin.snoc row z) ^ M := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hM]
    rw [hpow, hpower]
    simp [nonplanarRowSupport, M]
  calc
    (∑ z : Fin d,
      f (Fin.snoc row z) * f (Fin.snoc row z) ^ (M - 1)) =
        ∑ z : Fin d,
          if z ∈ nonplanarRowSupport f row then f pivot ^ M else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      exact hterm z
    _ = ((nonplanarRowSupport f row).card : P.K) *
          f pivot ^ M := by
      have hfilter :
          (Finset.univ.filter
            (fun z : Fin d => z ∈ nonplanarRowSupport f row)) =
            nonplanarRowSupport f row := by
        ext z
        simp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        hfilter, Finset.sum_const]
      simp only [nsmul_eq_mul]

/-- Disjoint row supports give a zero phase Gram entry. -/
theorem phaseGramKernel_eq_zero_of_disjoint
    {d n : ℕ} (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (x y : Fin n → Fin d)
    (hdisjoint : Disjoint (nonplanarRowSupport f x)
      (nonplanarRowSupport f y)) :
    nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x y) = 0 := by
  classical
  have hM : 0 < rootExponentOfPresentation P - 1 := by
    have := rootExponentOfPresentation_two_le P
    omega
  rw [nonplanarCrossGramKernel_append]
  apply Finset.sum_eq_zero
  intro z _
  have hcases : f (Fin.snoc x z) = 0 ∨
      f (Fin.snoc y z) = 0 := by
    by_contra h
    push Not at h
    have hx : z ∈ nonplanarRowSupport f x :=
      (mem_nonplanarRowSupport f x z).mpr h.1
    have hy : z ∈ nonplanarRowSupport f y :=
      (mem_nonplanarRowSupport f y z).mpr h.2
    exact (Finset.disjoint_left.mp hdisjoint hx) hy
  rcases hcases with hx | hy
  · simp [hx]
  · simp [hy, hM.ne']

/-- A root-of-unity ratio in a field has equal complex magnitude after
any field embedding. -/
theorem complexNorm_eq_of_rootRatio
    {K : Type*} [Field K]
    (embedding : K →+* ℂ)
    {a b : K} (hb : b ≠ 0)
    (hroot : ∃ k : ℕ, 0 < k ∧ (a / b) ^ k = 1) :
    ‖embedding a‖ = ‖embedding b‖ := by
  obtain ⟨k, hk, hpow⟩ := hroot
  have hbComplex : embedding b ≠ 0 :=
    (map_ne_zero embedding).mpr hb
  have hmapped : (embedding a / embedding b) ^ k = 1 := by
    have h := congrArg embedding hpow
    simpa using h
  have hunit : ‖embedding a / embedding b‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hmapped hk.ne'
  have hquot : ‖embedding a‖ / ‖embedding b‖ = 1 := by
    simpa only [norm_div] using hunit
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hbComplex)).mp hquot

/-- A nonzero phase Gram entry has the same complex magnitude as a
nonzero diagonal entry in its row. This is the finite-frame input to
the equality case of Cauchy–Schwarz. -/
theorem NonplanarRealizable.phaseGramKernel_norm_eq_diagonal
    {d n : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (pivot : Fin (n + 1) → Fin d) (hpivot : f pivot ≠ 0)
    (x y : Fin n → Fin d)
    (hx : (nonplanarRowSupport f x).Nonempty)
    (hxy : nonplanarCrossGramKernel f
      (fun a => f a ^ (rootExponentOfPresentation P - 1))
      (Fin.append x y) ≠ 0) :
    ‖embedding (nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x y))‖ =
      ‖embedding (nonplanarCrossGramKernel f
        (fun a => f a ^ (rootExponentOfPresentation P - 1))
        (Fin.append x x))‖ := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  let phase := nonplanarCrossGramKernel f
    (fun a => f a ^ (rootExponentOfPresentation P - 1))
  have hxxValue : phase (Fin.append x x) =
      ((nonplanarRowSupport f x).card : P.K) *
        f pivot ^ rootExponentOfPresentation P :=
    hf.phaseGramKernel_diagonal P L hfinite pivot hpivot x
  have hxx : phase (Fin.append x x) ≠ 0 := by
    rw [hxxValue]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr hx).ne')
      (pow_ne_zero _ hpivot)
  have hphase : NonplanarRealizable L (n + n) phase :=
    hf.phase_gram_kernel P L
  have hroot :=
    NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
      L hfinite hphase hxy hxx
  exact complexNorm_eq_of_rootRatio embedding hxx hroot

end SymPlGH.Problem
