module

public import SymPlGH.Algebra.Super.Factorization

/-!
# The algebras of sets of factors of a graded factorization

See Section 15.

For a graded factorization and a set `T` of factors:
* the algebra `alg T` is a graded `*`-subalgebra (`algSub T`); it is the set of fixed points of
  `expect T` (`mem_alg_iff`);
* for disjoint `T`, `T'` the algebras supercommute (`mem_gC_alg`), `expect T` acts on `alg T'` by the
  normalised trace (`expect_of_disjoint`), the normalised trace multiplies
  (`ntr_mul_of_disjoint`), and `alg (T ∪ T')` is spanned by the products (`mem_span_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-! ### Parts and supercommutation -/

/-- The decomposition of a matrix into an even and an odd summand is unique. -/
theorem isHom_unique {a0 a1 b0 b1 : Matrix n n ℂ} (ha0 : IsHom par 0 a0) (ha1 : IsHom par 1 a1)
    (hb0 : IsHom par 0 b0) (hb1 : IsHom par 1 b1) (h : a0 + a1 = b0 + b1) : a0 = b0 ∧ a1 = b1 := by
  have e0 := congrArg (evenPart par) h
  have e1 := congrArg (oddPart par) h
  rw [evenPart_add, evenPart_add, ha0.evenPart_eq, ha1.evenPart_eq, hb0.evenPart_eq,
    hb1.evenPart_eq] at e0
  rw [oddPart_add, oddPart_add, ha0.oddPart_eq, ha1.oddPart_eq, hb0.oddPart_eq,
    hb1.oddPart_eq] at e1
  simp only [ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false, add_zero, zero_add] at e0 e1
  exact ⟨e0, e1⟩

/-- Supercommutation by homogeneous parts. -/
theorem supercommutes_iff_parts (z y : Matrix n n ℂ) : Supercommutes par z y ↔
    (evenPart par z * evenPart par y = evenPart par y * evenPart par z ∧
      evenPart par z * oddPart par y = oddPart par y * evenPart par z) ∧
    oddPart par z * evenPart par y = evenPart par y * oddPart par z ∧
    oddPart par z * oddPart par y = -(oddPart par y * oddPart par z) := by
  unfold Supercommutes
  have hz0 := isHom_evenPart (par := par) z
  have hy0 := isHom_evenPart (par := par) y
  have hy1 := isHom_oddPart (par := par) y
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    conv at h0 => rw [← evenPart_add_oddPart (par := par) y, Matrix.mul_add, Matrix.add_mul]
    have a1 : IsHom par 0 (evenPart par z * evenPart par y) := by simpa using hz0.mul hy0
    have a2 : IsHom par 1 (evenPart par z * oddPart par y) := by simpa using hz0.mul hy1
    have a3 : IsHom par 0 (evenPart par y * evenPart par z) := by simpa using hy0.mul hz0
    have a4 : IsHom par 1 (oddPart par y * evenPart par z) := by simpa using hy1.mul hz0
    exact isHom_unique a1 a2 a3 a4 h0
  · rintro ⟨⟨h0, h0'⟩, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    conv_lhs => rw [← evenPart_add_oddPart (par := par) y]
    conv_rhs => rw [← evenPart_add_oddPart (par := par) y]
    rw [Matrix.mul_add, Matrix.add_mul, h0, h0']

/-- Supercommutation is symmetric. -/
theorem supercommutes_symm {z y : Matrix n n ℂ} (h : Supercommutes par z y) :
    Supercommutes par y z := by
  rw [supercommutes_iff_parts] at h ⊢
  obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := h
  refine ⟨⟨h0.symm, h1.symm⟩, h0'.symm, ?_⟩
  rw [h2, neg_neg]

namespace Factorization

variable (F : Factorization par) [Nonempty n]

/-- A matrix lies in the algebra of a set of factors exactly when the expectation onto it fixes the
    matrix. -/
theorem mem_alg_iff (T : Finset (Fin F.m)) (x : Matrix n n ℂ) :
    x ∈ F.alg T ↔ F.expect T x = x :=
  ⟨fun h => F.expect_fix T h, fun h => h ▸ F.expect_mem T x⟩

/-- The even part of an element of a factor-set algebra lies in that algebra. -/
theorem evenPart_mem_alg (T : Finset (Fin F.m)) {x : Matrix n n ℂ} (hx : x ∈ F.alg T) :
    evenPart par x ∈ F.alg T := by
  have hx' := F.expect_fix T hx
  have e := hx'
  rw [← evenPart_add_oddPart (par := par) x, map_add] at e
  have := isHom_unique (F.expect_isHom T (isHom_evenPart x)) (F.expect_isHom T (isHom_oddPart x))
    (isHom_evenPart x) (isHom_oddPart x) e
  rw [← this.1]
  exact F.expect_mem T _

/-- The odd part of an element of a factor-set algebra lies in that algebra. -/
theorem oddPart_mem_alg (T : Finset (Fin F.m)) {x : Matrix n n ℂ} (hx : x ∈ F.alg T) :
    oddPart par x ∈ F.alg T := by
  have hx' := F.expect_fix T hx
  have e := hx'
  rw [← evenPart_add_oddPart (par := par) x, map_add] at e
  have := isHom_unique (F.expect_isHom T (isHom_evenPart x)) (F.expect_isHom T (isHom_oddPart x))
    (isHom_evenPart x) (isHom_oddPart x) e
  rw [← this.2]
  exact F.expect_mem T _

/-- The algebra of a set of factors, as a graded `*`-subalgebra. -/
def algSub (T : Finset (Fin F.m)) : GradedStarSub par where
  carrier := F.alg T
  star_mem x hx := by
    rw [mem_alg_iff] at hx ⊢
    rw [← F.expect_conjTranspose, hx]
  graded_mem x hx := by
    rw [gradingOp_conj_eq]
    exact (F.alg T).sub_mem (F.evenPart_mem_alg T hx) (F.oddPart_mem_alg T hx)

/-- **Disjoint sets of factors supercommute.** -/
theorem mem_gC_alg {T T' : Finset (Fin F.m)} (hd : Disjoint T T') {b : Matrix n n ℂ}
    (hb : b ∈ F.alg T') : b ∈ gradedCommutant par (F.alg T) := by
  have hle : F.alg T' ≤ (gradedCommutantSub (F.algSub T)).carrier := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    intro y hy
    have hiT : i ∉ T := fun h => Finset.disjoint_left.1 hd h hi
    exact supercommutes_symm (F.alg_le_gC hiT hy x hx)
  exact hle hb

/-- Homogeneous elements of the algebras of disjoint factor sets graded-commute. -/
theorem comm_of_disjoint {T T' : Finset (Fin F.m)} (hd : Disjoint T T') {p q : ZMod 2}
    {a b : Matrix n n ℂ} (ha : a ∈ F.alg T) (hb : b ∈ F.alg T') (hpa : IsHom par p a)
    (hqb : IsHom par q b) : b * a = sgn (q * p) • (a * b) :=
  gC_comm (S := F.algSub T) hqb (F.mem_gC_alg hd hb) hpa ha

/-- On the algebra of a disjoint set of factors the expectation is the normalised trace. -/
theorem expect_of_disjoint {T T' : Finset (Fin F.m)} (hd : Disjoint T T') {b : Matrix n n ℂ}
    (hb : b ∈ F.alg T') : F.expect T b = ntr b • 1 := by
  have e : F.expect T b = F.expect ∅ b := by
    rw [← F.expect_fix T' hb, ← LinearMap.comp_apply, F.expect_expect,
      Finset.disjoint_iff_inter_eq_empty.1 hd, F.expect_fix T' hb]
  have hm := F.expect_mem ∅ b
  have hbot : F.alg ∅ = ⊥ := by simp [alg]
  rw [hbot, Algebra.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm
  rw [e, ← hc, Algebra.algebraMap_eq_smul_one]
  congr 1
  have h := F.trace_expect ∅ b
  rw [← hc, Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, smul_eq_mul] at h
  rw [ntr, ← h, mul_div_assoc, div_self (HomBasis.card_ne_zero' (Classical.arbitrary n)), mul_one]

/-- **The normalised trace multiplies over disjoint sets of factors.** -/
theorem ntr_mul_of_disjoint {T T' : Finset (Fin F.m)} (hd : Disjoint T T') {a b : Matrix n n ℂ}
    (ha : a ∈ F.alg T) (hb : b ∈ F.alg T') : ntr (a * b) = ntr a * ntr b := by
  have h := F.trace_expect T (a * b)
  rw [F.expect_mul_left T ha, F.expect_of_disjoint hd hb, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, smul_eq_mul] at h
  rw [ntr, ← h, ntr, ntr]
  ring

/-- **The algebra of a disjoint union is spanned by the products.** -/
theorem mem_span_mul {T T' : Finset (Fin F.m)} (hd : Disjoint T T') {x : Matrix n n ℂ}
    (hx : x ∈ F.alg (T ∪ T')) :
    x ∈ Submodule.span ℂ {z | ∃ a ∈ F.alg T, ∃ b ∈ F.alg T', z = a * b} := by
  let V := Submodule.span ℂ {z | ∃ a ∈ F.alg T, ∃ b ∈ F.alg T', z = a * b}
  have mulV : ∀ z ∈ V, ∀ z' ∈ V, z * z' ∈ V := by
    have key : ∀ a ∈ F.alg T, ∀ b ∈ F.alg T', ∀ a' ∈ F.alg T, ∀ b' ∈ F.alg T',
        a * b * (a' * b') ∈ V := by
      intro a ha b hb a' ha' b' hb'
      have hsplit : b * a' = evenPart par b * evenPart par a' + evenPart par b * oddPart par a' +
          (oddPart par b * evenPart par a' + oddPart par b * oddPart par a') := by
        conv_lhs => rw [← evenPart_add_oddPart (par := par) b,
          ← evenPart_add_oddPart (par := par) a']
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      have term : ∀ (p q : ZMod 2) (u v : Matrix n n ℂ), u ∈ F.alg T' → v ∈ F.alg T →
          IsHom par q u → IsHom par p v → a * (u * v) * b' ∈ V := by
        intro p q u v hu hv hqu hpv
        rw [F.comm_of_disjoint hd hv hu hpv hqu, Matrix.mul_smul, Matrix.smul_mul]
        refine V.smul_mem _ (Submodule.subset_span ⟨a * v, (F.alg T).mul_mem ha hv, u * b',
          (F.alg T').mul_mem hu hb', ?_⟩)
        simp only [Matrix.mul_assoc]
      have e : a * b * (a' * b') = a * (b * a') * b' := by simp only [Matrix.mul_assoc]
      rw [e, hsplit]
      simp only [Matrix.mul_add, Matrix.add_mul]
      have eb := F.evenPart_mem_alg T' hb
      have ob := F.oddPart_mem_alg T' hb
      have ea := F.evenPart_mem_alg T ha'
      have oa := F.oddPart_mem_alg T ha'
      exact V.add_mem (V.add_mem
          (term 0 0 _ _ eb ea (isHom_evenPart b) (isHom_evenPart a'))
          (term 1 0 _ _ eb oa (isHom_evenPart b) (isHom_oddPart a')))
        (V.add_mem (term 0 1 _ _ ob ea (isHom_oddPart b) (isHom_evenPart a'))
          (term 1 1 _ _ ob oa (isHom_oddPart b) (isHom_oddPart a')))
    intro z hz z' hz'
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      induction hz' using Submodule.span_induction with
      | mem z' hz' =>
        obtain ⟨a', ha', b', hb', rfl⟩ := hz'
        exact key a ha b hb a' ha' b' hb'
      | zero => rw [Matrix.mul_zero]; exact V.zero_mem
      | add x y _ _ hx hy => rw [Matrix.mul_add]; exact V.add_mem hx hy
      | smul c x _ hx => rw [Matrix.mul_smul]; exact V.smul_mem c hx
    | zero => rw [Matrix.zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [Matrix.add_mul]; exact V.add_mem hx hy
    | smul c x _ hx => rw [Matrix.smul_mul]; exact V.smul_mem c hx
  let VS : Subalgebra ℂ (Matrix n n ℂ) :=
    { carrier := V
      mul_mem' := fun hz hz' => mulV _ hz _ hz'
      add_mem' := fun hz hz' => V.add_mem hz hz'
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        refine V.smul_mem c (Submodule.subset_span ⟨1, (F.alg T).one_mem, 1, (F.alg T').one_mem, ?_⟩)
        rw [Matrix.mul_one] }
  have hle : F.alg (T ∪ T') ≤ VS := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hz
    rcases Finset.mem_union.1 hi with h | h
    · exact Submodule.subset_span ⟨z, F.factor_le_alg h hz, 1, (F.alg T').one_mem, by
        rw [Matrix.mul_one]⟩
    · exact Submodule.subset_span ⟨1, (F.alg T).one_mem, z, F.factor_le_alg h hz, by
        rw [Matrix.one_mul]⟩
  exact hle hx

end Factorization

end SymPlGH.Algebra.Super
