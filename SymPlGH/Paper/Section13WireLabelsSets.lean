module

public import SymPlGH.Paper.WireLabelsAbsoluteValues
public import Mathlib.Order.Partition.Finpartition

/-!
# Theorem 13.6, last sentence: the sets of labels

Let `P_a` be the minimal projections of the commutant of the least realisable expectation of a
wire (`CodeAtoms`), flat in the sense of `CodeAtoms.FlatInput` (this is how the torsion of every
realisable map of the wire to itself enters), with `n` the dimension of the wire and `s` the number
of minimal projections. Then (`CodeAtoms.wire_labels_sets`):

* the `n` colours fall into `n / s` disjoint sets of `s` elements each;
* the minimal projection that fixes `1` is the sum of the averaging projections of these sets;
* every minimal projection has every diagonal entry `1 / s`, every entry at two elements of one set
  of absolute value `1 / s`, and every entry at elements of two different sets zero.

The averaging projection of a nonempty set `S` is `|S|⁻¹ 1_S 1_Sᵀ` (`averagingProjection`).

The argument: the projection `P_0` fixing `1` has diagonal entries `1 / s` and nonzero entries of
absolute value `1 / s`; its row `x` has square sum `P_0(x, x) = 1 / s`, so it has exactly `s` nonzero
entries, and these sum to `1` (since `P_0 1 = 1`); `s` numbers of absolute value `1 / s` with sum `1`
are all `1 / s`. So `P_0` has entries `0` and `1 / s`; from `P_0 = P_0²` the relation `P_0(x, y) ≠ 0`
is transitive, and it is reflexive and symmetric. Its classes have `s` elements and `P_0` is the sum
of their averaging projections. The other minimal projections have the support of `P_0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.deprecated false

namespace SymPlGH.Evaluation.Structural

open Matrix Finset
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The **averaging projection** of a set `S` of colours: `|S|⁻¹ 1_S 1_Sᵀ`, which replaces a
function by its mean on `S` and by zero elsewhere. -/
def averagingProjection (S : Finset ι) : Matrix ι ι ℂ :=
  fun x y => if x ∈ S ∧ y ∈ S then ((S.card : ℂ))⁻¹ else 0

namespace CodeAtoms

variable (C : CodeAtoms ι)

/-- The row of `P_0` at `x` has exactly `s` nonzero entries. -/
theorem card_vacRow (h : C.FlatInput) (x : ι) :
    (univ.filter (fun y => C.P C.vac x y ≠ 0)).card = C.s := by
  have sq : ∑ y, Complex.normSq (C.P C.vac x y) = 1 / C.s := by
    have h1 := C.sum_normSq_row C.vac x
    rw [C.diag_eq h] at h1
    have := congrArg Complex.re h1
    simpa using this
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have nsq : ∀ y, Complex.normSq (C.P C.vac x y) =
      if C.P C.vac x y ≠ 0 then (1 / C.s : ℝ) ^ 2 else 0 := by
    intro y
    split_ifs with hy
    · rw [Complex.normSq_eq_norm_sq, C.norm_eq_of_ne_zero h C.vac hy]
    · push Not at hy; rw [hy, map_zero]
  have : ∑ y, Complex.normSq (C.P C.vac x y) =
      (univ.filter (fun y => C.P C.vac x y ≠ 0)).card * (1 / C.s : ℝ) ^ 2 := by
    simp_rw [nsq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [sq] at this
  have e : ((univ.filter (fun y => C.P C.vac x y ≠ 0)).card : ℝ) = C.s := by
    field_simp at this
    linarith
  exact_mod_cast e

/-- The entries of the projection fixing `1` are `0` or `1 / s`. -/
theorem vac_entry (h : C.FlatInput) (x y : ι) :
    C.P C.vac x y = 0 ∨ C.P C.vac x y = 1 / C.s := by
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have cardS : ((univ.filter (fun y => C.P C.vac x y ≠ 0)).card : ℝ) = C.s := by
    exact_mod_cast C.card_vacRow h x
  -- the row sums to one
  have rsum : ∑ y, (C.P C.vac x y).re = 1 := by
    have u := congrFun C.unit x
    simp only [mulVec, dotProduct, mul_one] at u
    have := congrArg Complex.re u
    rwa [Complex.re_sum, Complex.one_re] at this
  have nsum : ∑ y, ‖C.P C.vac x y‖ = 1 := by
    have e : ∀ y, ‖C.P C.vac x y‖ = if C.P C.vac x y ≠ 0 then 1 / (C.s : ℝ) else 0 := by
      intro y
      split_ifs with hy
      · exact C.norm_eq_of_ne_zero h C.vac hy
      · push Not at hy; rw [hy, norm_zero]
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cardS]
    field_simp
  have zero : ∑ y, (‖C.P C.vac x y‖ - (C.P C.vac x y).re) = 0 := by
    rw [Finset.sum_sub_distrib, nsum, rsum, sub_self]
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    sub_nonneg.mpr (Complex.re_le_norm (C.P C.vac x y))).mp zero y (mem_univ y)
  have hre : (C.P C.vac x y).re = ‖C.P C.vac x y‖ := by linarith
  have nonneg : 0 ≤ C.P C.vac x y := Complex.re_eq_norm.mp hre
  by_cases hy : C.P C.vac x y = 0
  · exact Or.inl hy
  · right
    have hn := C.norm_eq_of_ne_zero h C.vac hy
    have him : (C.P C.vac x y).im = 0 := ((Complex.nonneg_iff.mp nonneg).2).symm
    apply Complex.ext
    · rw [hre, hn]; simp
    · rw [him]; simp

/-- The relation `P_0(x, y) ≠ 0` of the projection fixing `1` is an equivalence relation. -/
def vacRel (h : C.FlatInput) : Setoid ι where
  r x y := C.P C.vac x y ≠ 0
  iseqv := by
    have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
    refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · rw [C.diag_eq h]; simp [C.s_pos.ne']
    · have e : C.P C.vac y x = star (C.P C.vac x y) := by
        have := congrFun (congrFun (C.herm C.vac) y) x
        rw [conjTranspose_apply] at this
        exact this.symm
      rw [e]; exact fun h0 => hxy (star_eq_zero.mp h0)
    · intro hxz
      have hsum : C.P C.vac x z = ∑ w, C.P C.vac x w * C.P C.vac w z := by
        rw [← Matrix.mul_apply, C.idem]
      have term : ∀ w, C.P C.vac x w * C.P C.vac w z = 0 ∨
          C.P C.vac x w * C.P C.vac w z = (1 / C.s) * (1 / C.s) := by
        intro w
        rcases C.vac_entry h x w with a | a <;> rcases C.vac_entry h w z with b | b <;>
          simp [a, b]
      have hy : C.P C.vac x y * C.P C.vac y z = (1 / C.s) * (1 / C.s) := by
        rcases term y with t | t
        · exact absurd t (mul_ne_zero hxy hyz)
        · exact t
      have val : ((1 / (C.s : ℂ)) * (1 / C.s)).re = (1 / (C.s : ℝ)) * (1 / C.s) := by
        rw [show (1 / (C.s : ℂ)) * (1 / C.s) = (((1 / (C.s : ℝ)) * (1 / C.s) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      have pos : 0 < (∑ w, C.P C.vac x w * C.P C.vac w z).re := by
        rw [Complex.re_sum]
        have nn : ∀ w ∈ (univ : Finset ι), 0 ≤ (C.P C.vac x w * C.P C.vac w z).re := by
          intro w _
          rcases term w with t | t <;> rw [t]
          · simp
          · rw [val]; positivity
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum nn (mem_univ y))
        rw [hy, val]
        positivity
      rw [← hsum, hxz] at pos
      simp at pos

open Classical in
/-- **Theorem 13.6, last sentence**: under the flat inputs (the torsion of every realisable map of
the wire to itself), with `n` the dimension of the wire and `s` the number of the minimal projections
`P_a` of the commutant, the `n` colours fall into `n / s` disjoint sets of `s` elements each (the
parts of a partition of the colours) such that the minimal projection `P_vac` that fixes `1` is the
sum of the averaging projections of these sets, and every minimal projection has every diagonal
entry equal to `1 / s`, every entry at two elements of one set of absolute value `1 / s`, and every
entry at elements of two different sets equal to zero. The number of sets is also the rank of each
minimal projection. -/
theorem wire_labels_sets (h : C.FlatInput) :
    ∃ Q : Finpartition (univ : Finset ι),
      Q.parts.card = Fintype.card ι / C.s ∧ Q.parts.card = C.d ∧
      (∀ T ∈ Q.parts, T.card = C.s) ∧
      C.P C.vac = ∑ T ∈ Q.parts, averagingProjection T ∧
      (∀ a x, C.P a x x = 1 / C.s) ∧
      (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖C.P a x y‖ = 1 / C.s) ∧
      (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T', C.P a x y = 0) := by
  let r := C.vacRel h
  let Q : Finpartition (univ : Finset ι) := Finpartition.ofSetoid r
  have memPart : ∀ x y, y ∈ Q.part x ↔ C.P C.vac x y ≠ 0 := fun x y =>
    Finpartition.mem_part_ofSetoid_iff_rel
  have partEq : ∀ x, Q.part x = univ.filter (fun y => C.P C.vac x y ≠ 0) := by
    intro x; ext y; rw [memPart, mem_filter]; simp
  have partOf : ∀ T ∈ Q.parts, ∀ x ∈ T, Q.part x = T := fun T hT x hx => Q.part_eq_of_mem hT hx
  have cardT : ∀ T ∈ Q.parts, T.card = C.s := by
    intro T hT
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hT
    rw [← partOf T hT x hx, partEq]
    convert C.card_vacRow h x
  have total : Q.parts.card * C.s = Fintype.card ι := by
    have := Q.sum_card_parts
    rw [Finset.sum_congr rfl cardT, Finset.sum_const, smul_eq_mul, card_univ] at this
    exact this
  have hs : 0 < C.s := C.s_pos
  have relIff : ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y, y ∈ T ↔ C.P C.vac x y ≠ 0 := by
    intro T hT x hx y
    rw [← memPart, partOf T hT x hx]
  refine ⟨Q, ?_, ?_, cardT, ?_, fun a x => C.diag_eq h a x, ?_, ?_⟩
  · rw [← total, Nat.mul_div_cancel _ hs]
  · have := C.dim
    rw [← total] at this
    have e : Fintype.card C.A = C.s := rfl
    rw [e, mul_comm] at this
    exact (Nat.eq_of_mul_eq_mul_right hs this).symm
  · ext x y
    rw [Matrix.sum_apply]
    have hx : Q.part x ∈ Q.parts := Q.part_mem.mpr (mem_univ x)
    rw [Finset.sum_eq_single (Q.part x)]
    · simp only [averagingProjection, cardT _ hx]
      have hxx : x ∈ Q.part x := Q.mem_part (mem_univ x)
      by_cases hy : C.P C.vac x y ≠ 0
      · rw [if_pos (⟨hxx, (memPart x y).mpr hy⟩ : x ∈ Q.part x ∧ y ∈ Q.part x)]
        rcases C.vac_entry h x y with e | e
        · exact absurd e hy
        · rw [e, one_div]
      · rw [if_neg (fun hh : x ∈ Q.part x ∧ y ∈ Q.part x => hy ((memPart x y).mp hh.2))]
        push Not at hy; exact hy
    · intro T hT hne
      simp only [averagingProjection]
      refine if_neg ?_
      rintro ⟨hxT, _⟩
      exact hne (partOf T hT x hxT).symm
    · intro hn; exact absurd hx hn
  · intro a T hT x hx y hy
    have hv : C.P C.vac x y ≠ 0 := (relIff T hT x hx y).mp hy
    exact C.norm_eq_of_ne_zero h a ((C.ne_zero_iff_vac_ne_zero h a x y).mpr hv)
  · intro a T hT T' hT' hne x hx y hy
    by_contra hxy
    have hv : C.P C.vac x y ≠ 0 := (C.ne_zero_iff_vac_ne_zero h a x y).mp hxy
    have : y ∈ T := (relIff T hT x hx y).mpr hv
    exact hne (Q.eq_of_mem_parts hT hT' this hy)

end CodeAtoms

end SymPlGH.Evaluation.Structural
