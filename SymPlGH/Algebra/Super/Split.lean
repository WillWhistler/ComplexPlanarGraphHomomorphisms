module

public import SymPlGH.Algebra.Super.Averaging
public import SymPlGH.Algebra.Super.Frames

/-!
# (S1) The graded commutant splits off

Let `A ⊆ End(ℂ^n)` be graded-simple, `V` its graded commutant (a graded unital `*`-subalgebra,
`gradedCommutantSub`), and `v_i` a homogeneous trace-orthonormal basis of `A`. With the twist
`θ_i(x) = Γ^{|v_i|} x Γ^{|v_i|}`, the averaging map `Avg(x) = ∑_i v_i θ_i(x) v_iᴴ` of the averaging statement lands
in `V` for every `x`, and graded simplicity gives
* `Avg(y) = κ Tr(y) 1` for `y ∈ A`, with `κ = dim A / n²` (`avg_of_mem`);
* `Avg(y w) = Avg(y) w` for `w ∈ V` (`avg_mul_right`).
Hence `∑_j v_j Avg(v_jᴴ x) = κ x` for every `x` (`avg_reconstruct`) and `∑_j v_j w_j = 0` with
`w_j ∈ V` forces `w_j = 0`: multiplication `A ⊗ V → End(ℂ^n)` is bijective, which gives the
dimension formula and the spanning. An element of `V` supercommuting with `V` supercommutes with
every `v_j Avg(v_jᴴ x)`, hence with all matrix units, and is a scalar: `V` is graded-simple
(`graded_split`). No classification is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-! ### Signs and twists -/

/-- The twist `Γ^p x Γ^p`. -/
def twist (par : n → ZMod 2) (p : ZMod 2) (x : Matrix n n ℂ) : Matrix n n ℂ :=
  if p = 0 then x else gradingOp par * x * gradingOp par

/-- Twisting a homogeneous matrix of degree `q` by the parity `p` multiplies it by the sign
    `(-1)^{qp}`. -/
theorem twist_of_isHom {p q : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par q x) :
    twist par p x = sgn (q * p) • x := by
  unfold twist
  rcases zmod2_cases p with rfl | rfl
  · simp [sgn_zero]
  · simp [show (1 : ZMod 2) ≠ 0 by decide, hx.conj]

/-- The parity twist is multiplicative. -/
theorem twist_mul (p : ZMod 2) (x y : Matrix n n ℂ) :
    twist par p (x * y) = twist par p x * twist par p y := by
  unfold twist
  split_ifs
  · rfl
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gradingOp par) (gradingOp par), gradingOp_mul_self, Matrix.one_mul]

/-- The parity twist is additive. -/
theorem twist_add (p : ZMod 2) (x y : Matrix n n ℂ) :
    twist par p (x + y) = twist par p x + twist par p y := by
  unfold twist; split_ifs
  · rfl
  · rw [Matrix.mul_add, Matrix.add_mul]

/-- The parity twist is linear over `ℂ`. -/
theorem twist_smul (p : ZMod 2) (c : ℂ) (x : Matrix n n ℂ) :
    twist par p (c • x) = c • twist par p x := by
  unfold twist; split_ifs
  · rfl
  · rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugation by the grading operator sends a matrix to its even part minus its odd part. -/
theorem gradingOp_conj_eq (x : Matrix n n ℂ) :
    gradingOp par * x * gradingOp par = evenPart par x - oddPart par x := by
  ext a b
  rw [gradingOp_conj_apply, Matrix.sub_apply, evenPart_apply, oddPart_apply]
  rcases zmod2_cases (par a + par b) with h | h <;> rw [h] <;>
    simp [sgn_zero, sgn_one, show (1 : ZMod 2) ≠ 0 by decide]

/-! ### The graded commutant as a graded `*`-subalgebra -/

/-- Supercommutation with a fixed matrix is preserved under addition. -/
theorem Supercommutes.add {z z' y : Matrix n n ℂ} (h : Supercommutes par z y)
    (h' : Supercommutes par z' y) : Supercommutes par (z + z') y := by
  unfold Supercommutes at *
  rw [evenPart_add, oddPart_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, h.1, h'.1]
  · rw [Matrix.add_mul, Matrix.mul_add, h.2.1, h'.2.1]
  · rw [Matrix.add_mul, Matrix.mul_add, h.2.2, h'.2.2, neg_add]

/-- Supercommutation with a fixed matrix is preserved under scalar multiplication. -/
theorem Supercommutes.smul {z y : Matrix n n ℂ} (h : Supercommutes par z y) (c : ℂ) :
    Supercommutes par (c • z) y := by
  unfold Supercommutes at *
  rw [evenPart_smul, oddPart_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, h.1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h.2.1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h.2.2, smul_neg]

/-- If a matrix supercommutes with `y`, so does its even part. -/
theorem Supercommutes.evenPart {z y : Matrix n n ℂ} (h : Supercommutes par z y) :
    Supercommutes par (evenPart par z) y := by
  unfold Supercommutes at *
  rw [(isHom_evenPart (par := par) z).evenPart_eq, (isHom_evenPart (par := par) z).oddPart_eq]
  simp only [ite_true]
  exact ⟨h.1, by simp, by simp⟩

/-- If a matrix supercommutes with `y`, so does its odd part. -/
theorem Supercommutes.oddPart {z y : Matrix n n ℂ} (h : Supercommutes par z y) :
    Supercommutes par (oddPart par z) y := by
  unfold Supercommutes at *
  rw [(isHom_oddPart (par := par) z).evenPart_eq, (isHom_oddPart (par := par) z).oddPart_eq]
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false]
  exact ⟨by simp, h.2.1, h.2.2⟩

section Commutant

variable {S : GradedStarSub par}

/-- The graded commutant is closed under addition. -/
theorem gC_add {z z' : Matrix n n ℂ} (hz : z ∈ gradedCommutant par S.carrier)
    (hz' : z' ∈ gradedCommutant par S.carrier) : z + z' ∈ gradedCommutant par S.carrier :=
  fun y hy => (hz y hy).add (hz' y hy)

/-- The graded commutant is closed under scalar multiplication. -/
theorem gC_smul {z : Matrix n n ℂ} (hz : z ∈ gradedCommutant par S.carrier) (c : ℂ) :
    c • z ∈ gradedCommutant par S.carrier :=
  fun y hy => (hz y hy).smul c

/-- The graded commutant contains the even part of each of its elements. -/
theorem gC_evenPart {z : Matrix n n ℂ} (hz : z ∈ gradedCommutant par S.carrier) :
    evenPart par z ∈ gradedCommutant par S.carrier :=
  fun y hy => (hz y hy).evenPart

/-- The odd part of an element of the graded commutant lies in the graded commutant. -/
theorem gC_oddPart {z : Matrix n n ℂ} (hz : z ∈ gradedCommutant par S.carrier) :
    oddPart par z ∈ gradedCommutant par S.carrier :=
  fun y hy => (hz y hy).oddPart

/-- A homogeneous element `z` of degree `d` of the graded commutant and a homogeneous element `y`
    of degree `q` of the algebra satisfy `z y = (-1)^{dq} y z`. -/
theorem gC_comm {d q : ZMod 2} {z y : Matrix n n ℂ} (hz : IsHom par d z)
    (hzc : z ∈ gradedCommutant par S.carrier) (hy : IsHom par q y) (hyS : y ∈ S.carrier) :
    z * y = sgn (d * q) • (y * z) :=
  (supercommutes_hom_iff hz hy).1 (hzc y hyS)

/-- The product of two homogeneous elements of the graded commutant lies in the graded commutant. -/
theorem gC_mul_hom {d e : ZMod 2} {z z' : Matrix n n ℂ} (hz : IsHom par d z)
    (hz' : IsHom par e z') (hc : z ∈ gradedCommutant par S.carrier)
    (hc' : z' ∈ gradedCommutant par S.carrier) : z * z' ∈ gradedCommutant par S.carrier := by
  refine mem_gradedCommutant_of_hom (hz.mul hz') fun q y hy hyS => ?_
  rw [Matrix.mul_assoc, gC_comm hz' hc' hy hyS, Matrix.mul_smul, ← Matrix.mul_assoc,
    gC_comm hz hc hy hyS, Matrix.smul_mul, smul_smul, add_mul, sgn_add, mul_comm (sgn (e * q)),
    Matrix.mul_assoc]

/-- The graded commutant is closed under multiplication. -/
theorem gC_mul {z z' : Matrix n n ℂ} (hc : z ∈ gradedCommutant par S.carrier)
    (hc' : z' ∈ gradedCommutant par S.carrier) : z * z' ∈ gradedCommutant par S.carrier := by
  have e : z * z' = evenPart par z * evenPart par z' + evenPart par z * oddPart par z' +
      (oddPart par z * evenPart par z' + oddPart par z * oddPart par z') := by
    conv_lhs => rw [← evenPart_add_oddPart (par := par) z, ← evenPart_add_oddPart (par := par) z']
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [e]
  have e0 := isHom_evenPart (par := par) z
  have e1 := isHom_oddPart (par := par) z
  have e0' := isHom_evenPart (par := par) z'
  have e1' := isHom_oddPart (par := par) z'
  exact gC_add (gC_add (gC_mul_hom e0 e0' (gC_evenPart hc) (gC_evenPart hc'))
      (gC_mul_hom e0 e1' (gC_evenPart hc) (gC_oddPart hc')))
    (gC_add (gC_mul_hom e1 e0' (gC_oddPart hc) (gC_evenPart hc'))
      (gC_mul_hom e1 e1' (gC_oddPart hc) (gC_oddPart hc')))

/-- The conjugate transpose of a homogeneous element of the graded commutant lies in the graded
    commutant. -/
theorem gC_star_hom {d : ZMod 2} {z : Matrix n n ℂ} (hz : IsHom par d z)
    (hc : z ∈ gradedCommutant par S.carrier) : zᴴ ∈ gradedCommutant par S.carrier := by
  refine mem_gradedCommutant_of_hom hz.conjTranspose fun q y hy hyS => ?_
  have h := congrArg conjTranspose (gC_comm hz hc hy.conjTranspose (S.star_mem y hyS))
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, star_sgn] at h
  rw [h, smul_smul, sgn_mul_self, one_smul]

/-- The graded commutant is closed under conjugate transpose. -/
theorem gC_star {z : Matrix n n ℂ} (hc : z ∈ gradedCommutant par S.carrier) :
    zᴴ ∈ gradedCommutant par S.carrier := by
  rw [← evenPart_add_oddPart (par := par) z, conjTranspose_add]
  exact gC_add (gC_star_hom (isHom_evenPart z) (gC_evenPart hc))
    (gC_star_hom (isHom_oddPart z) (gC_oddPart hc))

/-- The graded commutant contains the identity. -/
theorem gC_one : (1 : Matrix n n ℂ) ∈ gradedCommutant par S.carrier :=
  mem_gradedCommutant_of_hom isHom_one fun q y _ _ => by simp [sgn_zero]

/-- Conjugation by the grading operator preserves the graded commutant. -/
theorem gC_graded {z : Matrix n n ℂ} (hc : z ∈ gradedCommutant par S.carrier) :
    gradingOp par * z * gradingOp par ∈ gradedCommutant par S.carrier := by
  rw [gradingOp_conj_eq, sub_eq_add_neg, ← neg_one_smul ℂ (oddPart par z)]
  exact gC_add (gC_evenPart hc) (gC_smul (gC_oddPart hc) _)

end Commutant

/-- The graded commutant of a graded `*`-subalgebra, as a graded `*`-subalgebra. -/
def gradedCommutantSub (A : GradedStarSub par) : GradedStarSub par where
  carrier :=
    { carrier := gradedCommutant par A.carrier
      mul_mem' := gC_mul
      one_mem' := gC_one
      add_mem' := gC_add
      zero_mem' := by simpa using gC_smul (S := A) gC_one 0
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]; exact gC_smul gC_one c }
  star_mem := fun _ hz => gC_star hz
  graded_mem := fun _ hz => gC_graded hz

/-! ### The averaging map -/

section Avg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The averaging map `x ↦ ∑_i v_i θ_i(x) v_iᴴ`. -/
def avgL (par : n → ZMod 2) (v : ι → Matrix n n ℂ) (pv : ι → ZMod 2) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun x := ∑ i, v i * twist par (pv i) x * (v i)ᴴ
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [twist_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [twist_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The averaging map sends `x` to the sum over the homogeneous basis of `v_i · twist(x) · v_i*`. -/
theorem avgL_apply (v : ι → Matrix n n ℂ) (pv : ι → ZMod 2) (x : Matrix n n ℂ) :
    avgL par v pv x = ∑ i, v i * twist par (pv i) x * (v i)ᴴ := rfl

variable (A : GradedStarSub par) (v : ι → Matrix n n ℂ) (pv : ι → ZMod 2)
  (hv : ∀ i, v i ∈ A.carrier) (hpv : ∀ i, IsHom par (pv i) (v i))
  (orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0)
  (span : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier)

include hpv in
/-- The twisted average of a homogeneous matrix `x` of degree `q` is the signed sum `∑ i, sgn (q *
    pv i) • (v i * x * (v i)ᴴ)`. -/
theorem avgL_hom {q : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par q x) :
    avgL par v pv x = ∑ i, sgn (q * pv i) • (v i * x * (v i)ᴴ) := by
  rw [avgL_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [twist_of_isHom hx, Matrix.mul_smul, Matrix.smul_mul]

include hpv in
/-- The twisted average preserves homogeneity. -/
theorem avgL_isHom {q : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par q x) :
    IsHom par q (avgL par v pv x) := by
  rw [avgL_hom v pv hpv hx]
  refine IsHom.sum _ _ fun i => IsHom.smul ?_ _
  have := ((hpv i).mul hx).mul (hpv i).conjTranspose
  intro a b h
  rw [this a b h, add_comm (pv i) q, add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide,
    zero_mul, add_zero]

include hv hpv orth span in
/-- The averaging map takes values in the graded commutant. -/
theorem avgL_mem (x : Matrix n n ℂ) : avgL par v pv x ∈ gradedCommutant par A.carrier := by
  have hom : ∀ (q : ZMod 2) (y : Matrix n n ℂ), IsHom par q y →
      avgL par v pv y ∈ gradedCommutant par A.carrier := by
    intro q y hy
    rw [avgL_hom v pv hpv hy]
    exact (averaging par A v pv hv hpv orth span y q hy).1
  rw [← evenPart_add_oddPart (par := par) x, map_add]
  exact gC_add (hom 0 _ (isHom_evenPart x)) (hom 1 _ (isHom_oddPart x))

include hv in
/-- The twisted average maps the algebra into itself. -/
theorem avgL_mem_A {y : Matrix n n ℂ} (hy : y ∈ A.carrier) : avgL par v pv y ∈ A.carrier := by
  rw [avgL_apply]
  refine A.carrier.sum_mem fun i _ => A.carrier.mul_mem (A.carrier.mul_mem (hv i) ?_)
    (A.star_mem _ (hv i))
  unfold twist; split_ifs
  · exact hy
  · exact A.graded_mem y hy

include hpv in
/-- `θ_i(w) v_iᴴ = v_iᴴ w` for `w` in the graded commutant. -/
theorem twist_comm (hv : ∀ i, v i ∈ A.carrier) {w : Matrix n n ℂ}
    (hw : w ∈ gradedCommutant par A.carrier) (i : ι) :
    twist par (pv i) w * (v i)ᴴ = (v i)ᴴ * w := by
  have h0 := gC_comm (isHom_evenPart w) (gC_evenPart hw) (hpv i).conjTranspose
    (A.star_mem _ (hv i))
  have h1 := gC_comm (isHom_oddPart w) (gC_oddPart hw) (hpv i).conjTranspose
    (A.star_mem _ (hv i))
  conv_lhs => rw [← evenPart_add_oddPart (par := par) w]
  conv_rhs => rw [← evenPart_add_oddPart (par := par) w]
  rw [twist_add, twist_of_isHom (isHom_evenPart w), twist_of_isHom (isHom_oddPart w),
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, h0, h1]
  simp [smul_smul, sgn_zero, sgn_mul_self]

include hv hpv in
/-- The averaging map is right linear over the graded commutant. -/
theorem avgL_mul_right (y : Matrix n n ℂ) {w : Matrix n n ℂ}
    (hw : w ∈ gradedCommutant par A.carrier) :
    avgL par v pv (y * w) = avgL par v pv y * w := by
  rw [avgL_apply, avgL_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twist_mul]
  simp only [Matrix.mul_assoc]
  rw [twist_comm A v pv hpv hv hw i]

include hv hpv orth span in
/-- `∑_i v_iᴴ v_i = (dim A / n) 1`. -/
theorem sum_star_mul_self (hA : GradedSimple A) (hn : (Fintype.card n : ℂ) ≠ 0) :
    ∑ i, (v i)ᴴ * v i = ((Fintype.card ι : ℂ) / Fintype.card n) • 1 := by
  have orth' : ∀ i j, (((v i)ᴴ)ᴴ * (v j)ᴴ).trace = if i = j then 1 else 0 := by
    intro i j
    rw [conjTranspose_conjTranspose, trace_mul_comm, orth]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have span' : Submodule.span ℂ (Set.range fun i => (v i)ᴴ) =
      Subalgebra.toSubmodule A.carrier := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact A.star_mem _ (hv i)
    · intro x hx
      rw [expandStar A v hv orth span hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem := (averaging par A (fun i => (v i)ᴴ) pv (fun i => A.star_mem _ (hv i))
    (fun i => (hpv i).conjTranspose) orth' span' 1 0 isHom_one).1
  simp only [zero_mul, sgn_zero, one_smul, Matrix.mul_one, conjTranspose_conjTranspose] at hmem
  obtain ⟨c, hc⟩ := hA _ (A.carrier.sum_mem fun i _ =>
    A.carrier.mul_mem (A.star_mem _ (hv i)) (hv i)) hmem
  rw [hc]
  congr 1
  have tr := congrArg trace hc
  rw [trace_sum, trace_smul, trace_one, smul_eq_mul] at tr
  simp only [orth, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at tr
  rw [tr, mul_div_assoc, div_self hn, mul_one]

include hv hpv orth span in
/-- `Avg(y) = κ Tr(y) 1` on `A`, with `κ = dim A / n²`. -/
theorem avg_of_mem (hA : GradedSimple A) (a0 : n) {y : Matrix n n ℂ} (hy : y ∈ A.carrier) :
    avgL par v pv y =
      ((Fintype.card ι : ℂ) / (Fintype.card n : ℂ) ^ 2 * y.trace) • 1 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a0⟩).ne'
  have hom : ∀ (q : ZMod 2) (y : Matrix n n ℂ), IsHom par q y → y ∈ A.carrier →
      avgL par v pv y =
        ((Fintype.card ι : ℂ) / (Fintype.card n : ℂ) ^ 2 * y.trace) • 1 := by
    intro q y hyq hy
    obtain ⟨c, hc⟩ := hA _ (avgL_mem_A A v pv hv hy) (avgL_mem A v pv hv hpv orth span y)
    rw [hc]
    congr 1
    rcases zmod2_cases q with rfl | rfl
    · have tr := congrArg trace hc
      rw [avgL_hom v pv hpv hyq, trace_sum, trace_smul, trace_one, smul_eq_mul] at tr
      simp only [zero_mul, sgn_zero, one_smul] at tr
      have e : ∑ i, (v i * y * (v i)ᴴ).trace = ((Fintype.card ι : ℂ) / Fintype.card n) * y.trace := by
        have : ∀ i, (v i * y * (v i)ᴴ).trace = ((v i)ᴴ * v i * y).trace := fun i => by
          rw [trace_mul_comm, ← Matrix.mul_assoc]
        simp only [this]
        rw [← trace_sum, ← Finset.sum_mul, sum_star_mul_self A v pv hv hpv orth span hA hn,
          Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
      rw [e] at tr
      have : c = (Fintype.card ι : ℂ) / Fintype.card n * y.trace / Fintype.card n := by
        rw [tr, mul_div_assoc, div_self hn, mul_one]
      rw [this]; ring
    · have hodd := avgL_isHom v pv hpv hyq
      rw [hc] at hodd
      have tr0 : y.trace = 0 := trace_eq_zero_of_odd hyq
      rw [tr0, mul_zero]
      by_contra hc0
      have := hodd a0 a0 (by simp [hc0])
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at this
      exact absurd this (by decide)
  rw [← evenPart_add_oddPart (par := par) y, map_add, trace_add, mul_add, add_smul,
    hom 0 _ (isHom_evenPart y) (evenPart_mem hy), hom 1 _ (isHom_oddPart y) (oddPart_mem hy)]

include hv orth span in
/-- The basis satisfies the completeness relation `∑ i, tr(v i) • (v i)ᴴ = 1`. -/
theorem sum_trace_smul_star : ∑ i, (v i).trace • (v i)ᴴ = 1 := by
  have := expandStar A v hv orth span A.carrier.one_mem
  simp only [Matrix.mul_one] at this
  exact this.symm

include hv hpv orth span in
/-- **Reconstruction**: `∑_j v_j Avg(v_jᴴ x) = κ x`. -/
theorem avg_reconstruct (hA : GradedSimple A) (a0 : n) (x : Matrix n n ℂ) :
    ∑ j, v j * avgL par v pv ((v j)ᴴ * x) =
      ((Fintype.card ι : ℂ) / (Fintype.card n : ℂ) ^ 2) • x := by
  set κ : ℂ := (Fintype.card ι : ℂ) / (Fintype.card n : ℂ) ^ 2 with hκ
  have term : ∀ i j, v j * (v i * twist par (pv i) ((v j)ᴴ * x) * (v i)ᴴ) =
      (sgn (pv i * pv j) • (v j * v i * (v j)ᴴ)) * (twist par (pv i) x * (v i)ᴴ) := by
    intro i j
    rw [twist_mul, twist_of_isHom (hpv j).conjTranspose, mul_comm (pv j)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have inner : ∀ i, ∑ j, sgn (pv i * pv j) • (v j * v i * (v j)ᴴ) = (κ * (v i).trace) • 1 := by
    intro i
    rw [← avg_of_mem A v pv hv hpv orth span hA a0 (hv i), avgL_hom v pv hpv (hpv i)]
  have trw : ∀ i, (v i).trace • twist par (pv i) x = (v i).trace • x := by
    intro i
    unfold twist
    split_ifs with h
    · rfl
    · have h1 : pv i = 1 := (zmod2_cases (pv i)).resolve_left h
      rw [trace_eq_zero_of_odd (h1 ▸ hpv i), zero_smul, zero_smul]
  calc ∑ j, v j * avgL par v pv ((v j)ᴴ * x)
      = ∑ j, ∑ i, v j * (v i * twist par (pv i) ((v j)ᴴ * x) * (v i)ᴴ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [avgL_apply, Finset.mul_sum]
    _ = ∑ i, (∑ j, sgn (pv i * pv j) • (v j * v i * (v j)ᴴ)) *
          (twist par (pv i) x * (v i)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => term i j
    _ = ∑ i, κ • (x * ((v i).trace • (v i)ᴴ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner, Matrix.smul_mul, Matrix.one_mul, ← smul_smul, ← Matrix.smul_mul, trw,
          Matrix.smul_mul, Matrix.mul_smul]
    _ = κ • x := by
        rw [← Finset.smul_sum, ← Matrix.mul_sum, sum_trace_smul_star A v hv orth span,
          Matrix.mul_one]

include hv hpv orth span in
/-- **Independence**: `∑_j v_j w_j = 0` with `w_j` in the graded commutant forces `w_j = 0`. -/
theorem eq_zero_of_sum_mul (hA : GradedSimple A) (a0 : n) (hκ : (Fintype.card ι : ℂ) ≠ 0)
    (w : ι → Matrix n n ℂ) (hw : ∀ j, w j ∈ gradedCommutant par A.carrier)
    (h0 : ∑ j, v j * w j = 0) (γ : ι) : w γ = 0 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a0⟩).ne'
  have := congrArg (avgL par v pv) (congrArg ((v γ)ᴴ * ·) h0)
  simp only [Matrix.mul_zero, map_zero, Matrix.mul_sum, map_sum] at this
  have e : ∀ j, avgL par v pv ((v γ)ᴴ * (v j * w j)) =
      ((Fintype.card ι : ℂ) / (Fintype.card n : ℂ) ^ 2 * (if γ = j then 1 else 0)) • w j := by
    intro j
    rw [← Matrix.mul_assoc, avgL_mul_right A v pv hv hpv _ (hw j),
      avg_of_mem A v pv hv hpv orth span hA a0 (A.carrier.mul_mem (A.star_mem _ (hv γ)) (hv j)),
      orth, Matrix.smul_mul, Matrix.one_mul]
  simp only [e, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at this
  exact (smul_eq_zero.1 this).resolve_left (div_ne_zero hκ (pow_ne_zero _ hn))

end Avg

/-- An element supercommuting with every homogeneous matrix is a scalar. -/
theorem scalar_of_supercommute_all (a0 : n) {d : ZMod 2} {z : Matrix n n ℂ} (hz : IsHom par d z)
    (h : ∀ (q : ZMod 2) (x : Matrix n n ℂ), IsHom par q x → z * x = sgn (d * q) • (x * z)) :
    ∃ c : ℂ, z = c • 1 := by
  let E : n → n → Matrix n n ℂ := fun a b => Matrix.of fun i j => if i = a ∧ j = b then 1 else 0
  have Ehom : ∀ a b, IsHom par (par a + par b) (E a b) := by
    intro a b i j hij
    simp only [E, of_apply] at hij
    split_ifs at hij with hh
    · rw [hh.1, hh.2]
    · exact absurd rfl hij
  have zE : ∀ a b i j, (z * E a b) i j = if j = b then z i a else 0 := by
    intro a b i j
    rw [Matrix.mul_apply]
    by_cases hj : j = b
    · simp [E, hj]
    · simp [E, hj]
  have Ez : ∀ a b i j, (E a b * z) i j = if i = a then z b j else 0 := by
    intro a b i j
    rw [Matrix.mul_apply]
    by_cases hi : i = a
    · simp [E, hi]
    · simp [E, hi]
  have two : ∀ a : n, par a + par a = 0 := fun a => by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have off : ∀ i j, i ≠ j → z i j = 0 := by
    intro i j hij
    have := congrFun (congrFun (h _ _ (Ehom j j)) i) j
    rw [two, mul_zero, sgn_zero, one_smul, zE, Ez] at this
    simpa [hij] using this
  rcases zmod2_cases d with rfl | rfl
  · refine ⟨z a0 a0, ?_⟩
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have := congrFun (congrFun (h _ _ (Ehom a0 i)) a0) i
      rw [zero_mul, sgn_zero, one_smul, zE, Ez] at this
      simp only [ite_true] at this
      rw [this, ite_eq_left rfl, mul_one]
    · rw [off i j hij, ite_eq_right hij, mul_zero]
  · refine ⟨0, ?_⟩
    ext i j
    rw [zero_smul, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_contra hz0
      have := hz i i hz0
      rw [two] at this
      exact absurd this (by decide)
    · exact off i j hij

/-- **(S1)** -/
theorem graded_split : GradedSplitStatement := by
  intro n _ _ par A hA
  classical
  refine ⟨gradedCommutantSub A, rfl, ?_⟩
  by_cases hn : IsEmpty n
  · have sub : Subsingleton (Matrix n n ℂ) := ⟨fun a b => by ext i; exact isEmptyElim i⟩
    refine ⟨fun z _ _ => ⟨0, Subsingleton.elim _ _⟩, ?_, ?_⟩
    · rw [Module.finrank_zero_of_subsingleton (M := A.carrier), zero_mul, Fintype.card_eq_zero,
        zero_pow two_ne_zero]
    · exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
  rw [not_isEmpty_iff] at hn
  obtain ⟨a0⟩ := hn
  -- a homogeneous trace-orthonormal basis of `A`
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule A.carrier)
  have memSpan : ∀ x ∈ A.carrier, x ∈ Submodule.span ℂ (S : Set (Matrix n n ℂ)) := fun x hx => by
    rw [hS]; exact hx
  have sA : ∀ y ∈ (S : Set (Matrix n n ℂ)), y ∈ A.carrier := fun y hy => by
    have := Submodule.subset_span (R := ℂ) hy
    rw [hS] at this; exact this
  obtain ⟨k0, B0, B0orth, B0span, -⟩ := exists_orthonormal_matrices GoodField.top
    (evenPart par '' (S : Set (Matrix n n ℂ))) (S.finite_toSet.image _)
    (fun _ _ _ _ => Subfield.mem_top _)
  obtain ⟨k1, B1, B1orth, B1span, -⟩ := exists_orthonormal_matrices GoodField.top
    (oddPart par '' (S : Set (Matrix n n ℂ))) (S.finite_toSet.image _)
    (fun _ _ _ _ => Subfield.mem_top _)
  have spanP : ∀ (e : ZMod 2) (P : Matrix n n ℂ → Matrix n n ℂ),
      (∀ y ∈ (S : Set (Matrix n n ℂ)), P y ∈ A.carrier) →
      (∀ y, IsHom par e (P y)) →
      ∀ x ∈ Submodule.span ℂ (P '' (S : Set (Matrix n n ℂ))), x ∈ A.carrier ∧ IsHom par e x := by
    intro e P hPA hPe x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨hPA y hy, hPe y⟩
    | zero => exact ⟨A.carrier.zero_mem, isHom_zero e⟩
    | add x y _ _ hx hy => exact ⟨A.carrier.add_mem hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx => exact ⟨A.carrier.smul_mem hx.1 c, hx.2.smul c⟩
  have B0p : ∀ i, B0 i ∈ A.carrier ∧ IsHom par 0 (B0 i) := fun i =>
    spanP 0 (evenPart par) (fun y hy => evenPart_mem (sA y hy)) (fun y => isHom_evenPart y) _
      (B0span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have B1p : ∀ i, B1 i ∈ A.carrier ∧ IsHom par 1 (B1 i) := fun i =>
    spanP 1 (oddPart par) (fun y hy => oddPart_mem (sA y hy)) (fun y => isHom_oddPart y) _
      (B1span ▸ Submodule.subset_span ⟨i, rfl⟩)
  let v : Fin k0 ⊕ Fin k1 → Matrix n n ℂ := Sum.elim B0 B1
  let pv : Fin k0 ⊕ Fin k1 → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have hv : ∀ i, v i ∈ A.carrier := by
    rintro (i | i)
    exacts [(B0p i).1, (B1p i).1]
  have hpv : ∀ i, IsHom par (pv i) (v i) := by
    rintro (i | i)
    exacts [(B0p i).2, (B1p i).2]
  have orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0 := by
    rintro (i | i) (j | j)
    · simp only [v, Sum.elim_inl, B0orth, Sum.inl.injEq]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact trace_eq_zero_of_odd (by simpa using (B0p i).2.conjTranspose.mul (B1p j).2)
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact trace_eq_zero_of_odd (by simpa using (B1p i).2.conjTranspose.mul (B0p j).2)
    · simp only [v, Sum.elim_inr, B1orth, Sum.inr.injEq]
  have span : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv i
    · intro x hx
      have hxs := memSpan x hx
      have e0 : evenPart par x ∈ Submodule.span ℂ (Set.range v) := by
        have : evenPart par x ∈ Submodule.span ℂ (evenPart par '' (S : Set (Matrix n n ℂ))) := by
          clear hx
          induction hxs using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
          | zero => rw [evenPart_zero']; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [evenPart_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [evenPart_smul]; exact Submodule.smul_mem _ c hx
        rw [← B0span] at this
        exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) this
      have e1 : oddPart par x ∈ Submodule.span ℂ (Set.range v) := by
        have : oddPart par x ∈ Submodule.span ℂ (oddPart par '' (S : Set (Matrix n n ℂ))) := by
          clear hx e0
          induction hxs using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
          | zero => rw [oddPart_zero']; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [oddPart_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [oddPart_smul]; exact Submodule.smul_mem _ c hx
        rw [← B1span] at this
        exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩) this
      rw [← evenPart_add_oddPart (par := par) x]
      exact Submodule.add_mem _ e0 e1
  -- the constant `κ = dim A / n²`
  have one_ne : (1 : Matrix n n ℂ) ≠ 0 := fun h => by
    have := congrFun (congrFun h a0) a0; simp at this
  have hι : Nonempty (Fin k0 ⊕ Fin k1) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply one_ne
    rw [← sum_trace_smul_star A v hv orth span, Finset.univ_eq_empty, Finset.sum_empty]
  have hk : (Fintype.card (Fin k0 ⊕ Fin k1) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hn : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a0⟩).ne'
  set κ : ℂ := (Fintype.card (Fin k0 ⊕ Fin k1) : ℂ) / (Fintype.card n : ℂ) ^ 2 with hκdef
  have hκ : κ ≠ 0 := div_ne_zero hk (pow_ne_zero _ hn)
  have recon := avg_reconstruct A v pv hv hpv orth span hA a0
  have decomp : ∀ x : Matrix n n ℂ, x = ∑ j, v j * (κ⁻¹ • avgL par v pv ((v j)ᴴ * x)) := by
    intro x
    simp only [Matrix.mul_smul]
    rw [← Finset.smul_sum, recon, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · -- graded simplicity of the graded commutant
    intro z hzA hzV
    have key : ∀ (d : ZMod 2) (z : Matrix n n ℂ), IsHom par d z →
        z ∈ gradedCommutant par A.carrier →
        z ∈ gradedCommutant par (gradedCommutantSub A).carrier →
        ∀ (q : ZMod 2) (x : Matrix n n ℂ), IsHom par q x → z * x = sgn (d * q) • (x * z) := by
      intro d z hz hzA hzV q x hx
      have hterm : ∀ j, z * (v j * avgL par v pv ((v j)ᴴ * x)) =
          sgn (d * q) • (v j * avgL par v pv ((v j)ᴴ * x) * z) := by
        intro j
        have ha : IsHom par (pv j + q) (avgL par v pv ((v j)ᴴ * x)) :=
          avgL_isHom v pv hpv ((hpv j).conjTranspose.mul hx)
        have haV : avgL par v pv ((v j)ᴴ * x) ∈ (gradedCommutantSub A).carrier :=
          avgL_mem A v pv hv hpv orth span _
        rw [← Matrix.mul_assoc, gC_comm hz hzA (hpv j) (hv j), Matrix.smul_mul, Matrix.mul_assoc,
          gC_comm hz hzV ha haV, Matrix.mul_smul, smul_smul, mul_add, sgn_add, ← mul_assoc,
          sgn_mul_self, one_mul, ← Matrix.mul_assoc]
      have hsum : z * (κ • x) = sgn (d * q) • ((κ • x) * z) := by
        rw [← recon, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => hterm j
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm] at hsum
      exact smul_right_injective (Matrix n n ℂ) hκ hsum
    obtain ⟨c0, hc0⟩ := scalar_of_supercommute_all a0 (isHom_evenPart z)
      (key 0 _ (isHom_evenPart z) (gC_evenPart hzA) (gC_evenPart hzV))
    obtain ⟨c1, hc1⟩ := scalar_of_supercommute_all a0 (isHom_oddPart z)
      (key 1 _ (isHom_oddPart z) (gC_oddPart hzA) (gC_oddPart hzV))
    refine ⟨c0 + c1, ?_⟩
    rw [← evenPart_add_oddPart (par := par) z, hc0, hc1, add_smul]
  · -- the dimension formula
    let Φ : (Fin k0 ⊕ Fin k1 → (gradedCommutantSub A).carrier) →ₗ[ℂ] Matrix n n ℂ :=
      { toFun := fun w => ∑ j, v j * (w j : Matrix n n ℂ)
        map_add' := fun w w' => by
          simp only [Pi.add_apply, Subalgebra.coe_add, Matrix.mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          simp only [Pi.smul_apply, Subalgebra.coe_smul, Matrix.mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
    have inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      funext j
      exact Subtype.ext (eq_zero_of_sum_mul A v pv hv hpv orth span hA a0 hk
        (fun j => (w j : Matrix n n ℂ)) (fun j => (w j).2) hw j)
    have surj : Function.Surjective Φ := by
      intro x
      refine ⟨fun j => ⟨κ⁻¹ • avgL par v pv ((v j)ᴴ * x),
        gC_smul (avgL_mem A v pv hv hpv orth span _) _⟩, ?_⟩
      exact (decomp x).symm
    have e := LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨inj, surj⟩)
    rw [Module.finrank_pi_fintype ℂ, Module.finrank_matrix, Module.finrank_self, mul_one,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at e
    have LI : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrArg (fun M => ((v i)ᴴ * M).trace) hg
      simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, orth, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        trace_zero] at this
      exact this
    have hA' : Module.finrank ℂ A.carrier = Fintype.card (Fin k0 ⊕ Fin k1) := by
      rw [← Subalgebra.finrank_toSubmodule, ← span, finrank_span_eq_card LI]
    rw [hA', e, sq]
  · -- the products span
    refine eq_top_iff.2 fun x _ => ?_
    rw [decomp x]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span
      ⟨v j, hv j, _, gC_smul (avgL_mem A v pv hv hpv orth span _) _, rfl⟩

end SymPlGH.Algebra.Super
