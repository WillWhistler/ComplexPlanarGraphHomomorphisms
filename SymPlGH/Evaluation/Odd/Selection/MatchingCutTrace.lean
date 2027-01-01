module

public import SymPlGH.Evaluation.Odd.Selection.CutRepresentation

/-!
# The traces of a representation of a matching cut (Lemma 15.17)

Lemma 15.17 (the representation on the wire with standard traces), Lemma 15.17 (one common unit component),
Lemma 15.17 (the loops, central elements of the nonzero grades).

For a matching cut `A` with Parseval frames `b_g` of its grades:

* `frameAvg`: the frame average `E(x) = ∑_g ∑_k b_gkᴴ x b_gk`; it commutes with every graded element
  (`frameAvg_mul_comm`, from `E_g(x) c = c E_(g+h)(x)`) and keeps every grade (`frameAvg_mem`);
* `sum_parseval_mul_adj`: `∑_k b_k b_kᴴ = s 1`, the frame operator of the adjoint frame;
* `trace_map_frameAvg`: for a map `T` multiplicative on the grades, `tr T(E x) = |G| s tr T(x)`;
* `card_mul_trace_map_of_factor`: if central elements of the vacuum are scalars, then `|ι| tr T(x) = |n| tr x` on the
  vacuum, and on a nonzero grade as soon as `T` is traceless on the central elements of that grade (the loops);
  `card_mul_trace_map_of_orth`: the loops are traceless when `T` carries the grades into pairwise orthogonal grades;
* `CutRepresentation.ofOrthGrades`: such a map, `*`-preserving, is a cut representation with scale `|n| / |ι|`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The index type of the chosen Parseval frame of a grade. -/
def parsevalIdx (g : A.G) : Type := Classical.choose (A.gram g)

/-- `A.parsevalIdx g` is finite. -/
instance parsevalIdxFintype (g : A.G) : Fintype (A.parsevalIdx g) :=
  Classical.choose (Classical.choose_spec (A.gram g))

/-- The chosen Parseval frame of a grade. -/
def parseval (g : A.G) : A.parsevalIdx g → Matrix A.ι A.ι ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (A.gram g)))

/-- Each Parseval frame element of grade `g` has grade `g`. -/
theorem parseval_mem (g : A.G) (k : A.parsevalIdx g) : A.parseval g k ∈ A.part g :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.gram g)))).1 k

/-- Every element of grade `g` is expanded in the Parseval frame by its trace pairings. -/
theorem parseval_expand (g : A.G) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    x = ∑ k, ((A.parseval g k)ᴴ * x).trace • A.parseval g k :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.gram g)))).2.1 x hx

/-- The Parseval frame of each grade satisfies `∑ Pᴴ P = c · 1` with the Gram scalar `c`. -/
theorem parseval_sum (g : A.G) :
    ∑ k, (A.parseval g k)ᴴ * A.parseval g k = (A.gramScalar : ℂ) • (1 : Matrix A.ι A.ι ℂ) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (A.gram g)))).2.2

variable {A}

/-- An element of grade `g` has grade `h` whenever `g = h`. -/
theorem mem_part_of_eq {g h : A.G} (e : g = h) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) : x ∈ A.part h :=
  e ▸ hx

/-- The expansion in a frame, adjoint: `∑_k conj tr(b_kᴴ y) b_kᴴ = yᴴ`. -/
theorem parseval_expand_adj (g : A.G) {y : Matrix A.ι A.ι ℂ} (hy : y ∈ A.part g) :
    ∑ k, (star ((A.parseval g k)ᴴ * y).trace) • (A.parseval g k)ᴴ = yᴴ := by
  conv_rhs => rw [A.parseval_expand g hy]
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul]

/-- **The frame operator of the adjoint frame**: `∑_k b_k b_kᴴ = s 1`. -/
theorem sum_parseval_mul_adj (g : A.G) :
    ∑ k, A.parseval g k * (A.parseval g k)ᴴ = (A.gramScalar : ℂ) • (1 : Matrix A.ι A.ι ℂ) := by
  rw [← A.parseval_sum (-g)]
  have e1 : ∀ j, (A.parseval (-g) j)ᴴ =
      ∑ k, ((A.parseval g k)ᴴ * (A.parseval (-g) j)ᴴ).trace • A.parseval g k := fun j =>
    A.parseval_expand g (mem_part_of_eq (neg_neg g) (A.star_mem (A.parseval_mem (-g) j)))
  have e2 : ∀ k, ∑ j, ((A.parseval (-g) j)ᴴ * (A.parseval g k)ᴴ).trace • A.parseval (-g) j =
      (A.parseval g k)ᴴ := fun k =>
    (A.parseval_expand (-g) (A.star_mem (A.parseval_mem g k))).symm
  calc ∑ k, A.parseval g k * (A.parseval g k)ᴴ
      = ∑ k, A.parseval g k * ∑ j, ((A.parseval (-g) j)ᴴ * (A.parseval g k)ᴴ).trace • A.parseval (-g) j := by
        simp only [e2]
    _ = ∑ j, (∑ k, ((A.parseval g k)ᴴ * (A.parseval (-g) j)ᴴ).trace • A.parseval g k) * A.parseval (-g) j := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_comm]
    _ = ∑ j, (A.parseval (-g) j)ᴴ * A.parseval (-g) j := by simp only [← e1]

/-- The average over the frame of one grade, `E_g(x) = ∑_k b_kᴴ x b_k`. -/
def frameAvgAt (g : A.G) (x : Matrix A.ι A.ι ℂ) : Matrix A.ι A.ι ℂ := ∑ k, (A.parseval g k)ᴴ * x * A.parseval g k

/-- **The frame average** `E(x) = ∑_g ∑_k b_gkᴴ x b_gk`. -/
def frameAvg (x : Matrix A.ι A.ι ℂ) : Matrix A.ι A.ι ℂ := ∑ g, frameAvgAt g x

/-- A trace pairing of Parseval frame elements with `c` is the conjugate of the pairing with `cᴴ`. -/
theorem trace_parseval_mul_eq (g h : A.G) (k : A.parsevalIdx g) (j : A.parsevalIdx (g + h)) (c : Matrix A.ι A.ι ℂ) :
    ((A.parseval (g + h) j)ᴴ * (A.parseval g k * c)).trace =
      star ((A.parseval g k)ᴴ * (A.parseval (g + h) j * cᴴ)).trace := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- `E_g(x) c = c E_(g+h)(x)` for `c ∈ C_h`. -/
theorem frameAvgAt_mul {h : A.G} {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part h) (g : A.G) (x : Matrix A.ι A.ι ℂ) :
    frameAvgAt g x * c = c * frameAvgAt (g + h) x := by
  have hbc : ∀ k, A.parseval g k * c =
      ∑ j, ((A.parseval (g + h) j)ᴴ * (A.parseval g k * c)).trace • A.parseval (g + h) j := fun k =>
    A.parseval_expand (g + h) (A.mul_mem (A.parseval_mem g k) hc)
  have hadj : ∀ j, ∑ k, ((A.parseval (g + h) j)ᴴ * (A.parseval g k * c)).trace • (A.parseval g k)ᴴ =
      c * (A.parseval (g + h) j)ᴴ := by
    intro j
    have hm : A.parseval (g + h) j * cᴴ ∈ A.part g :=
      mem_part_of_eq (by abel) (A.mul_mem (A.parseval_mem (g + h) j) (A.star_mem hc))
    have e := parseval_expand_adj g hm
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at e
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_parseval_mul_eq]
  unfold frameAvgAt
  calc (∑ k, (A.parseval g k)ᴴ * x * A.parseval g k) * c
      = ∑ k, (A.parseval g k)ᴴ * x * (A.parseval g k * c) := by
        rw [Matrix.sum_mul]; simp only [Matrix.mul_assoc]
    _ = ∑ k, ∑ j, ((A.parseval (g + h) j)ᴴ * (A.parseval g k * c)).trace •
          ((A.parseval g k)ᴴ * x * A.parseval (g + h) j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [hbc k]
        rw [Matrix.mul_sum]; simp only [Matrix.mul_smul]
    _ = ∑ j, (∑ k, ((A.parseval (g + h) j)ᴴ * (A.parseval g k * c)).trace • (A.parseval g k)ᴴ) * x *
          A.parseval (g + h) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sum_mul, Matrix.sum_mul]; simp only [Matrix.smul_mul]
    _ = c * ∑ j, (A.parseval (g + h) j)ᴴ * x * A.parseval (g + h) j := by
        simp only [hadj, Matrix.mul_sum, Matrix.mul_assoc]

/-- **The frame average commutes with every graded element.** -/
theorem frameAvg_mul_comm {h : A.G} {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part h) (x : Matrix A.ι A.ι ℂ) :
    frameAvg x * c = c * frameAvg x := by
  unfold frameAvg
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp only [frameAvgAt_mul hc]
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun g => rfl)

/-- The frame average commutes with every element of `C = ⊕_g C_g`. -/
theorem frameAvg_mul_comm_C {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.C) (x : Matrix A.ι A.ι ℂ) :
    frameAvg x * c = c * frameAvg x := by
  have hc' : c ∈ ⨆ g, A.part g := hc
  exact Submodule.iSup_induction A.part (motive := fun c => frameAvg x * c = c * frameAvg x) hc'
    (fun g c hc => frameAvg_mul_comm hc x) (by rw [Matrix.mul_zero, Matrix.zero_mul])
    (fun a b ha hb => by rw [Matrix.mul_add, Matrix.add_mul, ha, hb])

/-- **The frame average keeps every grade.** -/
theorem frameAvg_mem {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) : frameAvg x ∈ A.part g := by
  refine Submodule.sum_mem _ fun g' _ => Submodule.sum_mem _ fun k _ => ?_
  exact mem_part_of_eq (by abel) (A.mul_mem (A.mul_mem (A.star_mem (A.parseval_mem g' k)) hx) (A.parseval_mem g' k))

section Map

variable {n : Type} [Fintype n] [DecidableEq n] (T : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix n n ℂ)
  (hmul : ∀ {g h : A.G} {x y : Matrix A.ι A.ι ℂ}, x ∈ A.part g → y ∈ A.part h → T (x * y) = T x * T y)

include hmul in
/-- **A map multiplicative on the grades takes the trace of the frame average to `|G| s` times the trace.** -/
theorem trace_map_frameAvg {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    (T (frameAvg x)).trace = (Fintype.card A.G : ℂ) * (A.gramScalar : ℂ) * (T x).trace := by
  have hk : ∀ g' k, (T ((A.parseval g' k)ᴴ * x * A.parseval g' k)).trace =
      (T (x * (A.parseval g' k * (A.parseval g' k)ᴴ))).trace := by
    intro g' k
    have hb := A.parseval_mem g' k
    have hbs := A.star_mem hb
    rw [Matrix.mul_assoc, hmul hbs (A.mul_mem hx hb), Matrix.trace_mul_comm, ← hmul (A.mul_mem hx hb) hbs,
      Matrix.mul_assoc]
  have hs : ∀ g', ∑ k, (T (x * (A.parseval g' k * (A.parseval g' k)ᴴ))).trace = (A.gramScalar : ℂ) * (T x).trace := by
    intro g'
    rw [← Matrix.trace_sum, ← map_sum, ← Matrix.mul_sum, sum_parseval_mul_adj, Matrix.mul_smul, Matrix.mul_one,
      map_smul, Matrix.trace_smul, smul_eq_mul]
  unfold frameAvg frameAvgAt
  simp only [map_sum, Matrix.trace_sum, hk, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable (h1 : T 1 = 1)

include hmul h1 in
/-- **The trace of a unital map multiplicative on the grades is standard**: if the central elements of the vacuum are
scalars, `|ι| tr T(x) = |n| tr x` on the vacuum, and on a nonzero grade whenever `T` is traceless on its central
elements. -/
theorem card_mul_trace_map_of_factor (hfac : A.Factor)
    (hloop : ∀ {g : A.G}, g ≠ 0 → ∀ z ∈ A.part g, (∀ c ∈ A.C, z * c = c * z) → (T z).trace = 0)
    {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    (Fintype.card A.ι : ℂ) * (T x).trace = (Fintype.card n : ℂ) * x.trace := by
  have hGs : (Fintype.card A.G : ℂ) * (A.gramScalar : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Complex.ofReal_ne_zero.mpr A.gramScalar_pos.ne')
  have hT := trace_map_frameAvg T hmul hx
  have hI := trace_map_frameAvg (LinearMap.id : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix A.ι A.ι ℂ) (fun _ _ => rfl) hx
  simp only [LinearMap.id_apply] at hI
  by_cases hg : g = 0
  · subst hg
    obtain ⟨t, ht⟩ := hfac _ (frameAvg_mem hx) fun c hc => frameAvg_mul_comm_C hc x
    rw [ht, map_smul, h1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hT
    rw [ht, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hI
    have e1 : (T x).trace = ((Fintype.card A.G : ℂ) * (A.gramScalar : ℂ))⁻¹ * (t * Fintype.card n) := by
      rw [hT, ← mul_assoc, inv_mul_cancel₀ hGs, one_mul]
    have e2 : x.trace = ((Fintype.card A.G : ℂ) * (A.gramScalar : ℂ))⁻¹ * (t * Fintype.card A.ι) := by
      rw [hI, ← mul_assoc, inv_mul_cancel₀ hGs, one_mul]
    rw [e1, e2]; ring
  · have hz := hloop hg _ (frameAvg_mem hx) fun c hc => frameAvg_mul_comm_C hc x
    rw [hz] at hT
    have h0 : (T x).trace = 0 := by
      rcases mul_eq_zero.mp hT.symm with h | h
      · exact absurd h hGs
      · exact h
    have hx0 : x.trace = 0 := by
      have := A.orthogonal (Ne.symm hg) A.one_mem hx
      rwa [conjTranspose_one, Matrix.one_mul] at this
    rw [h0, hx0, mul_zero, mul_zero]

include h1 in
/-- **A unital map carrying the grades into pairwise orthogonal grades of the target is traceless off the vacuum.** -/
theorem trace_map_eq_zero_of_orth (P : A.G → Submodule ℂ (Matrix n n ℂ))
    (hP : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → T x ∈ P g)
    (horth : ∀ {g h : A.G} {a b : Matrix n n ℂ}, g ≠ h → a ∈ P g → b ∈ P h → (aᴴ * b).trace = 0)
    {g : A.G} (hg : g ≠ 0) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) : (T x).trace = 0 := by
  have h := horth (Ne.symm hg) (hP A.one_mem) (hP hx)
  rwa [h1, conjTranspose_one, Matrix.one_mul] at h

include hmul h1 in
/-- **The traces of a unital map multiplicative on the grades and carrying them into orthogonal grades**:
`|ι| tr T(x) = |n| tr x` on every grade, when the central elements of the vacuum are scalars. -/
theorem card_mul_trace_map_of_orth (hfac : A.Factor) (P : A.G → Submodule ℂ (Matrix n n ℂ))
    (hP : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → T x ∈ P g)
    (horth : ∀ {g h : A.G} {a b : Matrix n n ℂ}, g ≠ h → a ∈ P g → b ∈ P h → (aᴴ * b).trace = 0)
    {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    (Fintype.card A.ι : ℂ) * (T x).trace = (Fintype.card n : ℂ) * x.trace :=
  card_mul_trace_map_of_factor T hmul h1 hfac
    (fun hg _ hz _ => trace_map_eq_zero_of_orth T h1 P hP horth hg hz) hx

end Map

end MatchingCutAlgebra

namespace CutRepresentation

variable {A : MatchingCutAlgebra} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  (T : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix n n ℂ) (h1 : T 1 = 1)
  (hmul : ∀ {g h : A.G} {x y : Matrix A.ι A.ι ℂ}, x ∈ A.part g → y ∈ A.part h → T (x * y) = T x * T y)
  (hstar : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → T xᴴ = (T x)ᴴ) (hfac : A.Factor)
  (P : A.G → Submodule ℂ (Matrix n n ℂ)) (hP : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → T x ∈ P g)
  (horth : ∀ {g h : A.G} {a b : Matrix n n ℂ}, g ≠ h → a ∈ P g → b ∈ P h → (aᴴ * b).trace = 0)

include h1 in
/-- The index type of a unital matching cut is nonempty. -/
theorem card_pos_of_unital : 0 < Fintype.card A.ι := by
  by_contra h
  have h0 : Fintype.card A.ι = 0 := by omega
  have : IsEmpty A.ι := Fintype.card_eq_zero_iff.mp h0
  have e : (1 : Matrix A.ι A.ι ℂ) = 0 := Subsingleton.elim _ _
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  have := congrFun (congrFun h1 i) i
  rw [e, map_zero] at this
  simp at this

include h1 hmul hstar hfac hP horth in
/-- **A unital `*`-map multiplicative on the grades and carrying them into orthogonal grades is a cut
representation**, with the scale `|n| / |ι|`. -/
def ofOrthGrades : CutRepresentation A n where
  ρ := T
  map_one := h1
  map_mul := hmul
  map_star := hstar
  scale := (Fintype.card n : ℝ) / Fintype.card A.ι
  scale_pos := div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (card_pos_of_unital T h1))
  trace := by
    intro g x hx
    have e := MatchingCutAlgebra.card_mul_trace_map_of_orth T hmul h1 hfac P hP horth hx
    have hι : (Fintype.card A.ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos_of_unital T h1).ne'
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_mul_eq_mul_div, ← e]
    field_simp

end CutRepresentation

end SymPlGH.Evaluation.Odd.Selection
