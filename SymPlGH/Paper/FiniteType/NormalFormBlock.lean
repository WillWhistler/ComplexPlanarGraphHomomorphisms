module

public import SymPlGH.Assembly.Sheet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymPlGH.Paper.FiniteType.NormalFormFlat
public import SymPlGH.Paper.FiniteType.NormalFormHadamard

@[expose] public section

attribute [local simp] Function.swap

/-!
# A block whose rows and columns are proportional or orthogonal is a periodic lift

Step 3 of the proof of the Normal form lemma. Let `B` be a block whose entries
are roots of unity, such that any two rows are proportional or orthogonal and
any two columns are proportional or orthogonal; by Cauchy–Schwarz this is what
the flat Gram gadget gives, since the Gram entries of two rows have norm `0`
or the squared row norm. Grouping proportional rows and proportional columns
into classes writes `B x y = ξ x η y K (a x) (b y)` with root-of-unity twin
ratios `ξ, η` and `K` the block on representatives. Orthogonality of the
classes makes `K` a square complex Hadamard matrix with one class size on each
shore, so `c • B` is a periodic lift (Section 2).
For a symmetric block the same classes serve both shores and the lift is
ordinary.
-/

namespace SymPlGH.Paper.FiniteType

open Matrix Complex SymPlGH.Assembly

/-- Equality case of Cauchy–Schwarz for unimodular vectors: if the inner product of two vectors
with unimodular entries has norm the dimension, the vectors are proportional. -/
theorem proportional_of_norm_sum_eq {κ : Type*} [Fintype κ] [Nonempty κ] (u v : κ → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (h : ‖∑ j, u j * (starRingEnd ℂ) (v j)‖ = Fintype.card κ) :
    ∃ μ : ℂ, ∀ j, v j = μ * u j := by
  let x : EuclideanSpace ℂ κ := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ κ := WithLp.toLp 2 v
  have hnx : ‖x‖ = √(Fintype.card κ : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [x, hu]
  have hny : ‖y‖ = √(Fintype.card κ : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [y, hv]
  have hpos : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnx
    exact (Real.sqrt_pos.2 hpos).ne' hnx.symm
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hny
    exact (Real.sqrt_pos.2 hpos).ne' hny.symm
  have hinner : inner ℂ x y = (starRingEnd ℂ) (∑ j, u j * (starRingEnd ℂ) (v j)) := by
    rw [EuclideanSpace.inner_toLp_toLp, map_sum]
    simp only [dotProduct, map_mul, Complex.conj_conj, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hnorm : ‖inner ℂ x y‖ = ‖x‖ * ‖y‖ := by
    rw [hinner, Complex.norm_conj, h, hnx, hny, Real.mul_self_sqrt hpos.le]
  obtain ⟨μ, -, hμ⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hx0 hy0).1 hnorm
  refine ⟨μ, fun j => ?_⟩
  have := congrArg (fun z : EuclideanSpace ℂ κ => z j) hμ
  simpa [x, y] using this

/-- A sum over `Fin r` of a function of a class map, as a sum over the classes weighted by their
sizes. -/
theorem sum_comp_eq_sum_card {r ρ : ℕ} (g : Fin r → Fin ρ) (f : Fin ρ → ℂ) :
    ∑ j, f (g j) = ∑ b, ((Finset.univ.filter fun j => g j = b).card : ℂ) * f b := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun j => f (g j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f b) (fun j hj => by rw [(Finset.mem_filter.1 hj).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- Classes of proportional rows of a block: a class map, representatives, and root-of-unity
twin ratios to the representatives, with distinct classes orthogonal. -/
structure RowClasses {l r : ℕ} (B : Fin l → Fin r → ℂ) (ρ : ℕ) where
  cls : Fin l → Fin ρ
  rep : Fin ρ → Fin l
  phase : Fin l → ℂ
  cls_rep : ∀ a, cls (rep a) = a
  phase_root : ∀ i, IsRootOfUnity (phase i)
  row_eq : ∀ i j, B i j = phase i * B (rep (cls i)) j
  orth : ∀ a a', a ≠ a' → ∑ j, B (rep a) j * (starRingEnd ℂ) (B (rep a') j) = 0

/-- If any two rows of a block with root-of-unity entries are proportional or orthogonal, the
rows fall into classes of proportional rows. -/
theorem RowClasses.exists_of_gram {l r : ℕ} {B : Fin l → Fin r → ℂ}
    (hB : ∀ i j, IsRootOfUnity (B i j)) (hr : 0 < r)
    (hrow : ∀ i i', ∑ j, B i j * (starRingEnd ℂ) (B i' j) = 0 ∨
      ‖∑ j, B i j * (starRingEnd ℂ) (B i' j)‖ = r) :
    ∃ ρ, Nonempty (RowClasses B ρ) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let j₀ : Fin r := ⟨0, hr⟩
  let rel : Fin l → Fin l → Prop := fun i i' => ∃ μ : ℂ, ∀ j, B i' j = μ * B i j
  have heqv : Equivalence rel := by
    refine ⟨fun i => ⟨1, fun j => (one_mul _).symm⟩, fun {i i'} h => ?_, fun {i i' i''} h h' => ?_⟩
    · obtain ⟨μ, hμ⟩ := h
      have hμ0 : μ ≠ 0 := by
        intro h0
        have := hμ j₀
        rw [h0, zero_mul] at this
        exact (hB i' j₀).ne_zero this
      exact ⟨μ⁻¹, fun j => by rw [hμ j, ← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]⟩
    · obtain ⟨μ, hμ⟩ := h
      obtain ⟨ν, hν⟩ := h'
      exact ⟨ν * μ, fun j => by rw [hν j, hμ j, mul_assoc]⟩
  let S : Setoid (Fin l) := ⟨rel, heqv⟩
  let e := Fintype.equivFin (Quotient S)
  have hrel : ∀ i, rel (e.symm (e (Quotient.mk S i))).out i := by
    intro i
    rw [Equiv.symm_apply_apply]
    exact Quotient.mk_out (s := S) i
  refine ⟨Fintype.card (Quotient S), ⟨{
    cls := fun i => e (Quotient.mk S i)
    rep := fun a => (e.symm a).out
    phase := fun i => B i j₀ / B (e.symm (e (Quotient.mk S i))).out j₀
    cls_rep := fun a => by simp only [Quotient.out_eq, Equiv.apply_symm_apply]
    phase_root := fun i => (hB _ _).div (hB _ _)
    row_eq := fun i j => ?_
    orth := fun a a' haa => ?_ }⟩⟩
  · obtain ⟨μ, hμ⟩ := hrel i
    have hm0 := (hB (e.symm (e (Quotient.mk S i))).out j₀).ne_zero
    rw [hμ j₀, mul_div_assoc, div_self hm0, mul_one, hμ j]
  · rcases hrow (e.symm a).out (e.symm a').out with h | h
    · exact h
    · exfalso
      obtain ⟨μ, hμ⟩ := proportional_of_norm_sum_eq _ _ (fun j => (hB _ j).norm_eq_one)
        (fun j => (hB _ j).norm_eq_one) (by rw [h, Fintype.card_fin])
      have hq : Quotient.mk S (e.symm a).out = Quotient.mk S (e.symm a').out :=
        Quotient.sound ⟨μ, hμ⟩
      rw [Quotient.out_eq, Quotient.out_eq] at hq
      exact haa (e.symm.injective hq)

variable {l r : ℕ} {B : Fin l → Fin r → ℂ}

/-- The block on representatives of the row classes and of the column classes. -/
def RowClasses.core {ρ ρ' : ℕ} (R : RowClasses B ρ) (C : RowClasses (fun j i => B i j) ρ') :
    Matrix (Fin ρ) (Fin ρ') ℂ :=
  Matrix.of fun a b => B (R.rep a) (C.rep b)

/-- The block is its twin ratios times the block on representatives. -/
theorem RowClasses.entry_eq {ρ ρ' : ℕ} (R : RowClasses B ρ) (C : RowClasses (fun j i => B i j) ρ')
    (i : Fin l) (j : Fin r) : B i j = R.phase i * C.phase j * R.core C (R.cls i) (C.cls j) := by
  rw [R.row_eq i j]
  have := C.row_eq j (R.rep (R.cls i))
  beta_reduce at this
  rw [this, RowClasses.core, Matrix.of_apply]
  ring

/-- Orthogonality of the row classes, as a weighted Gram identity of the core. -/
theorem RowClasses.core_row_gram {ρ ρ' : ℕ} (R : RowClasses B ρ)
    (C : RowClasses (fun j i => B i j) ρ') (hB : ∀ i j, IsRootOfUnity (B i j)) :
    R.core C * diagonal (fun b => ((Finset.univ.filter fun j => C.cls j = b).card : ℂ)) *
      (R.core C)ᴴ = (r : ℂ) • 1 := by
  ext a a'
  have hsum : ∑ j, B (R.rep a) j * (starRingEnd ℂ) (B (R.rep a') j) =
      ∑ b, ((Finset.univ.filter fun j => C.cls j = b).card : ℂ) *
        (R.core C a b * (starRingEnd ℂ) (R.core C a' b)) := by
    rw [← sum_comp_eq_sum_card C.cls (fun b => R.core C a b * (starRingEnd ℂ) (R.core C a' b))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := C.row_eq j (R.rep a)
    have h2 := C.row_eq j (R.rep a')
    beta_reduce at h1 h2
    rw [h1, h2, map_mul, RowClasses.core, Matrix.of_apply, Matrix.of_apply]
    have hη := mul_conj_self_of_norm_eq_one (C.phase_root j).norm_eq_one
    linear_combination (B (R.rep a) (C.rep (C.cls j)) *
      (starRingEnd ℂ) (B (R.rep a') (C.rep (C.cls j)))) * hη
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def]
  have hre : ∑ b, R.core C a b * ((Finset.univ.filter fun j => C.cls j = b).card : ℂ) *
      (starRingEnd ℂ) (R.core C a' b) = ∑ j, B (R.rep a) j * (starRingEnd ℂ) (B (R.rep a') j) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hre]
  split_ifs with haa
  · subst haa
    rw [mul_one]
    calc _ = ∑ _j : Fin r, (1 : ℂ) := Finset.sum_congr rfl fun j _ =>
            mul_conj_self_of_norm_eq_one (hB _ j).norm_eq_one
      _ = r := by simp
  · rw [mul_zero]
    exact R.orth a a' haa

theorem RowClasses.core_root {ρ ρ' : ℕ} (R : RowClasses B ρ) (C : RowClasses (fun j i => B i j) ρ')
    (hB : ∀ i j, IsRootOfUnity (B i j)) (a : Fin ρ) (b : Fin ρ') : IsRootOfUnity (R.core C a b) :=
  hB _ _

/-- Orthogonality of the column classes, as a weighted Gram identity of the core. -/
theorem RowClasses.core_col_gram {ρ ρ' : ℕ} (R : RowClasses B ρ)
    (C : RowClasses (fun j i => B i j) ρ') (hB : ∀ i j, IsRootOfUnity (B i j)) :
    (R.core C)ᵀ * diagonal (fun a => ((Finset.univ.filter fun i => R.cls i = a).card : ℂ)) *
      (R.core C).map (starRingEnd ℂ) = (l : ℂ) • 1 := by
  have h := RowClasses.core_row_gram (B := fun j i => B i j) C R (fun j i => hB i j)
  have hT : C.core R = (R.core C)ᵀ := by
    ext b a
    rfl
  rw [hT, Matrix.conjTranspose, Matrix.transpose_transpose] at h
  exact h

/-- The quotient of a block with proportional-or-orthogonal rows and columns: the numbers of row
and column classes agree, the classes on each shore have one size, and the core is Hadamard. -/
theorem RowClasses.lift_facts {ρ ρ' : ℕ} (R : RowClasses B ρ)
    (C : RowClasses (fun j i => B i j) ρ') (hB : ∀ i j, IsRootOfUnity (B i j)) (hl : 0 < l)
    (hr : 0 < r) :
    ρ = ρ' ∧ (∀ b, (Finset.univ.filter fun j => C.cls j = b).card * ρ = r) ∧
      (∀ a, (Finset.univ.filter fun i => R.cls i = a).card * ρ' = l) ∧
      R.core C * (R.core C)ᴴ = (ρ : ℂ) • 1 := by
  have : Nonempty (Fin ρ) := ⟨R.cls ⟨0, hl⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hadamard_of_weighted_gram (R.core C)
    (fun a b => (R.core_root C hB a b).norm_eq_one) _ _ r l hr.ne' hl.ne'
    (R.core_row_gram C hB) (R.core_col_gram C hB)
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The periodic lift of a block from its row and column classes. -/
noncomputable def RowClasses.lift {ρ : ℕ} (R : RowClasses B ρ)
    (C : RowClasses (fun j i => B i j) ρ) (hB : ∀ i j, IsRootOfUnity (B i j)) (hl : 0 < l)
    (hr : 0 < r) (c : ℂ) (hc : c ≠ 0) : PeriodicLift fun i j => c * B i j where
  order := ρ
  order_pos := Fin.pos (R.cls ⟨0, hl⟩)
  rowClass := R.cls
  colClass := C.cls
  rowSize := l / ρ
  colSize := r / ρ
  rowSize_pos := by
    obtain ⟨-, -, h3, -⟩ := R.lift_facts C hB hl hr
    have hρ : 0 < ρ := Fin.pos (R.cls ⟨0, hl⟩)
    rw [← h3 (R.cls ⟨0, hl⟩), Nat.mul_div_cancel _ hρ]
    exact Finset.card_pos.2 ⟨⟨0, hl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  colSize_pos := by
    obtain ⟨-, h2, -, -⟩ := R.lift_facts C hB hl hr
    have hρ : 0 < ρ := Fin.pos (R.cls ⟨0, hl⟩)
    rw [← h2 (C.cls ⟨0, hr⟩), Nat.mul_div_cancel _ hρ]
    exact Finset.card_pos.2 ⟨⟨0, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  row_card := fun a => by
    obtain ⟨-, -, h3, -⟩ := R.lift_facts C hB hl hr
    have hρ : 0 < ρ := Fin.pos (R.cls ⟨0, hl⟩)
    rw [Fintype.card_subtype]
    exact (Nat.div_eq_of_eq_mul_left hρ (h3 a).symm).symm
  col_card := fun b => by
    obtain ⟨-, h2, -, -⟩ := R.lift_facts C hB hl hr
    have hρ : 0 < ρ := Fin.pos (R.cls ⟨0, hl⟩)
    rw [Fintype.card_subtype]
    exact (Nat.div_eq_of_eq_mul_left hρ (h2 b).symm).symm
  scale := c
  scale_ne_zero := hc
  rowPhase := R.phase
  colPhase := C.phase
  core := R.core C
  rowPhase_torsion := R.phase_root
  colPhase_torsion := C.phase_root
  core_torsion := R.core_root C hB
  hadamard := (R.lift_facts C hB hl hr).2.2.2
  entry := fun i j => by
    rw [R.entry_eq C i j]
    ring

/-- A block whose entries are roots of unity and whose rows, and columns, are pairwise
proportional or orthogonal is, times any nonzero scalar, a periodic lift. -/
theorem periodicLift_of_gram (hB : ∀ i j, IsRootOfUnity (B i j)) (hl : 0 < l) (hr : 0 < r)
    (hrow : ∀ i i', ∑ j, B i j * (starRingEnd ℂ) (B i' j) = 0 ∨
      ‖∑ j, B i j * (starRingEnd ℂ) (B i' j)‖ = r)
    (hcol : ∀ j j', ∑ i, B i j * (starRingEnd ℂ) (B i j') = 0 ∨
      ‖∑ i, B i j * (starRingEnd ℂ) (B i j')‖ = l)
    (c : ℂ) (hc : c ≠ 0) : Nonempty (PeriodicLift fun i j => c * B i j) := by
  obtain ⟨ρ, ⟨R⟩⟩ := RowClasses.exists_of_gram hB hr hrow
  obtain ⟨ρ', ⟨C⟩⟩ := RowClasses.exists_of_gram (B := fun j i => B i j) (fun j i => hB i j) hl hcol
  obtain ⟨h, -⟩ := R.lift_facts C hB hl hr
  subst h
  exact ⟨R.lift C hB hl hr c hc⟩

/-- For a symmetric block the row classes are also the column classes. -/
def RowClasses.transposeOfSymm {q ρ : ℕ} {A : Fin q → Fin q → ℂ} (R : RowClasses A ρ)
    (hsym : ∀ i j, A i j = A j i) : RowClasses (fun j i => A i j) ρ where
  cls := R.cls
  rep := R.rep
  phase := R.phase
  cls_rep := R.cls_rep
  phase_root := R.phase_root
  row_eq := fun i j => by
    rw [hsym j i, hsym j (R.rep (R.cls i))]
    exact R.row_eq i j
  orth := fun a a' haa => by
    rw [← R.orth a a' haa]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym j (R.rep a), hsym j (R.rep a')]

/-- A symmetric block whose entries are roots of unity and whose rows are pairwise proportional
or orthogonal is, times any nonzero scalar, an ordinary periodic lift. -/
theorem ordinaryLift_of_gram {q : ℕ} {A : Fin q → Fin q → ℂ} (hA : ∀ i j, IsRootOfUnity (A i j))
    (hsym : ∀ i j, A i j = A j i) (hq : 0 < q)
    (hrow : ∀ i i', ∑ j, A i j * (starRingEnd ℂ) (A i' j) = 0 ∨
      ‖∑ j, A i j * (starRingEnd ℂ) (A i' j)‖ = q)
    (c : ℂ) (hc : c ≠ 0) : Nonempty (OrdinaryLift fun i j => c * A i j) := by
  obtain ⟨ρ, ⟨R⟩⟩ := RowClasses.exists_of_gram hA hq hrow
  exact ⟨{ toPeriodicLift := R.lift (R.transposeOfSymm hsym) hA hq hq c hc
           class_eq := rfl
           phase_eq := rfl
           core_symmetric := by
             ext a b
             simp only [RowClasses.lift, RowClasses.core, RowClasses.transposeOfSymm]
             exact hsym _ _ }⟩

end SymPlGH.Paper.FiniteType
