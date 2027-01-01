module

public import SymPlGH.Evaluation.Odd.Selection.SuperLoops

/-!
# The moves of the graded commutant and the commutation scalar of graded loops (Lemma 15.17)

Lemma 15.17 (the loops; `J` is braided commutative).

A split of the unit at grade `k` into homogeneous elements (`HSplit`, from any split by taking even
and odd parts) moves an element `w` of the graded commutant of the vacuum to
`θ̂(w) = ∑ x_i (Γ^{p_i} w Γ^{p_i}) y_i`, the twist `Γ^{p_i} · Γ^{p_i}` carrying the Koszul sign of the
passage of `w` past `x_i`. Then:

* `HSplit.mul_eq` (the move): `c w = θ̂(Γ^r w Γ^r) c` for `c ∈ C_k` homogeneous of parity `r`;
* `HSplit.theta_mul`: `θ̂` is multiplicative on the graded commutant; `theta_gComm`: it keeps the
  graded commutant; `theta_central`: on even central elements it is the move `θ_k` of `Grades.lean`;
* `HSplit.theta_gloop`, `theta_gloop_ne_zero`: `θ̂` carries `L_{ag}` into `L_{σ_k a, g}`, nonzero
  elements to nonzero ones;
* `gloops_commutation` (Lemma 15.17): for nonzero loops `x ∈ L_{ag}`, `y ∈ L_{ah}`, `x' ∈ L_{b,-g}`,
  `y' ∈ L_{b,-h}`: `x y = β y x`, `y' x' = β' x' y'`, `β β' = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators ComplexOrder

namespace SuperCutAlgebra

variable {A : SuperCutAlgebra}

/-- Parity twists compose by adding parities. -/
theorem twist_twist (p q : ZMod 2) (w : Matrix A.ι A.ι ℂ) :
    twist A.par p (twist A.par q w) = twist A.par (p + q) w := by
  rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl
  · simp [twist]
  · simp [twist]
  · simp [twist]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [twist, h11, show (1 : ZMod 2) ≠ 0 by decide, ite_true, ite_false]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gradingOp_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, gradingOp_mul_self, Matrix.mul_one]

/-- The parity twist is an involution. -/
theorem twist_self (p : ZMod 2) (w : Matrix A.ι A.ι ℂ) :
    twist A.par p (twist A.par p w) = w := by
  rw [twist_twist, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  simp [twist]

/-- Parity twists preserve the graded parts. -/
theorem twist_mem_part (p : ZMod 2) {g : A.G} {w : Matrix A.ι A.ι ℂ} (hw : w ∈ A.part g) :
    twist A.par p w ∈ A.part g := by
  unfold twist; split_ifs
  · exact hw
  · exact A.part_γ hw

/-- The parity twist preserves the graded commutant. -/
theorem twist_gComm (p : ZMod 2) {w : Matrix A.ι A.ι ℂ} (hw : w ∈ A.gComm) :
    twist A.par p w ∈ A.gComm := by
  unfold twist; split_ifs
  · exact hw
  · exact gC_graded hw

/-- A homogeneous element of the vacuum passes an element of the graded commutant with the Koszul
twist: `y w = (Γ^q w Γ^q) y`. -/
theorem mul_gComm {q : ZMod 2} {y w : Matrix A.ι A.ι ℂ} (hy : IsHom A.par q y)
    (hyB : y ∈ A.part 0) (hw : w ∈ A.gComm) : y * w = twist A.par q w * y := by
  have hom : ∀ (d : ZMod 2) (u : Matrix A.ι A.ι ℂ), IsHom A.par d u → u ∈ A.gComm →
      y * u = twist A.par q u * y := by
    intro d u hu huc
    have h := gC_comm hu huc hy (S := A.vacuumSub) hyB
    rw [twist_of_isHom hu, Matrix.smul_mul, h, smul_smul, sgn_mul_self, one_smul]
  rw [← evenPart_add_oddPart (par := A.par) w, Matrix.mul_add, twist_add, Matrix.add_mul,
    hom 0 _ (isHom_evenPart w) (gC_evenPart hw), hom 1 _ (isHom_oddPart w) (gC_oddPart hw)]

/-- **A split of the unit into homogeneous elements.** -/
structure HSplit (A : SuperCutAlgebra) (k : A.G) where
  ι : Type
  [fin : Fintype ι]
  x : ι → Matrix A.ι A.ι ℂ
  y : ι → Matrix A.ι A.ι ℂ
  p : ι → ZMod 2
  x_mem : ∀ i, x i ∈ A.part k
  y_mem : ∀ i, y i ∈ A.part (-k)
  x_hom : ∀ i, IsHom A.par (p i) (x i)
  y_hom : ∀ i, IsHom A.par (p i) (y i)
  sum : ∑ i, x i * y i = 1

attribute [instance] HSplit.fin

namespace HSplit

variable {k : A.G} (s : HSplit A k)

/-- The split as a split of `Grades.lean`. -/
def toSplit : A.grading.Split k where
  ι := s.ι
  x := s.x
  y := s.y
  x_mem := s.x_mem
  y_mem := s.y_mem
  sum := s.sum

/-- The move `θ̂(w) = ∑ x_i (Γ^{p_i} w Γ^{p_i}) y_i`. -/
def theta (w : Matrix A.ι A.ι ℂ) : Matrix A.ι A.ι ℂ := ∑ i, s.x i * twist A.par (s.p i) w * s.y i

/-- The move of a split is additive. -/
theorem theta_add (w w' : Matrix A.ι A.ι ℂ) : s.theta (w + w') = s.theta w + s.theta w' := by
  simp only [theta, twist_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- The conjugation `θ` is linear in scalars. -/
theorem theta_smul (c : ℂ) (w : Matrix A.ι A.ι ℂ) : s.theta (c • w) = c • s.theta w := by
  simp only [theta, twist_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- **The move**: `c w = θ̂(Γ^r w Γ^r) c` for `c ∈ C_k` homogeneous of parity `r`. -/
theorem mul_eq {r : ZMod 2} {c w : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part k) (hcr : IsHom A.par r c)
    (hw : w ∈ A.gComm) : c * w = s.theta (twist A.par r w) * c := by
  calc c * w = (∑ i, s.x i * s.y i) * c * w := by rw [s.sum, Matrix.one_mul]
    _ = ∑ i, s.x i * ((s.y i * c) * w) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]
    _ = ∑ i, s.x i * (twist A.par (s.p i + r) w * (s.y i * c)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_gComm ((s.y_hom i).mul hcr) (by
          have := A.mul_mem (s.y_mem i) hc; rwa [neg_add_cancel] at this) hw]
    _ = s.theta (twist A.par r w) * c := by
        rw [theta, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          rw [twist_twist]; simp only [Matrix.mul_assoc]

/-- Moving an element of the graded commutant past `x i` applies `θ` on one side and the parity
    twist on the other. -/
theorem theta_mul_x {w : Matrix A.ι A.ι ℂ} (hw : w ∈ A.gComm) (i : s.ι) :
    s.theta w * s.x i = s.x i * twist A.par (s.p i) w := by
  rw [s.mul_eq (s.x_mem i) (s.x_hom i) (twist_gComm _ hw), twist_self]

/-- **`θ̂` is multiplicative on the graded commutant.** -/
theorem theta_mul {w w' : Matrix A.ι A.ι ℂ} (hw : w ∈ A.gComm) :
    s.theta w * s.theta w' = s.theta (w * w') := by
  calc s.theta w * s.theta w' = ∑ i, s.theta w * (s.x i * twist A.par (s.p i) w' * s.y i) :=
        Finset.mul_sum _ _ _
    _ = ∑ i, s.x i * twist A.par (s.p i) (w * w') * s.y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, theta_mul_x s hw, twist_mul]
        simp only [Matrix.mul_assoc]
    _ = s.theta (w * w') := rfl

/-- The parity twist commutes with the conjugation `θ`. -/
theorem twist_theta (q : ZMod 2) (w : Matrix A.ι A.ι ℂ) :
    twist A.par q (s.theta w) = s.theta (twist A.par q w) := by
  simp only [theta]
  have tsum : ∀ (f : s.ι → Matrix A.ι A.ι ℂ), twist A.par q (∑ i, f i) = ∑ i, twist A.par q (f i) := by
    intro f
    classical
    induction (Finset.univ : Finset s.ι) using Finset.induction_on with
    | empty => simp [twist]
    | insert j t hj ih => rw [Finset.sum_insert hj, twist_add, ih, Finset.sum_insert hj]
  rw [tsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twist_mul, twist_mul, twist_of_isHom (s.x_hom i), twist_of_isHom (s.y_hom i), twist_twist,
    twist_twist, add_comm q (s.p i)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sgn_mul_self, one_smul]

/-- The move of a split preserves homogeneity. -/
theorem isHom_theta {d : ZMod 2} {w : Matrix A.ι A.ι ℂ} (hw : IsHom A.par d w) :
    IsHom A.par d (s.theta w) := by
  refine IsHom.sum _ _ fun i => ?_
  rw [twist_of_isHom hw]
  have := (((s.x_hom i).mul (hw.smul (sgn (d * s.p i)))).mul (s.y_hom i))
  intro a b h
  rw [this a b h, add_comm (s.p i) d, add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide,
    zero_mul, add_zero]

/-- **`θ̂` keeps the graded commutant.** -/
theorem theta_gComm {w : Matrix A.ι A.ι ℂ} (hw : w ∈ A.gComm) : s.theta w ∈ A.gComm := by
  have hom : ∀ (d : ZMod 2) (u : Matrix A.ι A.ι ℂ), IsHom A.par d u → u ∈ A.gComm →
      s.theta u ∈ A.gComm := by
    intro d u hu huc
    refine mem_gradedCommutant_of_hom (s.isHom_theta hu) fun q b hb hbB => ?_
    -- `b θ̂(u) = θ̂(Γ^q u Γ^q) b`
    have key : b * s.theta u = s.theta (twist A.par q u) * b := by
      rw [theta, Finset.mul_sum]
      calc ∑ i, b * (s.x i * twist A.par (s.p i) u * s.y i)
          = ∑ i, (b * s.x i) * twist A.par (s.p i) u * s.y i := by
            exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]
        _ = ∑ i, s.theta (twist A.par q u) * (b * s.x i) * s.y i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hbx : b * s.x i ∈ A.part k := by
              have := A.mul_mem (mem_vacuumSub.mp hbB) (s.x_mem i); rwa [zero_add] at this
            rw [s.mul_eq hbx (hb.mul (s.x_hom i)) (twist_gComm _ huc), twist_twist,
              add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
        _ = s.theta (twist A.par q u) * b := by
            simp only [Matrix.mul_assoc]
            rw [← Finset.mul_sum, ← Finset.mul_sum, s.sum, Matrix.mul_one]
    rw [← s.twist_theta, twist_of_isHom (s.isHom_theta hu), Matrix.smul_mul] at key
    rw [mul_comm d q] at key ⊢
    rw [key, smul_smul, sgn_mul_self, one_smul]
  rw [← evenPart_add_oddPart (par := A.par) w, s.theta_add]
  exact gC_add (hom 0 _ (isHom_evenPart w) (gC_evenPart hw))
    (hom 1 _ (isHom_oddPart w) (gC_oddPart hw))

/-- On even central elements `θ̂` is the move of `Grades.lean`. -/
theorem theta_central {w : Matrix A.ι A.ι ℂ} (hw : A.EvenCentral w) :
    s.theta w = (A.split k).theta w := by
  have e : s.theta w = s.toSplit.theta w := by
    simp only [theta, Grading.Split.theta, toSplit]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold twist; split_ifs
    · rfl
    · rw [hw.2]
  rw [e]
  exact Grading.Split.theta_indep _ _ hw.1

/-- **The moves carry the loops**: `θ̂(L_{ag}) ⊆ L_{σ_k a, g}`. -/
theorem theta_gloop {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) : s.theta x ∈ A.gloop (A.superBlocks.move k a) g := by
  have hz := A.superBlocks.p_mem a
  have hθz : s.theta (A.z a) = A.z (A.superBlocks.move k a) := by
    rw [s.theta_central hz]; exact A.superBlocks.theta_eq k a
  refine ⟨?_, ?_, s.theta_gComm hx.2.2⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    have h1 := A.mul_mem (s.x_mem i) (twist_mem_part (s.p i) hx.1)
    have h2 := A.mul_mem h1 (s.y_mem i)
    rwa [add_comm k g, add_assoc, add_neg_cancel, add_zero] at h2
  · rw [← hθz, s.theta_mul (gComm_of_evenCentral hz), s.theta_mul (gC_mul (gComm_of_evenCentral hz)
      hx.2.2), hx.2.1]

/-- The moves of nonzero graded loops are nonzero. -/
theorem theta_gloop_ne_zero {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hx0 : x ≠ 0) : s.theta x ≠ 0 := by
  obtain ⟨t, tpos, h1, -⟩ := gloop_gram_pos hx hx0
  intro h0
  have e := s.theta_mul (w := xᴴ) (w' := x) (gloop_star_mem hx).2.2
  rw [h0, Matrix.mul_zero, h1, s.theta_smul, s.theta_central (A.superBlocks.p_mem a),
    A.superBlocks.theta_eq] at e
  rcases smul_eq_zero.mp e.symm with h | h
  · exact (by exact_mod_cast tpos.ne' : (t : ℂ) ≠ 0) h
  · exact A.superBlocks.ne_zero _ h

end HSplit

variable (A)

/-- The homogeneous split of grade `k`: the even and odd parts of the chosen split. -/
def hsplit (k : A.G) : HSplit A k where
  ι := (A.split k).ι × Bool
  x i := if i.2 then oddPart A.par ((A.split k).x i.1) else evenPart A.par ((A.split k).x i.1)
  y i := if i.2 then oddPart A.par ((A.split k).y i.1) else evenPart A.par ((A.split k).y i.1)
  p i := if i.2 then 1 else 0
  x_mem i := by
    have hx := (A.split k).x_mem i.1
    split_ifs
    · exact (A.part k).smul_mem _ ((A.part k).sub_mem hx (A.part_γ hx))
    · exact (A.part k).smul_mem _ ((A.part k).add_mem hx (A.part_γ hx))
  y_mem i := by
    have hy := (A.split k).y_mem i.1
    split_ifs
    · exact (A.part (-k)).smul_mem _ ((A.part (-k)).sub_mem hy (A.part_γ hy))
    · exact (A.part (-k)).smul_mem _ ((A.part (-k)).add_mem hy (A.part_γ hy))
  x_hom i := by
    split_ifs
    · exact isHom_oddPart _
    · exact isHom_evenPart _
  y_hom i := by
    split_ifs
    · exact isHom_oddPart _
    · exact isHom_evenPart _
  sum := by
    rw [Fintype.sum_prod_type]
    have lin2 : ∀ a b : Matrix A.ι A.ι ℂ,
        evenPart A.par (a + b) = evenPart A.par a + evenPart A.par b := by
      intro a b; simp only [evenPart, Matrix.mul_add, Matrix.add_mul, smul_add]; abel
    have hp : ∀ j, ∑ e : Bool, (if e then oddPart A.par ((A.split k).x j) else
        evenPart A.par ((A.split k).x j)) * (if e then oddPart A.par ((A.split k).y j) else
        evenPart A.par ((A.split k).y j)) = evenPart A.par ((A.split k).x j * (A.split k).y j) := by
      intro j
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set u := (A.split k).x j
      set v := (A.split k).y j
      conv_rhs => rw [← evenPart_add_oddPart (par := A.par) u, ← evenPart_add_oddPart (par := A.par) v]
      have e00 := ((isHom_evenPart (par := A.par) u).mul (isHom_evenPart v)).evenPart_eq
      have e01 := ((isHom_evenPart (par := A.par) u).mul (isHom_oddPart v)).evenPart_eq
      have e10 := ((isHom_oddPart (par := A.par) u).mul (isHom_evenPart v)).evenPart_eq
      have e11 := ((isHom_oddPart (par := A.par) u).mul (isHom_oddPart v)).evenPart_eq
      simp only [show (0 : ZMod 2) + 0 = 0 by decide, show (0 : ZMod 2) + 1 = 1 by decide,
        show (1 : ZMod 2) + 0 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide, ite_true,
        show (1 : ZMod 2) ≠ 0 by decide, ite_false] at e00 e01 e10 e11
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, lin2, lin2, lin2, e00, e01, e10, e11]
      abel
    simp only [hp]
    have lin : ∀ (f : (A.split k).ι → Matrix A.ι A.ι ℂ),
        ∑ j, evenPart A.par (f j) = evenPart A.par (∑ j, f j) := by
      intro f
      simp only [evenPart, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum,
        Finset.sum_add_distrib]
    rw [lin, (A.split k).sum, isHom_one.evenPart_eq]
    simp

variable {A}

/-! ### The commutation scalar -/

/-- The product of two nonzero graded loops at the same block is nonzero. -/
theorem gloop_mul_ne_zero {a : Fin A.superBlocks.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨t, tpos, h1, -⟩ := gloop_gram_pos hx hx0
  obtain ⟨t', tpos', h1', -⟩ := gloop_gram_pos hy hy0
  intro h0
  have e : (x * y)ᴴ * (x * y) = ((t : ℂ) * t') • A.z a := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc xᴴ, h1, Matrix.smul_mul, Matrix.mul_smul,
      gloop_left hy, h1', smul_smul]
  rw [h0, conjTranspose_zero, zero_mul] at e
  rcases smul_eq_zero.mp e.symm with h | h
  · exact mul_ne_zero (by exact_mod_cast tpos.ne') (by exact_mod_cast tpos'.ne') h
  · exact A.superBlocks.ne_zero a h

/-- Two nonzero graded loops at the same block commute up to a scalar. -/
theorem exists_gcommScalar {a : Fin A.superBlocks.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ β : ℂ, x * y = β • (y * x) := by
  have hyx := gloop_mul_mem hy hx
  have hxy := gloop_mul_mem hx hy
  rw [add_comm] at hyx
  exact gloop_eq_smul hyx (gloop_mul_ne_zero hy hx hy0 hx0) hxy

/-- The commutation scalar of two nonzero graded loops has modulus one. -/
theorem gcommScalar_unimodular {a : Fin A.superBlocks.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {β : ℂ}
    (hβ : x * y = β • (y * x)) : star β * β = 1 := by
  obtain ⟨t, tpos, h1, -⟩ := gloop_gram_pos hx hx0
  obtain ⟨t', tpos', h1', -⟩ := gloop_gram_pos hy hy0
  have e1 : (x * y)ᴴ * (x * y) = ((t : ℂ) * t') • A.z a := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc xᴴ, h1, Matrix.smul_mul, Matrix.mul_smul,
      gloop_left hy, h1', smul_smul]
  have e2 : (y * x)ᴴ * (y * x) = ((t' : ℂ) * t) • A.z a := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc yᴴ, h1', Matrix.smul_mul, Matrix.mul_smul,
      gloop_left hx, h1, smul_smul]
  rw [hβ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2, smul_smul] at e1
  have e3 : (star β * β * ((t' : ℂ) * t) - (t : ℂ) * t') • A.z a = 0 := by
    rw [sub_smul, e1, sub_self]
  rcases smul_eq_zero.mp e3 with e | e
  · have hp : (t : ℂ) * t' ≠ 0 := mul_ne_zero (by exact_mod_cast tpos.ne') (by exact_mod_cast tpos'.ne')
    have : (star β * β - 1) * ((t : ℂ) * t') = 0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hp)
  · exact absurd e (A.superBlocks.ne_zero a)

/-- The commutation scalar of graded loops depends only on the block and the two grades. -/
theorem gcommScalar_unique {a : Fin A.superBlocks.r} {g h : A.G} {x y x₁ y₁ : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx₁ : x₁ ∈ A.gloop a g) (hy₁ : y₁ ∈ A.gloop a h) {β β₁ : ℂ}
    (hβ : x * y = β • (y * x)) (hβ₁ : x₁ * y₁ = β₁ • (y₁ * x₁)) (hx₁0 : x₁ ≠ 0) (hy₁0 : y₁ ≠ 0) :
    β = β₁ := by
  obtain ⟨s, rfl⟩ := gloop_eq_smul hx hx0 hx₁
  obtain ⟨s', rfl⟩ := gloop_eq_smul hy hy0 hy₁
  have s0 : s ≠ 0 := by rintro rfl; exact hx₁0 (zero_smul _ _)
  have s0' : s' ≠ 0 := by rintro rfl; exact hy₁0 (zero_smul _ _)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hβ] at hβ₁
  have e : ((β - β₁) * (s * s')) • (y * x) = 0 := by
    rw [sub_mul, sub_smul, show β * (s * s') = s' * (s * β) by ring, hβ₁, sub_self]
  rcases smul_eq_zero.mp e with e | e
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero s0 s0'))
  · exact absurd e (gloop_mul_ne_zero hy hx hy0 hx0)

/-- **(Lemma 15.17), commutativity.** -/
theorem gloops_commutation {a b : Fin A.superBlocks.r} {g h : A.G} {x y x' y' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.gloop a g) (hy : y ∈ A.gloop a h) (hx' : x' ∈ A.gloop b (-g))
    (hy' : y' ∈ A.gloop b (-h)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx'0 : x' ≠ 0) (hy'0 : y' ≠ 0) :
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1 := by
  obtain ⟨β, hβ⟩ := exists_gcommScalar hx hy hx0 hy0
  obtain ⟨β', hβ'⟩ := exists_gcommScalar hy' hx' hy'0 hx'0
  refine ⟨β, β', hβ, hβ', ?_⟩
  have hx'' : x'ᴴ ∈ A.gloop b g := by have := gloop_star_mem hx'; rwa [neg_neg] at this
  have hy'' : y'ᴴ ∈ A.gloop b h := by have := gloop_star_mem hy'; rwa [neg_neg] at this
  have hx''0 : x'ᴴ ≠ 0 := fun e => hx'0 (by rw [← conjTranspose_conjTranspose x', e, conjTranspose_zero])
  have hy''0 : y'ᴴ ≠ 0 := fun e => hy'0 (by rw [← conjTranspose_conjTranspose y', e, conjTranspose_zero])
  have hβ'' : x'ᴴ * y'ᴴ = star β' • (y'ᴴ * x'ᴴ) := by
    have := congrArg conjTranspose hβ'
    simpa only [conjTranspose_mul, conjTranspose_smul] using this
  obtain ⟨k, hk⟩ := A.superBlocks.move_surjective A.factor a b
  set s := A.hsplit k
  have tx := s.theta_gloop hx
  have ty := s.theta_gloop hy
  rw [hk] at tx ty
  have tβ : s.theta x * s.theta y = β • (s.theta y * s.theta x) := by
    rw [s.theta_mul hx.2.2, s.theta_mul hy.2.2, hβ, s.theta_smul]
  have eq := gcommScalar_unique tx ty (s.theta_gloop_ne_zero hx hx0) (s.theta_gloop_ne_zero hy hy0)
    hx'' hy'' tβ hβ'' hx''0 hy''0
  have unit := gcommScalar_unimodular hx hy hx0 hy0 hβ
  rw [eq] at unit
  rw [eq, star_star] at *
  rw [mul_comm]
  simpa [eq] using unit

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
