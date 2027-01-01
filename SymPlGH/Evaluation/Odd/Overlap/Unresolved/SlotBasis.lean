module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotGroup

/-!
# The labelled slot basis is a projective group basis

See Section 15.

The products `Ut h · ∏ c_i^{b_i}` of the labelled slot are unitary, homogeneous, multiply by the
group law up to scalars, and have algebraic entries. A product with some `b_i = 1` and even parity
anticommutes with `c_i`, so its trace vanishes; with all `b_i = 0` it is `Ut h`, of trace zero for
`h ≠ 0`. Hence they are trace-orthogonal (`slotBasis_isProjective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow AlgMat algNum)
open Algebra.Super (IsHom evenPart oddPart gradingOp)
open LabelledProd (prod_mul_prod prod_unitary prod_isHom prod_supercomm prod_eq_one prod_smul)

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t}
  (Z : SiteSplit C F) (t : Fin S.types) (G : LabelledGroup (F t)) (hn : 0 < S.spin t)

local notation "par" => sitePar Z.S' (Z.factor t Z.rslot)

/-- The zeroth Clifford power is the identity. -/
theorem cpow_zero (i : QF Z t) : cpow Z t 0 i = 1 := by simp [cpow]

/-- The first Clifford power is the odd generator. -/
theorem cpow_one (i : QF Z t) : cpow Z t 1 i = oddC Z t i.1 := by simp [cpow]

/-- Every element of `ZMod 2` is zero or one. -/
theorem cases_e (e : ZMod 2) : e = 0 ∨ e = 1 := Algebra.Super.zmod2_cases e

include hn

/-- Each Clifford power is unitary. -/
theorem cpow_unitary (e : ZMod 2) (i : QF Z t) : (cpow Z t e i)ᴴ * cpow Z t e i = 1 := by
  rcases cases_e e with rfl | rfl
  · rw [cpow_zero]; simp
  · rw [cpow_one, oddC_herm Z t hn i.2, oddC_sq Z t hn i.2]

omit hn in
/-- Each Clifford power is homogeneous of its parity. -/
theorem cpow_isHom (e : ZMod 2) (i : QF Z t) : IsHom par e (cpow Z t e i) := by
  rcases cases_e e with rfl | rfl
  · rw [cpow_zero]; exact Algebra.Super.isHom_one
  · rw [cpow_one]; exact oddC_isHom Z t i.1

omit hn in
/-- Each Clifford power has algebraic entries. -/
theorem cpow_alg (e : ZMod 2) (i : QF Z t) : AlgMat (cpow Z t e i) := by
  rcases cases_e e with rfl | rfl
  · rw [cpow_zero]; exact ShiftClock.algMat_one
  · rw [cpow_one]; exact oddC_alg Z t i.1

/-- A Clifford power supercommutes with the slot unitaries. -/
theorem cpow_slotU (e : ZMod 2) (i : QF Z t) (h : G.D) :
    cpow Z t e i * slotU Z t G h =
      Algebra.Super.sgn (e * G.deg h) • (slotU Z t G h * cpow Z t e i) := by
  rcases cases_e e with rfl | rfl
  · simp [cpow_zero, Algebra.Super.sgn_zero]
  · rw [cpow_one, one_mul]; exact oddC_slotU Z t G hn i.2 h

/-- Clifford powers at different generators supercommute. -/
theorem cpow_comm (e e' : ZMod 2) {i j : QF Z t} (hij : i ≠ j) :
    cpow Z t e i * cpow Z t e' j = Algebra.Super.sgn (e * e') • (cpow Z t e' j * cpow Z t e i) := by
  have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  rcases cases_e e with rfl | rfl <;> rcases cases_e e' with rfl | rfl <;>
    simp only [cpow_zero, cpow_one, mul_zero, mul_one, Algebra.Super.sgn_zero,
      Algebra.Super.sgn_one, one_smul, Matrix.one_mul, neg_one_smul]
  exact oddC_anticomm Z t hn j.2 hij' i.2

/-- Clifford powers at one generator multiply by adding exponents. -/
theorem cpow_mul_same (e e' : ZMod 2) (i : QF Z t) :
    cpow Z t e i * cpow Z t e' i = cpow Z t (e + e') i := by
  rcases cases_e e with rfl | rfl <;> rcases cases_e e' with rfl | rfl <;>
    simp only [cpow_zero, cpow_one, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]
  rw [show (1 + 1 : ZMod 2) = 0 by decide, cpow_zero, oddC_sq Z t hn i.2]

/-! ### Ordered monomials -/


omit hn in
/-- The empty Clifford monomial is the identity. -/
theorem cmono_zero : cmono Z t 0 = 1 :=
  prod_eq_one _ _ fun _ => by simp [cpow_zero]

/-- Each Clifford monomial is unitary. -/
theorem cmono_unitary (b : QF Z t → ZMod 2) : (cmono Z t b)ᴴ * cmono Z t b = 1 :=
  prod_unitary _ _ fun _ => cpow_unitary Z t hn _ _

omit hn in
/-- The Clifford monomial of a bit pattern is homogeneous of the summed degree. -/
theorem cmono_isHom (b : QF Z t → ZMod 2) : IsHom par (∑ i, b i) (cmono Z t b) := by
  have := prod_isHom _ (fun k => cpow Z t (b ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k)) (fun k => b ((Fintype.equivFin (QF Z t)).symm k))
    fun _ => cpow_isHom Z t _ _
  rwa [Equiv.sum_comp (Fintype.equivFin (QF Z t)).symm b] at this

omit hn in
/-- Each Clifford monomial has algebraic entries. -/
theorem cmono_alg (b : QF Z t → ZMod 2) : AlgMat (cmono Z t b) :=
  LabelledProd.prod_algMat _ _ fun _ => cpow_alg Z t _ _

/-- A Clifford monomial supercommutes with the slot unitaries with the parity of its degree. -/
theorem cmono_slotU (b : QF Z t → ZMod 2) (h : G.D) :
    cmono Z t b * slotU Z t G h =
      Algebra.Super.sgn ((∑ i, b i) * G.deg h) • (slotU Z t G h * cmono Z t b) := by
  have := prod_supercomm (x := slotU Z t G h) (q := G.deg h) _
    (fun k => cpow Z t (b ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k)) (fun k => b ((Fintype.equivFin (QF Z t)).symm k))
    fun _ => cpow_slotU Z t G hn _ _ h
  rwa [Equiv.sum_comp (Fintype.equivFin (QF Z t)).symm b] at this

/-- Two Clifford monomials multiply to a nonzero multiple of the monomial of the sum. -/
theorem cmono_mul (b b' : QF Z t → ZMod 2) :
    ∃ s : ℂ, s ≠ 0 ∧ cmono Z t b * cmono Z t b' = s • cmono Z t (b + b') := by
  obtain ⟨s, s0, hs⟩ := prod_mul_prod _ (fun k => cpow Z t (b ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k))
    (fun k => cpow Z t (b' ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k)) (fun k j hjk => by
      have hne : (Fintype.equivFin (QF Z t)).symm k ≠ (Fintype.equivFin (QF Z t)).symm j := fun h => (ne_of_gt hjk) ((Fintype.equivFin (QF Z t)).symm.injective h)
      refine ⟨_, ?_, cpow_comm Z t hn _ _ hne⟩
      unfold Algebra.Super.sgn; split_ifs <;> norm_num)
  refine ⟨s, s0, ?_⟩
  unfold cmono
  rw [hs]
  simp only [cpow_mul_same Z t hn, Pi.add_apply]

/-- A monomial moved past one of its generators. -/
theorem cmono_oddC (b : QF Z t → ZMod 2) (i : QF Z t) (hi : b i = 1) :
    cmono Z t b * oddC Z t i.1 =
      Algebra.Super.sgn ((∑ j, b j) + 1) • (oddC Z t i.1 * cmono Z t b) := by
  have h := prod_supercomm (x := oddC Z t i.1) (q := 1) _
    (fun k => cpow Z t (b ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k))
    (fun k => if (Fintype.equivFin (QF Z t)).symm k = i then 0 else b ((Fintype.equivFin (QF Z t)).symm k)) (fun k => by
      by_cases hk : (Fintype.equivFin (QF Z t)).symm k = i
      · rw [ite_of hk, zero_mul, Algebra.Super.sgn_zero, one_smul]
        simp only [hk, hi, cpow_one]
      · rw [ite_of_not hk, ← cpow_one, cpow_comm Z t hn _ _ hk, mul_one])
  have hsum : ∑ k, (if (Fintype.equivFin (QF Z t)).symm k = i then (0 : ZMod 2)
      else b ((Fintype.equivFin (QF Z t)).symm k)) = (∑ j, b j) + 1 := by
    rw [Equiv.sum_comp (Fintype.equivFin (QF Z t)).symm (fun j => if j = i then (0 : ZMod 2) else b j)]
    have e : ∀ j, (if j = i then (0 : ZMod 2) else b j) = b j + (if j = i then 1 else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [hi, ite_of rfl, ite_of rfl]; decide
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rwa [mul_one, hsum] at h

/-! ### The basis -/

/-- Each slot basis element is unitary. -/
theorem slotBasis_unitary (g : G.D × (QF Z t → ZMod 2)) :
    (slotBasisU Z t G g)ᴴ * slotBasisU Z t G g = 1 := by
  unfold slotBasisU
  rw [conjTranspose_mul, show (cmono Z t g.2)ᴴ * (slotU Z t G g.1)ᴴ * (slotU Z t G g.1 * cmono Z t g.2) =
      (cmono Z t g.2)ᴴ * ((slotU Z t G g.1)ᴴ * slotU Z t G g.1) * cmono Z t g.2 by
    simp only [Matrix.mul_assoc], slotU_unitary Z t G hn, Matrix.mul_one, cmono_unitary Z t hn]

/-- The slot basis is a projective group basis: products are multiples of the basis element of the
    sum. -/
theorem slotBasis_law (g h : G.D × (QF Z t → ZMod 2)) :
    ∃ c : ℂ, slotBasisU Z t G g * slotBasisU Z t G h = c • slotBasisU Z t G (g + h) := by
  obtain ⟨κ, hκ⟩ := slotU_law Z t G hn g.1 h.1
  obtain ⟨s, -, hs⟩ := cmono_mul Z t hn g.2 h.2
  refine ⟨Algebra.Super.sgn ((∑ i, g.2 i) * G.deg h.1) * κ * s, ?_⟩
  unfold slotBasisU
  rw [show slotU Z t G g.1 * cmono Z t g.2 * (slotU Z t G h.1 * cmono Z t h.2) =
      slotU Z t G g.1 * (cmono Z t g.2 * slotU Z t G h.1) * cmono Z t h.2 by simp only [Matrix.mul_assoc],
    cmono_slotU Z t G hn, Matrix.mul_smul, Matrix.smul_mul,
    show slotU Z t G g.1 * (slotU Z t G h.1 * cmono Z t g.2) * cmono Z t h.2 =
      (slotU Z t G g.1 * slotU Z t G h.1) * (cmono Z t g.2 * cmono Z t h.2) by simp only [Matrix.mul_assoc],
    hκ, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, Prod.fst_add, Prod.snd_add]

/-- Every slot basis element other than the identity has trace zero. -/
theorem slotBasis_trace {g : G.D × (QF Z t → ZMod 2)} (hg : g ≠ 0) : trace (slotBasisU Z t G g) = 0 := by
  classical
  by_cases hb : g.2 = 0
  · have h1 : g.1 ≠ 0 := fun h => hg (Prod.ext h hb)
    unfold slotBasisU
    rw [hb, cmono_zero, Matrix.mul_one]
    exact slotU_trace Z t G hn h1
  · obtain ⟨i, hi⟩ : ∃ i, g.2 i = 1 := by
      by_contra hno
      push Not at hno
      apply hb
      funext i
      rcases cases_e (g.2 i) with h | h
      · exact h
      · exact absurd h (hno i)
    have hhom : IsHom par (G.deg g.1 + ∑ j, g.2 j) (slotBasisU Z t G g) :=
      (slotU_isHom Z t G hn g.1).mul (cmono_isHom Z t g.2)
    rcases cases_e (G.deg g.1 + ∑ j, g.2 j) with he | he
    · -- even: `c_i` anticommutes with the basis element
      set X := slotBasisU Z t G g
      have hUc : slotU Z t G g.1 * oddC Z t i.1 =
          Algebra.Super.sgn (G.deg g.1) • (oddC Z t i.1 * slotU Z t G g.1) := by
        rw [oddC_slotU Z t G hn i.2, smul_smul, Algebra.Super.sgn_mul_self, one_smul]
      have hcX : X * oddC Z t i.1 = -(oddC Z t i.1 * X) := by
        calc X * oddC Z t i.1 = slotU Z t G g.1 * (cmono Z t g.2 * oddC Z t i.1) := by
              simp only [X, slotBasisU, Matrix.mul_assoc]
          _ = Algebra.Super.sgn ((∑ j, g.2 j) + 1) •
                ((slotU Z t G g.1 * oddC Z t i.1) * cmono Z t g.2) := by
              rw [cmono_oddC Z t hn g.2 i hi, Matrix.mul_smul, ← Matrix.mul_assoc]
          _ = (Algebra.Super.sgn ((∑ j, g.2 j) + 1) * Algebra.Super.sgn (G.deg g.1)) •
                (oddC Z t i.1 * X) := by
              rw [hUc, Matrix.smul_mul, smul_smul]
              simp only [X, slotBasisU, Matrix.mul_assoc]
          _ = -(oddC Z t i.1 * X) := by
              rw [← Algebra.Super.sgn_add, show (∑ j, g.2 j) + 1 + G.deg g.1 =
                (G.deg g.1 + ∑ j, g.2 j) + 1 by ring, he, zero_add, Algebra.Super.sgn_one,
                neg_one_smul]
      have hsq := oddC_sq Z t hn i.2
      have : trace X = -trace X := by
        calc trace X = trace (X * oddC Z t i.1 * oddC Z t i.1) := by
              rw [Matrix.mul_assoc, hsq, Matrix.mul_one]
          _ = trace (oddC Z t i.1 * (X * oddC Z t i.1)) := by rw [trace_mul_comm]
          _ = -trace X := by
              rw [hcX, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc, hsq, Matrix.one_mul]
      have h2 : (2 : ℂ) * trace X = 0 := by rw [two_mul]; nth_rw 1 [this]; ring
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · exact Algebra.Super.trace_eq_zero_of_odd (he ▸ hhom)

/-- **The labelled slot basis is a projective group basis.** -/
theorem slotBasis_isProjective :
    IsProjectiveBasis par (slotBasisU Z t G) (slotBasisDeg Z t G) where
  unitary := slotBasis_unitary Z t G hn
  unit := by
    unfold slotBasisU
    rw [show (0 : G.D × (QF Z t → ZMod 2)).1 = 0 from rfl, show (0 : G.D × (QF Z t → ZMod 2)).2 = 0 from rfl,
      slotU_zero Z t G hn, cmono_zero, Matrix.one_mul]
  homogeneous g a b hab :=
    ((slotU_isHom Z t G hn g.1).mul (cmono_isHom Z t g.2)) a b hab
  law := slotBasis_law Z t G hn
  orth g h hgh := by
    obtain ⟨c, hc⟩ := slotBasis_law Z t G hn g (h - g)
    rw [add_sub_cancel] at hc
    have hu := slotBasis_unitary Z t G hn g
    have key : slotBasisU Z t G (h - g) = c • ((slotBasisU Z t G g)ᴴ * slotBasisU Z t G h) := by
      rw [← Matrix.one_mul (slotBasisU Z t G (h - g)), ← hu, Matrix.mul_assoc, hc, Matrix.mul_smul]
    by_cases c0 : c = 0
    · rw [c0, zero_smul] at key
      have h1 : (1 : Matrix (Fin (Z.S'.spin (Z.factor t Z.rslot)))
          (Fin (Z.S'.spin (Z.factor t Z.rslot))) ℂ) = 0 := by
        rw [← slotBasis_unitary Z t G hn (h - g), key, Matrix.mul_zero]
      rw [← Matrix.mul_one ((slotBasisU Z t G g)ᴴ * slotBasisU Z t G h), h1, Matrix.mul_zero,
        trace_zero]
    · have e : (slotBasisU Z t G g)ᴴ * slotBasisU Z t G h = c⁻¹ • slotBasisU Z t G (h - g) := by
        rw [key, smul_smul, inv_mul_cancel₀ c0, one_smul]
      rw [e, trace_smul, slotBasis_trace Z t G hn (sub_ne_zero.mpr (Ne.symm hgh)), smul_zero]
  algebraic g a b :=
    ShiftClock.mem_algNum.mp (((slotU_alg Z t G hn g.1).mul (cmono_alg Z t g.2)) a b)

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
