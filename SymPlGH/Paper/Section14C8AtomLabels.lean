module

public import SymPlGH.Paper.Section14C8SideAlgebra
public import SymPlGH.Evaluation.Structural.Fusion

/-!
# The labels of the atoms of the algebra of a side of `C₈`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides:
`𝒜 = span{I, X, X², X³}` has "the four labels `g ∈ ℤ/4` and the minimal projections `E_g` of rank two". For a family of
code atoms (orthogonal projections of one rank summing to the identity) whose span is `span{I, X, X², X³}` and which has
four atoms, every atom is one `E_g` (`atom_eq_Ec`); the label of an atom (`atomLabel`) is a bijection onto `ℤ/4`
(`atomLabel_bijective`), and the atom fixing the vector `1` has the label `0` (`atomLabel_vac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.Examples14 SymPlGH.Evaluation.Structural
open scoped Matrix

local notation "toC" => GaussianInt.toComplex

/-- The minimal projection `E_g = ¼ Σ_k i^{-gk} X^k`, in `ℂ`. -/
def Ec (g : ZMod 4) : Matrix (Fin 8) (Fin 8) ℂ := (1 / 4 : ℂ) • (Fg g).map toC

theorem map_toC_mul (A B : Matrix (Fin 8) (Fin 8) GaussianInt) : (A * B).map toC = A.map toC * B.map toC :=
  Matrix.map_mul

theorem Ec_mul (g h : ZMod 4) : Ec g * Ec h = if g = h then Ec g else 0 := by
  unfold Ec
  have hm := Fg_mul g h
  rw [Matrix.smul_mul, Matrix.mul_smul, ← map_toC_mul, hm, smul_smul]
  split_ifs with hgh
  · ext x y
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
    ring
  · ext x y
    simp

theorem Ec_trace (g : ZMod 4) : (Ec g).trace = 2 := by
  unfold Ec
  have ht := Fg_trace g
  rw [Matrix.trace_smul, show ((Fg g).map toC).trace = toC (Fg g).trace by
    simp [Matrix.trace, map_sum], ht, map_ofNat, smul_eq_mul]
  norm_num

theorem Ec_ne_zero (g : ZMod 4) : Ec g ≠ 0 := by
  intro h
  have := Ec_trace g
  rw [h, Matrix.trace_zero] at this
  norm_num at this

/-- The powers of `X` in the basis `E_g`: `4 X^k = Σ_g i^{gk} (4 E_g)`. -/
theorem Xk_fourier : ∀ k : Fin 4, (4 : GaussianInt) • Xk k = ∑ g : ZMod 4, ipZ (g * (k.val : ZMod 4)) • Fg g := by
  decide +kernel

theorem XC_eq (k : Fin 4) : XC k = ∑ g : ZMod 4, toC (ipZ (g * (k.val : ZMod 4))) • Ec g := by
  ext x y
  have hx := congrArg toC (congrFun (congrFun (Xk_fourier k) x) y)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum, map_ofNat] at hx
  simp only [XC, Ec, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc toC (Xk k x y) = (1 / 4) * (4 * toC (Xk k x y)) := by ring
    _ = (1 / 4) * ∑ g : ZMod 4, toC (ipZ (g * (k.val : ZMod 4))) * toC (Fg g x y) := by rw [hx]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring

variable (CA : CodeAtoms (Fin 8)) (hcode : CA.code = Submodule.span ℂ (Set.range XC)) (hcard : CA.s = 4)

include hcode in
theorem atom_mem_span (a : CA.A) : ∃ e : ZMod 4 → ℂ, CA.P a = ∑ g, e g • Ec g := by
  have mem : CA.P a ∈ Submodule.span ℂ (Set.range XC) := hcode ▸ CA.atom_mem a
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  refine ⟨fun g => ∑ k : Fin 4, c k * toC (ipZ (g * (k.val : ZMod 4))), ?_⟩
  rw [← hc]
  simp only [XC_eq, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

include hcode hcard in
/-- **Every atom is a minimal projection `E_g`.** -/
theorem atom_eq_Ec (a : CA.A) : ∃ g : ZMod 4, CA.P a = Ec g := by
  obtain ⟨e, he⟩ := atom_mem_span CA hcode a
  have mulE : ∀ h, CA.P a * Ec h = e h • Ec h := by
    intro h
    rw [he, Finset.sum_mul, Finset.sum_eq_single h]
    · rw [Matrix.smul_mul, Ec_mul, if_pos rfl]
    · intro g _ hg; rw [Matrix.smul_mul, Ec_mul, if_neg hg, smul_zero]
    · simp
  have idem : ∀ h, e h = 0 ∨ e h = 1 := by
    intro h
    have h1 : e h • Ec h = e h • (e h • Ec h) := by
      calc e h • Ec h = CA.P a * Ec h := (mulE h).symm
        _ = CA.P a * (CA.P a * Ec h) := by rw [← Matrix.mul_assoc, CA.idem]
        _ = CA.P a * (e h • Ec h) := by rw [mulE]
        _ = e h • (CA.P a * Ec h) := Matrix.mul_smul _ _ _
        _ = e h • (e h • Ec h) := by rw [mulE]
    have h2 : (e h * e h - e h) • Ec h = 0 := by rw [sub_smul, ← smul_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : e h * (e h - 1) = 0 := by rw [mul_sub, mul_one]; exact h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (sub_eq_zero.mp h4)
    · exact absurd h3 (Ec_ne_zero h)
  have hd : CA.d = 2 := by
    have := CA.dim
    rw [show Fintype.card CA.A = 4 from hcard, Fintype.card_fin] at this
    omega
  have tr : ∑ g, e g = 1 := by
    have t := CA.rank a
    rw [hd, he, Matrix.trace_sum] at t
    simp only [Matrix.trace_smul, Ec_trace, smul_eq_mul] at t
    rw [← Finset.sum_mul] at t
    push_cast at t
    linear_combination t / 2
  have hite : ∀ g, e g = if e g = 1 then 1 else 0 := by
    intro g; rcases idem g with h | h <;> simp [h]
  have card : (Finset.univ.filter fun g => e g = 1).card = 1 := by
    have : ∑ g, e g = ((Finset.univ.filter fun g => e g = 1).card : ℂ) := by
      conv_lhs => rw [Finset.sum_congr rfl fun g _ => hite g]
      rw [Finset.sum_boole]
    rw [tr] at this
    exact_mod_cast this.symm
  obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.mp card
  refine ⟨g₀, ?_⟩
  rw [he, Finset.sum_eq_single g₀]
  · have : e g₀ = 1 := by
      have : g₀ ∈ Finset.univ.filter fun g => e g = 1 := by rw [hg₀]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    rw [this, one_smul]
  · intro g _ hg
    have : e g ≠ 1 := fun h1 => hg (Finset.mem_singleton.mp (hg₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    rcases idem g with h | h
    · rw [h, zero_smul]
    · exact absurd h this
  · simp

include hcard in
theorem codeAtoms_d_eq_two : CA.d = 2 := by
  have := CA.dim
  rw [show Fintype.card CA.A = 4 from hcard, Fintype.card_fin] at this
  omega

/-- **The label of an atom**: the `g` with `P_a = E_g`. -/
def atomLabel (a : CA.A) : ZMod 4 := Classical.choose (atom_eq_Ec CA hcode hcard a)

theorem atom_eq_Ec_label (a : CA.A) : CA.P a = Ec (atomLabel CA hcode hcard a) :=
  Classical.choose_spec (atom_eq_Ec CA hcode hcard a)

theorem atomLabel_injective : Function.Injective (atomLabel CA hcode hcard) := by
  intro a b h
  by_contra hab
  have := CA.orth hab
  rw [atom_eq_Ec_label CA hcode hcard a, atom_eq_Ec_label CA hcode hcard b, h, Ec_mul, if_pos rfl] at this
  exact Ec_ne_zero _ this

theorem atomLabel_bijective : Function.Bijective (atomLabel CA hcode hcard) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨atomLabel_injective CA hcode hcard, by rw [show Fintype.card CA.A = 4 from hcard]; rfl⟩

theorem Fg_mulVec_one : ∀ g : Fin 4, ∀ x : Fin 8, (Fg g *ᵥ fun _ => 1) x = if g = 0 then 4 else 0 := by
  decide +kernel

theorem Ec_mulVec_one (g : ZMod 4) (x : Fin 8) :
    (Ec g *ᵥ fun _ => (1 : ℂ)) x = if g = 0 then 1 else 0 := by
  have h := congrArg toC (Fg_mulVec_one g x)
  simp only [Matrix.mulVec, dotProduct, mul_one, map_sum] at h
  simp only [Ec, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_one,
    ← Finset.mul_sum, h]
  split_ifs <;> simp [map_ofNat]

/-- **The atom fixing `1` is `E₀`.** -/
theorem atomLabel_vac : atomLabel CA hcode hcard CA.vac = 0 := by
  have h := congrFun CA.unit 0
  rw [atom_eq_Ec_label CA hcode hcard, Ec_mulVec_one] at h
  by_contra hne
  rw [if_neg hne] at h
  exact zero_ne_one h

end SymPlGH.Paper.RouteC8
