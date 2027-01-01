module

public import SymPlGH.Evaluation.Odd.Selection.CutRestrict

/-!
# The sheets of a pad exchanged by unitaries commuting with a matching cut (Lemma 15.17 and Section 13)

See Lemma 15.17.

* `CutRepresentation.trace_adj_mul`, `CutRepresentation.eq_zero_of_mem_C`, `CutRepresentation.finrank_transport_C`:
  a cut representation preserves the trace form up to its scale on the grades, so it is injective on `C` and
  `dim (span of the represented grades) = dim C`;
* `Sheets`: projections `E_α` summing to the identity, exchanged transitively by unitaries `U_h`,
  `U_h E_α U_hᴴ = E_(h α)`. For `y` commuting with every `U_h`: `Tr(E_α y) · |I| = Tr y` (`Sheets.trace_mul_card`)
  and `y E_α = 0 → y = 0` (`Sheets.eq_zero_of_mul`);
* `Sheets.finrank_compress_C`: if the represented grades commute with every `U_h` and with `E_α`, the reading
  `y ↦ Jᴴ y J` on the sheet `E_α = J Jᴴ` is injective on their span, which keeps the dimension `dim C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped ComplexOrder

namespace CutRepresentation

variable {A : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)

/-- **The representation preserves the trace form up to its scale** on the grades. -/
theorem trace_adj_mul {g h : A.G} {x y : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) (hy : y ∈ A.part h) :
    ((R.ρ x)ᴴ * R.ρ y).trace = (R.scale : ℂ) * (xᴴ * y).trace := by
  rw [← R.map_star hx, ← R.map_mul (A.star_mem hx) hy, R.trace (A.mul_mem (A.star_mem hx) hy)]

theorem trace_adj_mul_C {y : Matrix A.ι A.ι ℂ} (hy : y ∈ A.C) :
    ((R.ρ y)ᴴ * R.ρ y).trace = (R.scale : ℂ) * (yᴴ * y).trace := by
  have hs := A.sum_gradeProj hy
  have e : ((R.ρ y)ᴴ * R.ρ y).trace = ∑ g, ∑ h, ((R.ρ (A.gradeProj g y))ᴴ * R.ρ (A.gradeProj h y)).trace := by
    conv_lhs => rw [← hs]
    rw [map_sum, conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have e' : (yᴴ * y).trace = ∑ g, ∑ h, ((A.gradeProj g y)ᴴ * A.gradeProj h y).trace := by
    conv_lhs => rw [← hs]
    rw [conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [e, e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => R.trace_adj_mul (A.gradeProj_mem g y) (A.gradeProj_mem h y)

/-- **The representation is injective on the span of the grades.** -/
theorem eq_zero_of_mem_C {y : Matrix A.ι A.ι ℂ} (hy : y ∈ A.C) (h0 : R.ρ y = 0) : y = 0 := by
  have h := R.trace_adj_mul_C hy
  rw [h0, Matrix.mul_zero, Matrix.trace_zero] at h
  have h2 : (yᴴ * y).trace = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left R.scale_ne_zero
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h2

theorem transport_C_eq_map : (A.transport R).C = A.C.map R.ρ := by
  change (⨆ g, (A.part g).map R.ρ) = (⨆ g, A.part g).map R.ρ
  rw [Submodule.map_iSup]

/-- **The span of the represented grades has the dimension of `C`.** -/
theorem finrank_transport_C : Module.finrank ℂ (A.transport R).C = Module.finrank ℂ A.C := by
  rw [transport_C_eq_map, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj fun a b hab => ?_
  have h : R.ρ ((a : Matrix A.ι A.ι ℂ) - b) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hab
  exact Subtype.ext (sub_eq_zero.mp (R.eq_zero_of_mem_C (Submodule.sub_mem _ a.2 b.2) h))

end CutRepresentation

/-- **Sheets exchanged by unitaries**: projections `E_α` of sum one and unitaries `U_h` with
`U_h E_α U_hᴴ = E_(h α)`, the action of the `h` on the sheets being transitive. -/
structure Sheets (κ : Type) [Fintype κ] [DecidableEq κ] where
  I : Type
  [finI : Fintype I]
  [decI : DecidableEq I]
  E : I → Matrix κ κ ℂ
  sum : ∑ α, E α = 1
  H : Type
  U : H → Matrix κ κ ℂ
  unitary : ∀ h, (U h)ᴴ * U h = 1
  act : H → I → I
  conj : ∀ h α, U h * E α * (U h)ᴴ = E (act h α)
  trans : ∀ α β, ∃ h, act h α = β

attribute [instance] Sheets.finI Sheets.decI

namespace Sheets

variable {κ : Type} [Fintype κ] [DecidableEq κ] (X : Sheets κ)

/-- The matrices commuting with every exchange. -/
def comm : Submodule ℂ (Matrix κ κ ℂ) where
  carrier := {y | ∀ h, X.U h * y = y * X.U h}
  add_mem' {x y} hx hy h := by
    change X.U h * (x + y) = (x + y) * X.U h
    rw [Matrix.mul_add, Matrix.add_mul, hx h, hy h]
  zero_mem' h := by rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' t y hy h := by
    change X.U h * (t • y) = (t • y) * X.U h
    rw [Matrix.mul_smul, Matrix.smul_mul, hy h]

theorem trace_eq {y : Matrix κ κ ℂ} (hy : y ∈ X.comm) (h : X.H) (α : X.I) :
    (X.E (X.act h α) * y).trace = (X.E α * y).trace := by
  rw [← X.conj h α]
  have hu : (X.U h)ᴴ * y * X.U h = y := by
    rw [Matrix.mul_assoc, ← hy h, ← Matrix.mul_assoc, X.unitary, Matrix.one_mul]
  calc (X.U h * X.E α * (X.U h)ᴴ * y).trace = (X.U h * (X.E α * (X.U h)ᴴ * y)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (X.E α * (X.U h)ᴴ * y * X.U h).trace := Matrix.trace_mul_comm _ _
    _ = (X.E α * ((X.U h)ᴴ * y * X.U h)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu]

/-- **The traces split evenly over the sheets** for a matrix commuting with the exchanges. -/
theorem trace_mul_card {y : Matrix κ κ ℂ} (hy : y ∈ X.comm) (α : X.I) :
    (X.E α * y).trace * (Fintype.card X.I : ℂ) = y.trace := by
  have e : ∀ β, (X.E β * y).trace = (X.E α * y).trace := fun β => by
    obtain ⟨h, rfl⟩ := X.trans α β
    exact X.trace_eq hy h α
  calc (X.E α * y).trace * (Fintype.card X.I : ℂ) = ∑ β, (X.E β * y).trace := by
        rw [Finset.sum_congr rfl fun β _ => e β, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = y.trace := by rw [← Matrix.trace_sum, ← Finset.sum_mul, X.sum, Matrix.one_mul]

/-- **A matrix commuting with the exchanges and vanishing on one sheet is zero.** -/
theorem eq_zero_of_mul {y : Matrix κ κ ℂ} (hy : y ∈ X.comm) {α : X.I} (h0 : y * X.E α = 0) : y = 0 := by
  have e : ∀ β, y * X.E β = 0 := fun β => by
    obtain ⟨h, rfl⟩ := X.trans α β
    rw [← X.conj h α]
    have : y * (X.U h * X.E α * (X.U h)ᴴ) = X.U h * (y * X.E α) * (X.U h)ᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hy h]; simp only [Matrix.mul_assoc]
    rw [this, h0, Matrix.mul_zero, Matrix.zero_mul]
  calc y = y * ∑ β, X.E β := by rw [X.sum, Matrix.mul_one]
    _ = 0 := by rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun β _ => e β

variable {A : MatchingCutAlgebra} (R : CutRepresentation A κ) {κ' : Type} [Fintype κ'] [DecidableEq κ']
  (J : Matrix κ κ' ℂ) (hJ : Jᴴ * J = 1) (α : X.I) (hJE : J * Jᴴ = X.E α)

include hJ hJE in
/-- **The reading on one sheet keeps the dimension of the span of the grades**, when the represented grades commute
with the exchanges and with the sheet. -/
theorem finrank_compress_C (hU : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ A.part g → R.ρ x ∈ X.comm)
    (hE : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ A.part g → X.E α * R.ρ x = R.ρ x * X.E α) :
    Module.finrank ℂ ((A.transport R).C.map (CutRepresentation.sheetCompress J)) = Module.finrank ℂ A.C := by
  have hEc : (A.transport R).C ≤ X.comm ⊓
      { carrier := {y | X.E α * y = y * X.E α}
        add_mem' := fun {a b} ha hb => by
          change X.E α * (a + b) = (a + b) * X.E α
          rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
        zero_mem' := by change X.E α * 0 = 0 * X.E α; rw [Matrix.mul_zero, Matrix.zero_mul]
        smul_mem' := fun t y hy => by
          change X.E α * (t • y) = (t • y) * X.E α
          rw [Matrix.mul_smul, Matrix.smul_mul, hy] } := by
    refine iSup_le fun g => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hU g x hx, hE g x hx⟩
  rw [← R.finrank_transport_C, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj fun a b hab => ?_
  set y := (a : Matrix κ κ ℂ) - (b : Matrix κ κ ℂ)
  have hy : y ∈ (A.transport R).C := Submodule.sub_mem _ a.2 b.2
  obtain ⟨hyU, hyE⟩ := hEc hy
  have h0 : Jᴴ * y * J = 0 := by
    have e : Jᴴ * (a : Matrix κ κ ℂ) * J = Jᴴ * (b : Matrix κ κ ℂ) * J := hab
    change Jᴴ * ((a : Matrix κ κ ℂ) - (b : Matrix κ κ ℂ)) * J = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, e, sub_self]
  have h1 : y * X.E α = 0 := by
    have hyE' : X.E α * y = y * X.E α := hyE
    have hEE : X.E α * X.E α = X.E α := by
      rw [← hJE, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
    calc y * X.E α = y * (X.E α * X.E α) := by rw [hEE]
      _ = X.E α * y * X.E α := by rw [← Matrix.mul_assoc, ← hyE']
      _ = J * (Jᴴ * y * J) * Jᴴ := by rw [← hJE]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  exact Subtype.ext (sub_eq_zero.mp (X.eq_zero_of_mul hyU h1))

end Sheets

end SymPlGH.Evaluation.Odd.Selection
