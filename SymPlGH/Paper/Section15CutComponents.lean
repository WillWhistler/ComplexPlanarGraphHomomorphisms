module

public import SymPlGH.Evaluation.Odd.Selection.MatchingCutComponent
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# The unit components of a matching cut

The unit components of a matching cut `A` are the minimal nonzero central self-adjoint idempotents of its vacuum
(`MatchingCutAlgebra.IsComponent`). They are the grade orbits of the blocks of the vacuum.

* `Comp A`: the components, a finite type (`Comp.finite`: they are linearly independent);
* `comp_mul_ne`: two different components are orthogonal; `exists_isComponent_le`: every nonzero central
  self-adjoint idempotent of the vacuum lies over a component; `comp_sum`: **the components sum to the unit**;
* `comp_commute`: a component commutes with every grade;
* `compR`, `compV`: an isometry `v` onto the range of a component, `vᴴ v = 1`, `v vᴴ = e`; `compCut A κ`: **the
  matching cut on the component** (`cutAt`), which has one common unit component (`compCut_factor`);
* `decomp`: every element of a grade is the sum of its compressions to the components;
  `centralVac_eq_sum`: a central element of the vacuum is a combination of the components.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- **The unit components of a matching cut.** -/
def Comp : Type := {e : Matrix A.ι A.ι ℂ // A.IsComponent e}

noncomputable instance : DecidableEq (Comp A) := Classical.decEq _

variable {A}

/-- A component commutes with every grade. -/
theorem comp_commute (κ : Comp A) {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    κ.1 * x = x * κ.1 :=
  κ.2.vac.2 g x hx

/-- **Two different components are orthogonal.** -/
theorem comp_mul_ne {e f : Matrix A.ι A.ι ℂ} (he : A.IsComponent e) (hf : A.IsComponent f) (hne : e ≠ f) :
    e * f = 0 := by
  have hc : f * e = e * f := he.comm hf.vac
  have hv : A.CentralVac (e * f) := he.vac.mul hf.vac
  have hs : (e * f)ᴴ = e * f := by rw [conjTranspose_mul, hf.sa, he.sa, hc]
  have hi : e * f * (e * f) = e * f := by
    calc e * f * (e * f) = e * (f * e) * f := by simp only [Matrix.mul_assoc]
      _ = e * e * (f * f) := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = e * f := by rw [he.idem, hf.idem]
  have hbe : e * f * e = e * f := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, he.idem]
  have hbf : e * f * f = e * f := by rw [Matrix.mul_assoc, hf.idem]
  rcases he.min _ hv hs hi hbe with h0 | h1
  · exact h0
  · rcases hf.min _ hv hs hi hbf with h0' | h1'
    · exact h0'
    · exact absurd (h1.symm.trans h1') hne

theorem comp_mul (κ κ' : Comp A) : κ.1 * κ'.1 = if κ = κ' then κ.1 else 0 := by
  by_cases h : κ = κ'
  · subst h; rw [ite_eq_left rfl, κ.2.idem]
  · rw [ite_eq_right h]
    exact comp_mul_ne κ.2 κ'.2 fun e => h (Subtype.ext e)

/-- The components are linearly independent. -/
theorem comp_linearIndependent : LinearIndependent ℂ (fun κ : Comp A => κ.1) := by
  rw [linearIndependent_iff']
  intro s t hs κ hκ
  have h := congrArg (· * κ.1) hs
  simp only [Finset.sum_mul, Matrix.smul_mul, comp_mul, smul_ite, smul_zero] at h
  rw [Finset.sum_ite_eq' s κ, ite_eq_left hκ, Matrix.zero_mul] at h
  exact (smul_eq_zero.mp h).resolve_right κ.2.ne

instance Comp.finite : Finite (Comp A) := comp_linearIndependent.finite_of_isNoetherian

noncomputable instance : Fintype (Comp A) := Fintype.ofFinite _

/-- **Every nonzero central self-adjoint idempotent of the vacuum lies over a component.** -/
theorem exists_isComponent_le {e : Matrix A.ι A.ι ℂ} (hv : A.CentralVac e) (hs : eᴴ = e) (hi : e * e = e)
    (hne : e ≠ 0) : ∃ f, A.IsComponent f ∧ f * e = f := by
  suffices H : ∀ n : ℕ, ∀ e : Matrix A.ι A.ι ℂ, Module.finrank ℂ (A.vacBelow e) = n → A.CentralVac e →
      eᴴ = e → e * e = e → e ≠ 0 → ∃ f, A.IsComponent f ∧ f * e = f from H _ e rfl hv hs hi hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn hv hs hi hne
    by_cases hmin : ∀ f, A.CentralVac f → fᴴ = f → f * f = f → f * e = f → f = 0 ∨ f = e
    · exact ⟨e, ⟨hv, hs, hi, hne, hmin⟩, hi⟩
    · push Not at hmin
      obtain ⟨f, hfv, hfs, hfi, hfe, hf0, hfne⟩ := hmin
      have hef : e * f = f := by
        have h := congrArg conjTranspose hfe
        rwa [conjTranspose_mul, hs, hfs] at h
      have hlt : A.vacBelow f < A.vacBelow e := by
        refine lt_of_le_of_ne (fun z hz => ⟨hz.1, ?_⟩) (fun h => ?_)
        · rw [← hz.2, ← Matrix.mul_assoc, hef]
        · have he : e ∈ A.vacBelow f := h ▸ (⟨hv, hi⟩ : e ∈ A.vacBelow e)
          exact hfne (hfe.symm.trans he.2)
      obtain ⟨g, hg, hgf⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) f rfl hfv hfs hfi hf0
      exact ⟨g, hg, by rw [← hgf, Matrix.mul_assoc, hfe]⟩

theorem centralVac_zero : A.CentralVac 0 := by
  have h := centralVac_one.smul (A := A) 0
  rwa [zero_smul] at h

theorem centralVac_sum {κ : Type} (s : Finset κ) (z : κ → Matrix A.ι A.ι ℂ) (hz : ∀ k, A.CentralVac (z k)) :
    A.CentralVac (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact centralVac_zero
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact (hz k).add ih

/-- **The components sum to the unit.** -/
theorem comp_sum : ∑ κ : Comp A, κ.1 = 1 := by
  set s := ∑ κ : Comp A, κ.1 with hsdef
  have hκs : ∀ κ : Comp A, κ.1 * s = κ.1 := fun κ => by
    rw [hsdef, Finset.mul_sum]
    simp only [comp_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsv : A.CentralVac s := centralVac_sum _ _ fun κ => κ.2.vac
  have hss : sᴴ = s := by
    rw [hsdef, conjTranspose_sum]
    exact Finset.sum_congr rfl fun κ _ => κ.2.sa
  have hsi : s * s = s := by
    show (∑ κ : Comp A, κ.1) * s = s
    rw [Finset.sum_mul]
    simp only [hκs]
    exact hsdef.symm
  by_contra hne
  have hf0 : 1 - s ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have hfv : A.CentralVac (1 - s) := by
    have h := centralVac_one.add (hsv.smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  have hfs : (1 - s)ᴴ = 1 - s := by rw [conjTranspose_sub, conjTranspose_one, hss]
  have hfi : (1 - s) * (1 - s) = 1 - s := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsi,
      sub_self, sub_zero]
  obtain ⟨g, hg, hgf⟩ := exists_isComponent_le hfv hfs hfi hf0
  have h1 : g * s = g := by
    have := hκs ⟨g, hg⟩
    exact this
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_self] at hgf
  exact hg.ne hgf.symm

/-! ### The cut on a component -/

theorem exists_compV (κ : Comp A) : ∃ (r : ℕ) (v : Matrix A.ι (Fin r) ℂ), vᴴ * v = 1 ∧ v * vᴴ = κ.1 :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection κ.1 κ.2.sa κ.2.idem

/-- The dimension of the range of a component. -/
def compR (κ : Comp A) : ℕ := Classical.choose (exists_compV κ)

/-- **An isometry onto the range of a component.** -/
def compV (κ : Comp A) : Matrix A.ι (Fin (compR κ)) ℂ := Classical.choose (Classical.choose_spec (exists_compV κ))

theorem compV_iso (κ : Comp A) : (compV κ)ᴴ * compV κ = 1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_compV κ))).1

theorem compV_proj (κ : Comp A) : compV κ * (compV κ)ᴴ = κ.1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_compV κ))).2

variable (A) in
/-- **The matching cut on a unit component**: the grades compressed to the range of the component. -/
def compCut (κ : Comp A) : MatchingCutAlgebra := cutAt A κ.2.vac (compV_iso κ) (compV_proj κ)

/-- **The matching cut on a unit component has one common unit component.** -/
theorem compCut_factor (κ : Comp A) : (compCut A κ).Factor := cutAt_factor κ.2 (compV_iso κ) (compV_proj κ)

theorem compCut_ι (κ : Comp A) : (compCut A κ).ι = Fin (compR κ) := rfl

theorem compCut_part (κ : Comp A) (g : A.G) :
    (compCut A κ).part g = (A.part g).map (compressLin (compV κ)) := rfl

/-- **An element of a grade is the sum of its compressions to the components.** -/
theorem decomp {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    x = ∑ κ : Comp A, compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ := by
  have e : ∀ κ : Comp A, compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ = κ.1 * x := fun κ => by
    calc compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ
        = (compV κ * (compV κ)ᴴ) * x * (compV κ * (compV κ)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = κ.1 * x * κ.1 := by rw [compV_proj]
      _ = κ.1 * x := by rw [Matrix.mul_assoc, ← comp_commute κ hx, ← Matrix.mul_assoc, κ.2.idem]
  simp only [e]
  rw [← Finset.sum_mul, comp_sum, Matrix.one_mul]

/-- **A central element of the vacuum is a combination of the components.** -/
theorem centralVac_eq_sum {z : Matrix A.ι A.ι ℂ} (hz : A.CentralVac z) :
    ∃ t : Comp A → ℂ, z = ∑ κ, t κ • κ.1 := by
  have h : ∀ κ : Comp A, ∃ t : ℂ, κ.1 * z = t • κ.1 := fun κ =>
    κ.2.eq_smul (κ.2.vac.mul hz) (by rw [← Matrix.mul_assoc, κ.2.idem])
  refine ⟨fun κ => Classical.choose (h κ), ?_⟩
  calc z = (∑ κ : Comp A, κ.1) * z := by rw [comp_sum, Matrix.one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun κ _ => Classical.choose_spec (h κ)

end SymPlGH.Paper.Section15
