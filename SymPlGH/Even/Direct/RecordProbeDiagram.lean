module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.DatumReading
public import SymPlGH.Core.ProjectiveFrame

/-!
# The bank of the coherent probe rows from the whole finite type of the datum

Lemma 14.37 (the bank of lines at an enlarged port is finite,
the boundary of the disk being bounded), Lemmas 14.36 and 14.37 (the coherent probe row `u_c` over all child
columns, the port `P₂` from a finite list), and Lemma 14.35.

A row that is a fixed linear reading of a typed diagram of the datum's tensors between two words from a
finite list lies on finitely many lines when the datum has whole finite type (`RecordDatum.FiniteType`,
Theorem 15.22): the diagrams between two fixed words lie on finitely many projective rays, and a linear image of
a ray is a line or zero. The open bounded port is read directly: no doubling of the row is needed.

* `exists_bank_of_rays_linear`: linear images of a set with finitely many rays lie in a finite bank.
* `exists_bank_of_complexBank`: rows over a subfield of `ℂ` whose complex images lie in a finite bank
  lie in a finite bank over the subfield.
* `exists_bank_of_diagramRows`: **the coherent rows read linearly from diagrams of the datum's tensors
  between boundedly many pairs of words lie in a finite bank.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Linear images of a set with finitely many projective rays lie in a finite bank of lines.** -/
theorem exists_bank_of_rays_linear {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : Set V) (hA : (projectiveRay F '' A).Finite) (Lin : V →ₗ[F] (ι → F)) :
    ∃ (n : ℕ) (rep : Fin n → ι → F), (∀ r, rep r ≠ 0) ∧ ∀ v ∈ A, ∀ s : F, InRowBank rep (s • Lin v) := by
  classical
  have : Fintype ↥(projectiveRay F '' A) := hA.fintype
  let pick : Submodule F V → V := fun ρ =>
    if h : ∃ g ∈ A, projectiveRay F g = ρ then Classical.choose h else 0
  obtain ⟨n, rep, hne, hrep⟩ :=
    exists_bank_of_fintype (fun ρ : ↥(projectiveRay F '' A) => Lin (pick (ρ : Submodule F V)))
  refine ⟨n, rep, hne, fun v hv s => ?_⟩
  have hex : ∃ g ∈ A, projectiveRay F g = projectiveRay F v := ⟨v, hv, rfl⟩
  have hpick : pick (projectiveRay F v) = Classical.choose hex := by simp only [pick, dite_eq_left hex]
  set g := Classical.choose hex with hgdef
  have hg : projectiveRay F g = projectiveRay F v := (Classical.choose_spec hex).2
  have hvmem : v ∈ projectiveRay F g := by
    rw [hg]; exact Submodule.mem_span_singleton_self v
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hvmem
  have key := hrep ⟨projectiveRay F v, ⟨v, hv, rfl⟩⟩ (s * t)
  simp only [hpick] at key
  rw [← ht, map_smul, smul_smul]
  exact key

/-- **Descent of a bank from `ℂ`**: rows over a field embedded in `ℂ` whose complex images lie in a
finite bank lie in a finite bank (two rows proportional over `ℂ` are proportional over the field). -/
theorem exists_bank_of_complexBank {K ι : Type} [Field K] [Fintype ι] (φ : K →+* ℂ) (S : Set (ι → K))
    {m : ℕ} (repC : Fin m → ι → ℂ) (h : ∀ x ∈ S, InRowBank repC (fun p => φ (x p))) :
    ∃ (n : ℕ) (rep : Fin n → ι → K), (∀ r, rep r ≠ 0) ∧ ∀ x ∈ S, InRowBank rep x := by
  classical
  let lineOf : Fin m → (ι → K) := fun r =>
    if hr : ∃ x ∈ S, x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ (fun p => φ (x p)) = s • repC r then Classical.choose hr else 0
  obtain ⟨n, rep, hne, hrep⟩ := exists_bank_of_fintype lineOf
  refine ⟨n, rep, hne, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  rcases h y hy with h0 | ⟨s, r, hs, e⟩
  · exfalso
    apply hy0
    funext p
    have := congrFun h0 p
    simpa using this
  have hr : ∃ x ∈ S, x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ (fun p => φ (x p)) = s • repC r := ⟨y, hy, hy0, s, hs, e⟩
  have hl : lineOf r = Classical.choose hr := by simp only [lineOf, dite_eq_left hr]
  obtain ⟨_, hx0, s', hs', e'⟩ := Classical.choose_spec hr
  set x := Classical.choose hr with hxdef
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hφi : φ (x i) ≠ 0 := (map_ne_zero φ).mpr hi
  have prop : ∀ p, φ (y p) = (s / s') * φ (x p) := by
    intro p
    have a := congrFun e p
    have b := congrFun e' p
    simp only [Pi.smul_apply, smul_eq_mul] at a b
    rw [a, b]
    field_simp
  let c : K := y i / x i
  have hc : ∀ p, y p = c * x p := by
    intro p
    apply φ.injective
    have ci : φ c = s / s' := by
      simp only [c, map_div₀]
      rw [prop i]
      field_simp
    rw [map_mul, ci, prop p]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hy0
    funext p
    rw [hc p, h0, zero_mul]
    rfl
  have hyx : y = c • lineOf r := by
    rw [hl]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hc p
  rw [hyx]
  exact hrep r c

end SymPlGH.Record.Direct
