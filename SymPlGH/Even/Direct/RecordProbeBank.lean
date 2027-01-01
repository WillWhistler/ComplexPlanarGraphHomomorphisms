module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Core.ProjectiveFrame

/-!
# The bank of the coherent probe rows from the finite rays of the doubled tests

Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary, Lemmas 12.7 and 14.35, and a
rank-one positive operator determines the line of `x`), Lemmas 14.36 and 14.37 (the coherent probe row `u_c`
over all child columns `b`, computed with one ledger) and Lemma 14.35 (FRT of the native family).

A row on the enlarged ports of Lemmas 14.36 and 14.37 collects the child rows at several columns: the corner argument
of the word-line bank gives each column separately, and the coherent row needs the finiteness of the
lines of the whole row. It follows from the finite rays of the doubled tests:

* `exists_bank_of_gramLines`: if the doubled rows `x x^*` of a set of rows lie on finitely many lines,
  the rows lie in a finite bank of lines (a nonzero column `x · conj (x q)` of `x x^*` is a multiple of
  `x`).
* `gramLines_of_rays`: if every doubled row is, up to a nonzero scalar, a fixed reindexing of a member
  of a set of functions with finitely many projective rays, the doubled rows lie on finitely many
  lines.
* `exists_bank_of_doubledRays`: the two together.
* `ratio_mem_of_bank`: in a bank, the ratio of the coefficients of two parts of a row on two
  representatives of the parts is one of finitely many numbers, fixed by the bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {K : Type} [Field K]

/-- **Rows whose doubled rows lie on finitely many lines lie in a finite bank** (Lemma 14.37). -/
theorem exists_bank_of_gramLines {ι : Type} [Fintype ι] (conj : K →+* K) (S : Set (ι → K))
    (F : Set (ι → ι → K)) (hF : F.Finite)
    (gram : ∀ x ∈ S, x ≠ 0 → ∃ Q ∈ F, ∃ l : K, ∀ p q, x p * conj (x q) = l * Q p q) :
    ∃ (n : ℕ) (rep : Fin n → ι → K), (∀ r, rep r ≠ 0) ∧ ∀ x ∈ S, InRowBank rep x := by
  classical
  have : Fintype F := hF.fintype
  obtain ⟨n, rep, hne, hrep⟩ := exists_bank_of_fintype (fun t : F × ι => fun p => (t.1 : ι → ι → K) p t.2)
  refine ⟨n, rep, hne, fun x hx => ?_⟩
  by_cases h0 : x = 0
  · exact Or.inl h0
  obtain ⟨Q, hQ, l, hl⟩ := gram x hx h0
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h0
  have hcq : conj (x q) ≠ 0 := (map_ne_zero conj).mpr hq
  have hx : x = (l / conj (x q)) • (fun p => Q p q) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq ⊢
    have := hl p q
    field_simp
    rw [← this]
  rw [hx]
  exact hrep (⟨Q, hQ⟩, q) _

/-- **Doubled rows read through members with finitely many rays lie on finitely many lines**
(Lemma 14.35, FRT of the native family, read at the bounded boundary of the doubled test). -/
theorem gramLines_of_rays {ι α : Type} (conj : K →+* K) (S : Set (ι → K)) (A : Set (α → K))
    (hA : (projectiveRay K '' A).Finite) (enc : ι × ι → α)
    (mem : ∀ x ∈ S, x ≠ 0 → ∃ f ∈ A, ∃ s : K, ∀ p q, x p * conj (x q) = s * f (enc (p,q))) :
    ∃ F : Set (ι → ι → K), F.Finite ∧
      ∀ x ∈ S, x ≠ 0 → ∃ Q ∈ F, ∃ l : K, ∀ p q, x p * conj (x q) = l * Q p q := by
  classical
  let pick : Submodule K (α → K) → (α → K) := fun ρ =>
    if h : ∃ g ∈ A, projectiveRay K g = ρ then Classical.choose h else 0
  refine ⟨(fun ρ => fun p q => pick ρ (enc (p,q))) '' (projectiveRay K '' A), hA.image _, ?_⟩
  intro x hx h0
  obtain ⟨f, hf, s, hs⟩ := mem x hx h0
  have hex : ∃ g ∈ A, projectiveRay K g = projectiveRay K f := ⟨f, hf, rfl⟩
  have hpick : pick (projectiveRay K f) = Classical.choose hex := by simp only [pick, dite_eq_left hex]
  set g := Classical.choose hex with hgdef
  have hg : projectiveRay K g = projectiveRay K f := (Classical.choose_spec hex).2
  have hfmem : f ∈ projectiveRay K g := by
    rw [hg]; exact Submodule.mem_span_singleton_self f
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hfmem
  refine ⟨fun p q => pick (projectiveRay K f) (enc (p,q)), ⟨projectiveRay K f, ⟨f, hf, rfl⟩, rfl⟩, s * t,
    fun p q => ?_⟩
  have hfe : f (enc (p,q)) = t * g (enc (p,q)) := by
    rw [← ht]; rfl
  rw [hs p q, hpick, hfe]
  ring

/-- **The bank of the coherent rows** (Lemma 14.37 with Lemma 14.36): rows whose doubled rows are, up to
a scalar, a fixed reindexing of members with finitely many rays lie in a finite bank of lines. -/
theorem exists_bank_of_doubledRays {ι α : Type} [Fintype ι] (conj : K →+* K) (S : Set (ι → K))
    (A : Set (α → K)) (hA : (projectiveRay K '' A).Finite) (enc : ι × ι → α)
    (mem : ∀ x ∈ S, x ≠ 0 → ∃ f ∈ A, ∃ s : K, ∀ p q, x p * conj (x q) = s * f (enc (p,q))) :
    ∃ (n : ℕ) (rep : Fin n → ι → K), (∀ r, rep r ≠ 0) ∧ ∀ x ∈ S, InRowBank rep x := by
  obtain ⟨F, hF, gram⟩ := gramLines_of_rays conj S A hA enc mem
  exact exists_bank_of_gramLines conj S F hF gram

end SymPlGH.Record.Direct
