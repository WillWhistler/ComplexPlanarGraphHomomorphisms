module

public import SymPlGH.Evaluation.Parity.Export
public import SymPlGH.Problem.CommonPresentationField
public import SymPlGH.Problem.ConjugateClosedPresentation
public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Util.SharedFacts

/-!
# One exact field for the two reductions of the even case

See Section 16. The ordinary edge `M`, the sorted edge
`B(x, α) = β_x² Λ(i(x), α)`, the phases `β`, the core `S` and the
regular block `Λ` are read in one exact field closed under complex
conjugation, into which both coefficient fields embed compatibly with
their complex embeddings (`exists_commonConjugateField`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.Statement (conjugateClosedQbarField_mem qbarEmbed_surjective_on_algebraic)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Matrix BigOperators

/-- Two exact fields and finitely many algebraic numbers lie in one exact
field with a conjugation, all complex embeddings compatible. -/
theorem exists_commonConjugateField (F₁ F₂ : ExactFieldPresentation) {A : Type} [Fintype A]
    (v : A → ℂ) (algebraic : ∀ a, IsAlgebraic ℚ (v a)) :
    ∃ (E : ExactFieldPresentation) (ι₁ : F₁.K →ₐ[ℚ] E.K) (ι₂ : F₂.K →ₐ[ℚ] E.K) (w : A → E.K)
      (conj : E.K →+* E.K),
      (∀ x, E.complexEmbedding (ι₁ x) = F₁.complexEmbedding x) ∧
      (∀ x, E.complexEmbedding (ι₂ x) = F₂.complexEmbedding x) ∧
      (∀ a, E.complexEmbedding (w a) = v a) ∧
      (∀ x, E.complexEmbedding (conj x) = star (E.complexEmbedding x)) := by
  classical
  choose root hroot using fun a =>
    qbarEmbed_surjective_on_algebraic qbarComplexEmbedding (v a) (algebraic a)
  let constants : Finset Qbar :=
    (F₁.extensionConstants ∪ F₂.extensionConstants) ∪ Finset.univ.image root
  let E := conjugateClosedExactField constants
  let ι₁ := F₁.intoGenerated constants
    (Finset.subset_union_left.trans Finset.subset_union_left)
  let ι₂ := F₂.intoGenerated constants
    (Finset.subset_union_right.trans Finset.subset_union_left)
  let w : A → E.K := fun a => ⟨root a, conjugateClosedQbarField_mem constants _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))⟩
  refine ⟨E, ι₁, ι₂, w, conjugateClosedExactFieldConj constants, fun x => ?_, fun x => ?_,
    fun a => hroot a, fun x => conjugateClosedExactFieldConj_complex constants x⟩
  · change qbarComplexEmbedding (E.intoQbar (ι₁ x)) = qbarComplexEmbedding (F₁.intoQbar x)
    rw [F₁.intoGenerated_intoQbar]
  · change qbarComplexEmbedding (E.intoQbar (ι₂ x)) = qbarComplexEmbedding (F₂.intoQbar x)
    rw [F₂.intoGenerated_intoQbar]

/-- The data of the even case read in one exact field `E`: embeddings of
the ordinary and the sorted coefficient fields, a conjugation, and the
phases `β`, the core `S` and the regular block `Λ` (`phase`, `core`,
`block`; Section 16), each with its complex reading. -/
structure EvenField {q : ℕ} (P : Presentation q) (L : OrdLift P) (F : ExactFieldPresentation)
    (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) where
  E : ExactFieldPresentation
  ιP : P.field.K →ₐ[ℚ] E.K
  ιF : F.K →ₐ[ℚ] E.K
  conj : E.K →+* E.K
  phase : Fin q → E.K
  core : Matrix (Fin L.order) (Fin L.order) E.K
  block : Matrix (Fin L.order) (Fin L.order) E.K
  readP : ∀ x, E.complexEmbedding (ιP x) = P.field.complexEmbedding x
  readF : ∀ x, E.complexEmbedding (ιF x) = F.complexEmbedding x
  readConj : ∀ x, E.complexEmbedding (conj x) = star (E.complexEmbedding x)
  readPhase : ∀ x, E.complexEmbedding (phase x) = L.rowPhase x
  readCore : ∀ a b, E.complexEmbedding (core a b) = L.core a b
  readBlock : ∀ a b, E.complexEmbedding (block a b) = Λ a b

/-- Roots of unity are algebraic. -/
alias isAlgebraic_of_pow_eq_one' := SymPlGH.Shared.isAlgebraic_of_torsion

/-- Every class of an ordinary lift is the class of some row. -/
theorem rowClass_surjective {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) :
    Function.Surjective L.rowClass := by
  intro a
  have : 0 < Fintype.card {x // L.rowClass x = a} := L.row_card a ▸ L.rowSize_pos
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

/-- **The common exact field of the even case** exists whenever the
sorted edge reads `β_x² Λ(i(x), α)`. -/
theorem exists_evenField {q : ℕ} (P : Presentation q) (L : OrdLift P) (F : ExactFieldPresentation)
    (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (B : Fin q → Fin L.order → F.K)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    Nonempty (EvenField P L F Λ) := by
  classical
  have hβ (x : Fin q) : IsAlgebraic ℚ (L.rowPhase x) := isAlgebraic_of_pow_eq_one' (L.rowPhase_torsion x)
  have hS (a b : Fin L.order) : IsAlgebraic ℚ (L.core a b) := isAlgebraic_of_pow_eq_one' (L.core_torsion a b)
  have hΛ (a α : Fin L.order) : IsAlgebraic ℚ (Λ a α) := by
    obtain ⟨x, hx⟩ := rowClass_surjective L a
    have hne : L.rowPhase x ^ 2 ≠ 0 := pow_ne_zero _ (L.rowPhase_ne_zero x)
    have e : Λ a α = F.complexEmbedding (B x α) * (L.rowPhase x ^ 2)⁻¹ := by
      rw [hB, hx, mul_comm]; exact (inv_mul_cancel_left₀ hne _).symm
    rw [e]
    exact (F.isAlgebraic_complexEmbedding _).mul ((hβ x).pow 2).inv
  let v : Fin q ⊕ (Fin L.order × Fin L.order) ⊕ (Fin L.order × Fin L.order) → ℂ :=
    Sum.elim L.rowPhase (Sum.elim (fun p => L.core p.1 p.2) (fun p => Λ p.1 p.2))
  have hv : ∀ a, IsAlgebraic ℚ (v a) := by
    rintro (x | p | p)
    · exact hβ x
    · exact hS p.1 p.2
    · exact hΛ p.1 p.2
  obtain ⟨E, ιP, ιF, w, conj, rP, rF, rw, rc⟩ := exists_commonConjugateField P.field F v hv
  exact ⟨{ E := E, ιP := ιP, ιF := ιF, conj := conj
           phase := fun x => w (.inl x)
           core := fun a b => w (.inr (.inl (a, b)))
           block := fun a b => w (.inr (.inr (a, b)))
           readP := rP, readF := rF, readConj := rc
           readPhase := fun x => rw (.inl x)
           readCore := fun a b => rw (.inr (.inl (a, b)))
           readBlock := fun a b => rw (.inr (.inr (a, b))) }⟩

end SymPlGH.Evaluation.Parity
