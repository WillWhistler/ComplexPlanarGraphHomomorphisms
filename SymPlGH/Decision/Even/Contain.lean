module

public import SymPlGH.Decision.Even.EndReads
public import SymPlGH.Decision.Even.EndMap
public import SymPlGH.Decision.Even.SoundEnd

/-!
# The containment of the even branch from the end terms of the open reduction

See Theorem 42.1. An **end term**
(`IsEndTerm`) is a table, on the colours `M'` of the replica marks, of one of the two forms of Theorem 42.1,
renamed by `σ : M' ≃ A.P mk` to the mark colours of the pieces: a marked tree of pieces with its two
intervals closed by generated region maps, or two one-mark trees joined by one generated region map
(either contour order is the transpose), with the interval columns generated. Every end term is an end
reading (`IsEndTerm.end_reading`), so the containment of `frt_of_endReadings_sheet` follows from the
open reduction written as a sum of end terms (`contain_of_endTerms`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.TwoSorted SymPlGH.Decision.Replica
open SymPlGH.Decision.Arithmetic
open scoped Kronecker

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d}
variable (h : EvenFlat r R D) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
  (hP : P.Unitary d) (hE : E.Isometric d)
  (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))
  {A : PieceAlphabet ℂ (NameCol r R D)} (Tt : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) ℂ)
  (mk : A.Kind) {M' : Type} [Fintype M'] [DecidableEq M'] (σ : M' ≃ A.P mk)

/-- **An end term of the open reduction** (for Theorem 42.1), renamed to the replica mark colours. -/
def IsEndTerm (τ : Matrix M' M' ℂ) : Prop :=
  (∃ (t : MTree A mk (some mk)) (W₁ W₂ : Word (Λ ⊕ κ)) (e₁ : t.Yb ≃ Fin (r.osz (real (gl R D) W₁)))
      (e₂ : t.Ya ≃ Fin (r.osz (real (gl R D) W₂))) (g₁ : Matrix Unit t.Yb ℂ) (g₂ : Matrix Unit t.Ya ℂ)
      (g₁' : real (gl R D) W₁ ⟶ real (gl R D) .empty) (g₂' : real (gl R D) W₂ ⟶ real (gl R D) .empty),
    ColumnsGenerated r G (t.Db (wordNames r h P E hP hE)) W₁ e₁ ∧
    ColumnsGenerated r G (t.Da (wordNames r h P E hP hE)) W₂ e₂ ∧
    Generated d G g₁' ∧ Generated d G g₂' ∧
    (∀ y, g₁ () y = singleForm r h g₁' () (e₁ y)) ∧ (∀ y, g₂ () y = singleForm r h g₂' () (e₂ y)) ∧
    τ = (Matrix.of fun m m' => (((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₁) * t.twoMark Tt *
        ((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₂)ᵀ) (m, ()) (m', ())).submatrix σ σ) ∨
  (∃ (t₁ t₂ : PieceTree A (some mk)) (W₁ W₂ : Word (Λ ⊕ κ)) (e₁ : t₁.Y ≃ Fin (r.osz (real (gl R D) W₁)))
      (e₂ : t₂.Y ≃ Fin (r.osz (real (gl R D) W₂))) (g : Matrix t₁.Y t₂.Y ℂ)
      (g' : real (gl R D) (.tensor W₁ W₂) ⟶ real (gl R D) .empty),
    ColumnsGenerated r G (t₁.dec (wordNames r h P E hP hE)) W₁ e₁ ∧
    ColumnsGenerated r G (t₂.dec (wordNames r h P E hP hE)) W₂ e₂ ∧
    Generated d G g' ∧ (∀ y₁ y₂, g y₁ y₂ = pairForm r h g' (e₁ y₁) (e₂ y₂)) ∧
    (τ = ((t₁.state Tt : Matrix (A.P mk) t₁.Y ℂ) * g * (t₂.state Tt : Matrix (A.P mk) t₂.Y ℂ)ᵀ).submatrix σ σ ∨
     τ = ((t₂.state Tt : Matrix (A.P mk) t₂.Y ℂ) * gᵀ * (t₁.state Tt : Matrix (A.P mk) t₁.Y ℂ)ᵀ).submatrix σ σ))

variable (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
  (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
  (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
  {nm : κ → Prop} (htg : ∀ i l, ∀ x ∈ E.blocks i l, ∀ k, x.1 = some k → nm k)
  (hE0 : ∀ k : κ, nm k → ∀ p ∈ encodings P E (wordOf (Λ := Λ) (some k)), p.1 ≠ none)

include 𝒮 bs hfam hb htg hE0 in
/-- **Every end term is an end reading** of the joint frame on the replica mark colours. -/
theorem IsEndTerm.end_reading {τ : Matrix M' M' ℂ} (hτ : IsEndTerm h P E hP hE G Tt mk σ τ) :
    EndReading (wordNames r h P E hP hE) ((jointFrame mk).comapMarks σ)
      (jointRules mk Tt (wordNames r h P E hP hE)) τ := by
  rcases hτ with ⟨t, W₁, W₂, e₁, e₂, g₁, g₂, g₁', g₂', hc₁, hc₂, hg₁', hg₂', hg₁, hg₂, rfl⟩ |
    ⟨t₁, t₂, W₁, W₂, e₁, e₂, g, g', hc₁, hc₂, hg', hg, rfl | rfl⟩
  · exact (endReading_oneTree h 𝒮 bs P E hP hE hfam hb Tt htg hE0 t e₁ e₂ hc₁ hc₂ g₁ g₂ g₁' g₂' hg₁' hg₂'
      hg₁ hg₂).comapMarks σ
  · exact (endReading_twoTrees h 𝒮 bs P E hP hE hfam hb Tt t₁ t₂ e₁ e₂ hc₁ hc₂ g g' hg' hg).comapMarks σ
  · exact (EndReading.twoTreesSwap (t₂.dec (wordNames r h P E hP hE)) (t₁.dec (wordNames r h P E hP hE))
      (t₂.state Tt) (t₁.state Tt) g (tree_mem_reqR Tt (wordNames r h P E hP hE) t₂)
      (tree_mem_reqR Tt (wordNames r h P E hP hE) t₁)
      (pair_blockTest_reindex h 𝒮 bs P E hP hE hfam hb _ _ e₁ e₂ hc₁ hc₂ g g' hg' hg)).comapMarks σ

include 𝒮 bs hfam hb htg hE0 in
/-- **The containment from the end terms of the open reduction** (Theorem 42.1): if the reading of every neutral table
of the cyclic datum is a nonzero multiple of a table with values in `ℚ(ζ_N)` a nonzero multiple of whose mixed
replica is a finite sum of end terms, the containment hypothesis of `frt_of_endReadings_sheet` holds for the names
of the word spaces and the joint frame and rules on the replica mark colours. -/
theorem contain_of_endTerms {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (e : Cy.field.K →+* ℂ)
    {N d : ℕ} (lam : Fin d → ℕ) (σ' : (Fin d → Fin q) ≃ A.P mk)
    (moves : ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin q × Fin q → cycField N) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin d → Fin q) (Fin d → Fin q) ℂ),
          (∀ t ∈ terms, IsEndTerm h P E hP hE G Tt mk σ' t) ∧ zipL d terms.sum = c • mixedReplica N lam g) :
    ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin q × Fin q → cycField N) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin d → Fin q) (Fin d → Fin q) ℂ),
          (∀ t ∈ terms, EndReading (wordNames r h P E hP hE) ((jointFrame mk).comapMarks σ')
            (jointRules mk Tt (wordNames r h P E hP hE)) t) ∧ zipL d terms.sum = c • mixedReplica N lam g := by
  intro f hf
  obtain ⟨g, κ, hκ, hg, c, hc, terms, ht, hsum⟩ := moves f hf
  exact ⟨g, κ, hκ, hg, c, hc, terms, fun t htm => (ht t htm).end_reading h P E hP hE G Tt mk σ' 𝒮 bs hfam hb htg hE0,
    hsum⟩

end SymPlGH.Decision.Even
