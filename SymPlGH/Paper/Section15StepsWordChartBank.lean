module

public import SymPlGH.Paper.Section15StepsLiftsShores
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal

/-!
# Section 15.11: the realisable maps between wires read on boundaries

The realisable maps between wires read on boundaries of a palette (`WordChart.Realisable`) are closed under
the operations of the calculus:

* `Realisable.comp`: composition;
* `Realisable.smul`: nonzero scalars of the field of the palette;
* `Realisable.tensor`: juxtaposition, the chart of two wires side by side being the ordered product chart;
* `Realisable.assoc`, `Realisable.assoc_symm`: the regroupings `(A B) C ≅ A (B C)`, from the identities of
  the three wires;
* `WordChart.reindex`, `Realisable.reindex_in`, `Realisable.reindex_out`: the same wire read in other
  coordinates;
* `Realisable.adjoint`: adjoints, at the local palette of a cyclic presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {X Y Z W : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The same wire read in other coordinates.** -/
def WordChart.reindex (A : WordChart R X) (e : Y ≃ X) : WordChart R Y where
  k := A.k
  side := A.side
  current := A.current
  chart := A.chart.submatrix id e
  iso := by
    rw [Matrix.conjTranspose_submatrix,
      show (id : (Fin A.k → Fin l ⊕ Fin r) → (Fin A.k → Fin l ⊕ Fin r)) = ⇑(Equiv.refl _) from rfl,
      Matrix.submatrix_mul_equiv, A.iso, Matrix.submatrix_one_equiv]

namespace WordChart

variable {A : WordChart R X} {B : WordChart R Y} {C : WordChart R Z} {E : WordChart R W}

/-- **Composition.** -/
theorem Realisable.comp {f : Matrix Y X ℂ} {g : Matrix Z Y ℂ} (hf : A.Realisable B f) (hg : B.Realisable C g) :
    A.Realisable C (g * f) :=
  R.currentCodeMapBank_series (by convert B.iso) hf hg

/-- **Nonzero scalars of the field.** -/
theorem Realisable.smul {f : Matrix Y X ℂ} (hf : A.Realisable B f) {t : Pr.field.K} (ht : t ≠ 0) :
    A.Realisable B (Pr.field.complexEmbedding t • f) :=
  SymPlGH.Evaluation.Odd.Record.currentCodeMapBank_smul R hf ht

/-- **Juxtaposition.** -/
theorem Realisable.tensor {f : Matrix Y X ℂ} {g : Matrix W Z ℂ} (hf : A.Realisable B f) (hg : C.Realisable E g) :
    (A.tensor C).Realisable (B.tensor E) (f ⊗ₖ g) := by
  exact R.currentCodeMapBank_parallel hf hg

/-- **The regrouping `(A B) C → A (B C)`.** -/
theorem Realisable.assoc (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hC : C.Realisable C 1) :
    ((A.tensor B).tensor C).Realisable (A.tensor (B.tensor C))
      ((1 : Matrix ((X × Y) × Z) ((X × Y) × Z) ℂ).submatrix (Equiv.prodAssoc X Y Z).symm id) := by
  have h := R.currentCodeMapBank_parallel (R.currentCodeMapBank_parallel hA hB) hC
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  exact R.currentCodeMapBank_assocOutputRight h

/-- **The regrouping `A (B C) → (A B) C`.** -/
theorem Realisable.assoc_symm (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hC : C.Realisable C 1) :
    (A.tensor (B.tensor C)).Realisable ((A.tensor B).tensor C)
      ((1 : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ).submatrix (Equiv.prodAssoc X Y Z) id) := by
  have h := R.currentCodeMapBank_parallel hA (R.currentCodeMapBank_parallel hB hC)
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  exact R.currentCodeMapBank_assocOutputLeft h

/-- **Reading the input in other coordinates.** -/
theorem Realisable.reindex_in {f : Matrix Y X ℂ} (hf : A.Realisable B f) {X' : Type} [Fintype X'] [DecidableEq X']
    (e : X' ≃ X) : (A.reindex e).Realisable B (f.submatrix id e) :=
  R.currentCodeMapBank_recastCuts hf rfl rfl rfl rfl rfl rfl e (Equiv.refl Y) rfl
    (by ext; rfl)

/-- **Reading the output in other coordinates.** -/
theorem Realisable.reindex_out {f : Matrix Y X ℂ} (hf : A.Realisable B f) {Y' : Type} [Fintype Y'] [DecidableEq Y']
    (e : Y' ≃ Y) : A.Realisable (B.reindex e) (f.submatrix e id) :=
  R.currentCodeMapBank_recastCuts hf rfl rfl rfl rfl rfl rfl (Equiv.refl X) e
    (by ext; rfl) rfl

end WordChart

/-- **Two readings of a wire on boundaries of the same length**, with the same sides, currents and chart
up to the identification of the boundaries. -/
def WordChart.Recast {X : Type} [Fintype X] [DecidableEq X] (A A' : WordChart R X) : Prop :=
  ∃ h : A'.k = A.k, A.side ∘ Fin.cast h = A'.side ∧ A.current ∘ Fin.cast h = A'.current ∧
    A.chart.submatrix (fun pins => pins ∘ Fin.cast h.symm) id = A'.chart

/-- **Two such readings are the same wire read on a boundary.** -/
theorem WordChart.Recast.eq {X : Type} [Fintype X] [DecidableEq X] {A A' : WordChart R X} (h : A.Recast A') :
    A = A' := by
  obtain ⟨k, side, cur, ch, iso⟩ := A
  obtain ⟨k', side', cur', ch', iso'⟩ := A'
  obtain ⟨hk, hs, hc, hch⟩ := h
  simp only at hk
  subst hk
  simp only [Fin.cast_refl, Function.comp_id] at hs hc hch
  subst hs hc
  have : ch = ch' := by rw [← hch]; ext w x; rfl
  subst this
  rfl

end Generic

section Local

open SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {A : WordChart (FramedCyclicPresentation.localPalette D period) X}
  {B : WordChart (FramedCyclicPresentation.localPalette D period) Y}

/-- **Adjoints**, at the local palette of a cyclic presentation. -/
theorem WordChart.Realisable.adjoint (Cy : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {f : Matrix Y X ℂ} (hf : A.Realisable B f) : B.Realisable A fᴴ :=
  local_adjoint Cy conj keep hf

end Local

end SymPlGH.Paper.Section15Steps
