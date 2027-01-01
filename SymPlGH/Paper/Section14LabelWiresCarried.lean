module

public import SymPlGH.Paper.Section14LabelWiresSlides

/-!
# A passage carried through a wire, at finite type of the datum (Lemma 14.24 (b))

Let `A`, `B` be label wires (realisable copying tensors and vectors `𝟙`), let `S` be a realisable passage of
`A` through `B` between label wires, and let `f`, `g` be realisable passages of `A` and `B` through a wire `X`, with
their blocks arrays of orthogonal projections with sum `1` in every row and column. At finite type of the datum there
is exactly one map `S^X` with `F_{BA} (S ⊗ 1) = (1 ⊗ S^X) F_{AB}`, the carried passage; it is a realisable passage of
`A` through `B` between label wires; and `S ↦ S^X` is injective (`carried_through` for a wire with neutral legs,
`carried_throughC` for a wire with charged legs).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresCarried

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough SymPlGH.Paper.LabelWiresSlides
  SymPlGH.Paper.LabelWiresFiveWires
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "read" => D.presentation.field.complexEmbedding

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

/-- **Step D at finite type, a wire with neutral legs** (Lemma 14.24 (b)). -/
theorem carried_through [Nonempty A] [Nonempty B] [Nonempty X] {period : ℕ} (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Va : FramedWire D A) (Vb : FramedWire D B) (Wx : FramedWire D X)
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesA : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word
      emptyPacketChart Va.chart)
    (onesB : Matrix.of (fun (_ : B) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word
      emptyPacketChart Vb.chart)
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassage Va Wx f) (hg : RealisablePassage Vb Wx g) (hS : RealisablePassage Va Vb S)
    (bf : CheckerboardBlockProjections f) (bg : CheckerboardBlockProjections g) (lS : IsLabelPassage S) :
    (∃! T, Slide f g S T) ∧ Slide f g S (carriedPassage f g S) ∧ IsLabelPassage (carriedPassage f g S) ∧
      RealisablePassage Va Vb (carriedPassage f g S) ∧
      ∀ {S' T : Matrix (B × A) (A × B) ℂ}, Slide f g S T → Slide f g S' T → S = S' := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have fin := carriedFinite_of_realisable Va Vb Wx copyA copyB onesA onesB mirror edges left right
    hf hg hS (finiteType _ _)
  obtain ⟨⟨T, hT, uT⟩, lab, inj⟩ := stepD bf bg lS fin
  obtain ⟨-, slide⟩ := carried_exists bf bg lS fin
  exact ⟨⟨T, hT, uT⟩, slide, lab, StepsCarriedRealisable.carried_realisable mirror edges left right hf hg hS,
    fun h h' => inj h h'⟩

/-- **Step D at finite type, a wire with charged legs** (Lemma 14.24 (b)). -/
theorem carried_throughC [Nonempty A] [Nonempty B] [Nonempty X] {period : ℕ} (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Va : FramedWire D A) (Vb : FramedWire D B) (Wx : ChargedWire D X)
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesA : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word
      emptyPacketChart Va.chart)
    (onesB : Matrix.of (fun (_ : B) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word
      emptyPacketChart Vb.chart)
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassageC Va.toCharged Wx f) (hg : RealisablePassageC Vb.toCharged Wx g)
    (hS : RealisablePassage Va Vb S)
    (bf : CheckerboardBlockProjections f) (bg : CheckerboardBlockProjections g) (lS : IsLabelPassage S) :
    (∃! T, Slide f g S T) ∧ Slide f g S (carriedPassage f g S) ∧ IsLabelPassage (carriedPassage f g S) ∧
      RealisablePassage Va Vb (carriedPassage f g S) ∧
      ∀ {S' T : Matrix (B × A) (A × B) ℂ}, Slide f g S T → Slide f g S' T → S = S' := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have fin := carriedFinite_of_realisableC Va Vb Wx copyA copyB onesA onesB mirror edges left right
    conj compatible hf hg hS (finiteType _ _)
  obtain ⟨⟨T, hT, uT⟩, lab, inj⟩ := stepD bf bg lS fin
  obtain ⟨-, slide⟩ := carried_exists bf bg lS fin
  exact ⟨⟨T, hT, uT⟩, slide, lab,
    carried_realisable_charged Va Vb Wx mirror edges left right conj compatible hf hg hS, fun h h' => inj h h'⟩

end SymPlGH.Paper.LabelWiresCarried
