module

public import SymPlGH.Paper.Section13PrintedBRigidityCurrents
public import SymPlGH.Paper.Section13LabelPassageBank
public import SymPlGH.Problem.Masked.MaskedClassPaidBraid
public import SymPlGH.Problem.Native.NativeReferenceCoefficientExtension
public import SymPlGH.Problem.FixedPowerExtension
public import SymPlGH.Decision.ReplicaDatum.Cyclic

/-!
# Realisable maps over a number field closed under conjugation

The scalars of realisable maps are written in a number field that contains the entries. Every number
field lies in one that is closed under complex conjugation (Section 13 of the paper), and the gadgets
of the weighted matrix with their coefficients read in the larger field are the same gadgets, with the
same complex values. A map that is realisable over the given field is realisable over the larger one,
and a map realisable over the larger one is a nonzero complex multiple of the value of a gadget over
the given field; the label wires, passages, conjugation-closed wires and the finiteness of lines at
a boundary are carried across. Over the larger field the adjoint of a realisable map is realisable
(the conjugate of a gadget, Lemma 6.6).

* `exists_conjugateClosedExtension`: a number field closed under conjugation containing the field;
* `currentCodeMapBank_lift`, `exists_of_mem_currentCodeMapBank_coefficientExtend`: realisability over
  the two fields;
* `conjugate_lift`: closure under conjugation over the larger field;
* `LabelPacketPassage.coefficientExtend`, `CurrentUnitaryPlacement.coefficientExtend`: the same
  passages over the larger field;
* `FramedProductData.exists_bankAdjointData_coefficientExtend`: the adjoints over the larger field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

/-- **A number field closed under complex conjugation that contains a given one**, with the same
complex embedding on the given field. -/
theorem exists_conjugateClosedExtension (F : ExactFieldPresentation) :
    ∃ (L : ExactFieldPresentation) (lift : F.K →+* L.K),
      (∀ z, L.complexEmbedding (lift z) = F.complexEmbedding z) ∧
      ∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z) := by
  obtain ⟨L, embed, denotes, conjugation, -⟩ :=
    F.exists_fixed_powerExtension_withConjugation (S := Empty) (T := Empty) Nat.one_pos Nat.one_pos
      Empty.elim Empty.elim
  exact ⟨L, embed.toRingHom,
    SymPlGH.Decision.ReplicaDatum.complexEmbedding_of_intoQbar embed denotes, conjugation⟩

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {F : ExactFieldPresentation}
  (lift : P.field.K →+* F.K)
  (keep : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z)

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- Every placed operator over the larger field is the extension of a placed operator over the given
field: the same graph, ports and marks. -/
theorem exists_coefficientExtend_eq
    (H : MarkedRectangularOperator (R.coefficientExtend lift) u v p q) :
    ∃ G : MarkedRectangularOperator R u v p q, G.coefficientExtend lift = H := by
  obtain ⟨G₀, hG⟩ := ResidueBoundaryGadget.coefficientExtend_surjective lift H.gadget
  rcases H with ⟨gadget, entry, exit⟩
  subst hG
  refine ⟨⟨G₀, fun i => ?_, fun i => ?_⟩, rfl⟩
  · have h := entry i
    rw [ResidueBoundaryGadget.portCurrent_coefficientExtend] at h
    exact h
  · have h := exit i
    rw [ResidueBoundaryGadget.portCurrent_coefficientExtend] at h
    exact h

include keep in
/-- The extended placed operator, with the extended scalar, has the same complex reading. -/
theorem coefficientExtend_read (G : MarkedRectangularOperator R u v p q) (s : P.field.K)
    {M : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ}
    (read : G.table.map P.field.complexEmbedding = P.field.complexEmbedding s • M) :
    (G.coefficientExtend lift).table.map F.complexEmbedding = F.complexEmbedding (lift s) • M := by
  rw [MarkedRectangularOperator.table_coefficientExtend, map_embeddedTable lift keep, keep]
  exact read

end MarkedRectangularOperator

section Banks

variable {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {I J : Type} [Fintype I] [Fintype J]
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

include keep in
/-- A map realisable over the given field is realisable over the larger one. -/
theorem currentCodeMapBank_lift {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) :
    M ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, live, read⟩ := h
  refine currentCodeMapBank_coefficientExtend_read lift keep G (lift s) ((map_ne_zero lift).mpr live) ?_
  rw [keep]
  exact read

include keep in
/-- A map realisable over the larger field is a nonzero multiple of the value of a gadget over the
given field. -/
theorem exists_of_mem_currentCodeMapBank_coefficientExtend {M : Matrix J I ℂ}
    (h : M ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q A B) :
    ∃ G : MarkedRectangularOperator R u v p q, ∃ s : F.K, s ≠ 0 ∧
      G.table.map P.field.complexEmbedding = F.complexEmbedding s • (B * M * Aᴴ) := by
  obtain ⟨H, s, live, read⟩ := h
  obtain ⟨G, rfl⟩ := MarkedRectangularOperator.exists_coefficientExtend_eq lift H
  refine ⟨G, s, live, ?_⟩
  have e : (G.coefficientExtend lift).table.map F.complexEmbedding =
      G.table.map P.field.complexEmbedding := by
    rw [MarkedRectangularOperator.table_coefficientExtend]
    exact map_embeddedTable lift keep G.table
  rw [← e]
  exact read

include keep in
/-- **Closure under conjugation over the larger field.** If the complex conjugate of every map
realisable over the given field is realisable, then so is the complex conjugate of every map
realisable over the larger field, closed under conjugation. -/
theorem conjugate_lift (conj : F.K →+* F.K)
    (compatible : ∀ z, F.complexEmbedding (conj z) = star (F.complexEmbedding z))
    (conjugate : ∀ Y, Y ∈ R.currentCodeMapBank u v p q A B →
      Y.map (starRingEnd ℂ) ∈ R.currentCodeMapBank u v p q A B) :
    ∀ Y, Y ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q A B →
      Y.map (starRingEnd ℂ) ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q A B := by
  intro Y hY
  obtain ⟨G, s, live, read⟩ := exists_of_mem_currentCodeMapBank_coefficientExtend lift keep hY
  have scaled : F.complexEmbedding s • Y ∈ R.currentCodeMapBank u v p q A B := by
    refine ⟨G, 1, one_ne_zero, ?_⟩
    rw [read, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨G', s', live', read'⟩ := conjugate _ scaled
  refine ⟨G'.coefficientExtend lift, lift s' * conj s,
    mul_ne_zero ((map_ne_zero lift).mpr live') ((map_ne_zero conj).mpr live), ?_⟩
  have e : (G'.coefficientExtend lift).table.map F.complexEmbedding =
      G'.table.map P.field.complexEmbedding := by
    rw [MarkedRectangularOperator.table_coefficientExtend]
    exact map_embeddedTable lift keep G'.table
  have star_smul : (F.complexEmbedding s • Y).map (starRingEnd ℂ) =
      star (F.complexEmbedding s) • Y.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply]
  rw [e, read', star_smul, map_mul, keep, compatible, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end Banks

section Passages

variable {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {side : Bool}
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}

/-- **The same passage of a label wire through a packet over the larger field**: the same matrix,
with the extension of its placed operator and of its scalar. -/
def LabelPacketPassage.coefficientExtend {A : NativePacketCut R P.field.complexEmbedding u p X}
    (W : LabelPacketPassage A side J) : LabelPacketPassage (A.coefficientExtend lift keep) side J where
  operator := W.operator
  blocks := W.blocks
  placed := W.placed.coefficientExtend lift
  scale := Units.map lift.toMonoidHom W.scale
  read := by
    change (W.placed.coefficientExtend lift).table.map F.complexEmbedding =
      F.complexEmbedding (lift (W.scale : P.field.K)) •
        (orderedProductChart A.chart J * W.operator * (orderedProductChart J A.chart)ᴴ)
    rw [MarkedRectangularOperator.table_coefficientExtend, map_embeddedTable lift keep, keep]
    exact W.read

@[simp] theorem LabelPacketPassage.coefficientExtend_operator
    {A : NativePacketCut R P.field.complexEmbedding u p X} (W : LabelPacketPassage A side J) :
    (W.coefficientExtend lift keep).operator = W.operator := rfl

end Passages

namespace LabelWireRigidityCurrents.CurrentUnitaryPlacement

variable {u : Fin a → Bool} {v : Fin b → Bool} {κ : Fin b → R.PortCurrent}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

/-- **The same placed unitary over the larger field**: the same matrix, with the extension of its
placed operator and of its scalar. -/
def coefficientExtend (X : CurrentUnitaryPlacement R P.field.complexEmbedding u v κ J K) :
    CurrentUnitaryPlacement (R.coefficientExtend lift) F.complexEmbedding u v κ J K where
  exchange := X.exchange
  iso := X.iso
  coiso := X.coiso
  units := X.units
  placement := X.placement.coefficientExtend lift
  scale := lift X.scale
  scaleLive := (map_ne_zero lift).mpr X.scaleLive
  read := MarkedRectangularOperator.coefficientExtend_read lift keep X.placement X.scale X.read

@[simp] theorem coefficientExtend_exchange
    (X : CurrentUnitaryPlacement R P.field.complexEmbedding u v κ J K) :
    (X.coefficientExtend lift keep).exchange = X.exchange := rfl

end LabelWireRigidityCurrents.CurrentUnitaryPlacement

/-- **The adjoints over the larger field** (the conjugate of a gadget, Lemma 6.6). For framed product
tables whose entries have a common period, the mirror placement of the palette, read over a larger
field with a conjugation, makes the adjoint of every map realisable over the larger field
realisable. -/
theorem FramedProductData.exists_bankAdjointData_coefficientExtend {P₀ : Presentation l r}
    {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    {F : ExactFieldPresentation} (lift : D.presentation.field.K →+* F.K)
    (keep : ∀ z, F.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)
    (conj : F.K →+* F.K) (compatible : ∀ z, F.complexEmbedding (conj z) = star (F.complexEmbedding z)) :
    Nonempty (BankAdjointData (D.residuePalette.coefficientExtend lift)) := by
  obtain ⟨M, edge, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  obtain ⟨edge', left', right'⟩ :=
    MarkedMirrorPlacement.coefficientExtend_complexRead lift keep M edge left right
  exact ⟨⟨M.coefficientExtend lift, edge', left', right', conj, compatible⟩⟩

end SymPlGH.TwoSorted
