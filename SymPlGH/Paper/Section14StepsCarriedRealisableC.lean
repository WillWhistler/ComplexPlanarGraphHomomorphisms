module

public import SymPlGH.Paper.Section14StepsCarriedRealisable
public import SymPlGH.Paper.Section14StepsFiveWireCharged
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened

/-!
# Step D at charged wires (Lemma 14.24 (D))

At a framed product datum, let the charged wires `A` and `B` pass a charged wire `X` by realisable passages `f`
and `g`, and let `S` be a realisable passage of `A` through `B`. The successive passage `F_AB = (f ⊗ 1)(1 ⊗ g)` is
realisable (`realisableC_successive`), and so is the carried passage `S^X = |X|⁻¹ Tr_X(F_BA (S ⊗ 1) F_AB^*)`
(`carriedC_realisable`): the currents of `X` stand on both sides of the trace and cancel in it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsCarriedRealisableC

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsCarriedRealisable
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r

/-- Reassociate three adjacent input intervals to the left, at any currents. -/
theorem cbank_assocInputLeft {a b c n : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
    {p : Fin a → D.residuePalette.PortCurrent} {q : Fin b → D.residuePalette.PortCurrent}
    {s : Fin c → D.residuePalette.PortCurrent} {t : Fin n → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {C : Matrix (Fin c → Colour) K ℂ}
    {F : Matrix (Fin n → Colour) E ℂ} {T : Matrix E (I × (J × K)) ℂ}
    (h : T ∈ D.residuePalette.currentCodeMapBank (Fin.append u (Fin.append v w)) word
      (Fin.append p (Fin.append q s)) t (orderedProductChart A (orderedProductChart B C)) F) :
    T.submatrix id (Equiv.prodAssoc I J K) ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (Fin.append u v) w) word (Fin.append (Fin.append p q) s) t
      (orderedProductChart (orderedProductChart A B) C) F :=
  D.residuePalette.currentCodeMapBank_recastCuts h (Nat.add_assoc a b c) rfl (by rw [Fin.append_assoc]) rfl
    (by rw [Fin.append_assoc]) rfl (Equiv.prodAssoc I J K) (Equiv.refl E) (orderedProductChart_assocLeft A B C)
    (by ext; rfl)

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

/-- **The successive passage of two realisable charged passages is realisable.** -/
theorem realisableC_successive {Va : ChargedWire D A} {Vb : ChargedWire D B} {Wx : ChargedWire D X}
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    (hf : RealisablePassageC Va Wx f) (hg : RealisablePassageC Vb Wx g) :
    successiveCablePassage f g ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (Fin.append Va.word Vb.word) Wx.word) (Fin.append Wx.word (Fin.append Va.word Vb.word))
      (Fin.append (Fin.append Va.cur Vb.cur) Wx.cur) (Fin.append Wx.cur (Fin.append Va.cur Vb.cur))
      (orderedProductChart (orderedProductChart Va.chart Vb.chart) Wx.chart)
      (orderedProductChart Wx.chart (orderedProductChart Va.chart Vb.chart)) := by
  have G1 := D.residuePalette.currentCodeMapBank_parallel Va.unit hg
  have F1 := D.residuePalette.currentCodeMapBank_assocInputRight
    (D.residuePalette.currentCodeMapBank_parallel hf Vb.unit)
  have S1 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ Va.iso (orderedProductChart_isometry _ _ Wx.iso Vb.iso)) G1 F1
  have S2 := D.residuePalette.currentCodeMapBank_assocOutputRight S1
  have S3 := cbank_assocInputLeft S2
  rw [successive_eq]
  exact S3

/-- **Step D at charged wires, the carried passage is realisable.** -/
theorem carriedC_realisable {Va : ChargedWire D A} {Vb : ChargedWire D B} {Wx : ChargedWire D X}
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) = star (D.presentation.field.complexEmbedding z))
    [Nonempty X] {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassageC Va Wx f) (hg : RealisablePassageC Vb Wx g) (hS : RealisablePassageC Va Vb S) :
    RealisablePassageC Va Vb (CarriedPassage.carriedPassage f g S) := by
  have Fab := D.residuePalette.currentCodeMapBank_adjoint mirror edges left right conj compatible
    (realisableC_successive hf hg)
  have Fba := realisableC_successive hg hf
  have SX := D.residuePalette.currentCodeMapBank_parallel hS Wx.unit
  have T1 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Va.iso Vb.iso) Wx.iso) Fab SX
  have T2 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Vb.iso Va.iso) Wx.iso) T1 Fba
  have T3 := D.residuePalette.currentCodeMapBank_traceFirstCharged Wx.iso T2
  have hn : ((Fintype.card X : D.presentation.field.K))⁻¹ ≠ 0 := by
    have : CharZero D.presentation.field.K := by
      refine ⟨fun a b h => ?_⟩
      have := congrArg D.presentation.field.complexEmbedding h
      simpa using this
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have T4 := SymPlGH.Evaluation.Odd.Record.currentCodeMapBank_smul D.residuePalette T3 hn
  unfold RealisablePassageC
  unfold CarriedPassage.carriedPassage
  rw [map_inv₀, map_natCast] at T4
  simpa only [Matrix.mul_assoc] using T4

end SymPlGH.Paper.StepsCarriedRealisableC
