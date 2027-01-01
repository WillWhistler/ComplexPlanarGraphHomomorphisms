module

public import SymPlGH.Problem.Masked.MaskedClassPaidBraid
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.Local.LocalPeriodRawType

/-!
# Bank members of a palette are bank members of its loosened and coefficient-extended forms

Section 15 with Sections 14 and 15: the codes, letters and coupons are placed on the residue palette of the framed
product; the record is read on its local palette (the residue laws loosened to the entry period, `phaseLoosened`), with
the coefficients embedded in an exact field containing the scales of the placed tensors.

Loosening the residue law keeps every actual gadget and its tensor, and reads the port currents modulo
the loosened orders (`loosenCurrent`); extending the coefficients keeps the gadget and maps its table.
So a member of the bank of the residue palette is a member of the bank of the local palette with
extended coefficients, at the same charts and the loosened currents (`currentCodeMapBank_phaseLoosened`,
`currentCodeMapBank_coefficientExtend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r : ℕ} {P : Presentation l r}

namespace ResiduePalette

variable (R : ResiduePalette P) (period : ℕ)

/-- **The currents read modulo the loosened orders.** -/
def loosenCurrent (c : R.PortCurrent) : (R.phaseLoosened period).PortCurrent :=
  (ZMod.castHom (Nat.gcd_dvd_left R.leftOrder period) (ZMod (R.leftOrder.gcd period)) c.1,
    ZMod.castHom (Nat.gcd_dvd_left R.rightOrder period) (ZMod (R.rightOrder.gcd period)) c.2)

/-- Loosening currents is additive. -/
theorem loosenCurrent_add (c d : R.PortCurrent) :
    R.loosenCurrent period (c + d) = R.loosenCurrent period c + R.loosenCurrent period d := by
  exact Prod.ext (map_add (ZMod.castHom (Nat.gcd_dvd_left R.leftOrder period) (ZMod (R.leftOrder.gcd period))) _ _) (map_add (ZMod.castHom (Nat.gcd_dvd_left R.rightOrder period) (ZMod (R.rightOrder.gcd period))) _ _)

/-- Loosening currents commutes with subtraction. -/
theorem loosenCurrent_sub (c d : R.PortCurrent) :
    R.loosenCurrent period (c - d) = R.loosenCurrent period c - R.loosenCurrent period d := by
  exact Prod.ext (map_sub (ZMod.castHom (Nat.gcd_dvd_left R.leftOrder period) (ZMod (R.leftOrder.gcd period))) _ _) (map_sub (ZMod.castHom (Nat.gcd_dvd_left R.rightOrder period) (ZMod (R.rightOrder.gcd period))) _ _)

/-- Loosening sends zero to zero. -/
theorem loosenCurrent_zero : R.loosenCurrent period 0 = 0 := by
  exact Prod.ext (map_zero (ZMod.castHom (Nat.gcd_dvd_left R.leftOrder period) (ZMod (R.leftOrder.gcd period)))) (map_zero (ZMod.castHom (Nat.gcd_dvd_left R.rightOrder period) (ZMod (R.rightOrder.gcd period))))

private theorem cast_listSum {n g : ℕ} (h : g ∣ n) (grade : ℕ → ℕ) (marks : List ℕ) (degree : ℕ) :
    ZMod.castHom h (ZMod g) ((degree : ZMod n) - ((marks.map grade).sum : ℕ)) =
      (degree : ZMod g) - ((marks.map fun m => grade m % g).sum : ℕ) := by
  rw [map_sub, map_natCast, map_natCast, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun m _ => ?_
  simp [ZMod.natCast_mod]

/-- Loosening the current of a degree is the current of the degree in the loosened palette. -/
theorem loosenCurrent_currentAt (degree : ℕ) (left : List (Fin P.leftFields.length))
    (right : List (Fin P.rightFields.length)) :
    R.loosenCurrent period (R.currentAt degree left right) =
      (R.phaseLoosened period).currentAt degree left right := by
  have hl := cast_listSum (Nat.gcd_dvd_left R.leftOrder period)
    (fun m => if h : m < P.leftFields.length then R.left_grade ⟨m, h⟩ else 0) (left.map Fin.val) degree
  have hr := cast_listSum (Nat.gcd_dvd_left R.rightOrder period)
    (fun m => if h : m < P.rightFields.length then R.right_grade ⟨m, h⟩ else 0) (right.map Fin.val) degree
  simp only [List.map_map, Function.comp_def, Fin.is_lt, ↓reduceDIte, Fin.eta] at hl hr
  exact Prod.ext hl hr

/-- A neutral current stays neutral after loosening. -/
theorem currentNeutral_loosen {side : Bool} {c : R.PortCurrent} (h : R.CurrentNeutral side c) :
    (R.phaseLoosened period).CurrentNeutral side (R.loosenCurrent period c) := by
  unfold CurrentNeutral at h ⊢
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [loosenCurrent, h, map_zero]
    rfl
  · simp only [↓reduceIte] at h ⊢
    simp only [loosenCurrent, h, map_zero]
    rfl

end ResiduePalette

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} (period : ℕ) {n : ℕ} {word : Fin n → Bool}

/-- The same actual gadget under the loosened residue law. -/
def loosen (G : ResidueBoundaryGadget R word) : ResidueBoundaryGadget (R.phaseLoosened period) word :=
  ⟨G.input, G.ports, G.typed, G.ordered, R.phaseLoosened_lawOffBoundary period G.input _ G.legal⟩

/-- The port currents of a loosened member are the loosened port currents. -/
theorem portCurrent_loosen (G : ResidueBoundaryGadget R word) (i : Fin n) :
    (G.loosen period).portCurrent i = R.loosenCurrent period (G.portCurrent i) :=
  (ResiduePalette.loosenCurrent_currentAt R period _ _ _).symm

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

variable {R : ResiduePalette P} (period : ℕ) {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- **The same marked operator under the loosened residue law**, its currents read modulo the
loosened orders. -/
def loosen (G : MarkedRectangularOperator R u v p q) :
    MarkedRectangularOperator (R.phaseLoosened period) u v (R.loosenCurrent period ∘ p)
      (R.loosenCurrent period ∘ q) where
  gadget := G.gadget.loosen period
  entry i := by
    rw [ResidueBoundaryGadget.portCurrent_loosen, Function.comp_apply, ← ResiduePalette.loosenCurrent_add]
    exact R.currentNeutral_loosen period (G.entry i)
  exit i := by
    rw [ResidueBoundaryGadget.portCurrent_loosen, Function.comp_apply, ← ResiduePalette.loosenCurrent_sub]
    exact R.currentNeutral_loosen period (G.exit i)

/-- Loosening keeps the table. -/
theorem table_loosen (G : MarkedRectangularOperator R u v p q) : (G.loosen period).table = G.table := rfl

end MarkedRectangularOperator

namespace ResiduePalette

variable {R : ResiduePalette P} {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ} {T : Matrix Y X ℂ}

/-- **A bank member of a palette is a bank member of the loosened palette**, at the same charts and the
loosened currents. -/
theorem currentCodeMapBank_phaseLoosened (period : ℕ) (h : T ∈ R.currentCodeMapBank u v p q J K) :
    T ∈ (R.phaseLoosened period).currentCodeMapBank u v (R.loosenCurrent period ∘ p)
      (R.loosenCurrent period ∘ q) J K := by
  obtain ⟨G, s, live, read⟩ := h
  exact ⟨G.loosen period, s, live, read⟩

/-- **A bank member of a palette is a bank member of the palette with extended coefficients**, at the
same charts and currents. -/
theorem currentCodeMapBank_coefficientExtend {E : ExactFieldPresentation} (lift : P.field.K →+* E.K)
    (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)
    (h : T ∈ R.currentCodeMapBank u v p q J K) :
    T ∈ (R.coefficientExtend lift).currentCodeMapBank u v p q J K := by
  obtain ⟨G, s, live, read⟩ := h
  refine currentCodeMapBank_coefficientExtend_read lift keep G (lift s) ((map_ne_zero lift).mpr live) ?_
  rw [read, keep]

end ResiduePalette

end SymPlGH.TwoSorted
