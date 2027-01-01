module

public import SymPlGH.Even.Direct.Route.RouteMemCoupon
public import SymPlGH.Problem.OpenedCheckerboardLeaf
public import SymPlGH.Evaluation.Odd.Typed.ThetaWire

/-!
# The duplication of a strand from its straight wire

Theorem 14.1 (COPY of a physical strand), Section 14.

From a straight wire of the shore `s` (a one-port gadget whose table is a nonzero scalar on equal colours of the shore,
the gadget of the rail placement), the leaf of three neutral arms (`openedSourceCopy`) is a duplication of the strand:
its table is a nonzero scalar exactly when the three legs carry one colour of the shore (`dupGadget_of_wire`). This is
the hypothesis `dup` of `RouteCoupons.memCoupon_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Evaluation.Odd.Typed
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The decoder output at `a` is the strand colour of `a`. -/
theorem decoderOutput_apply (s : Bool) (a : Fin q) (j : Fin 1) :
    decoderOutput s a j = strandColour s a := by
  cases s <;> rfl

/-- Every colour on the shore `s` is a strand colour. -/
theorem exists_decoderOutput (s : Bool) (x : Fin q ⊕ Fin q) (hx : shoreSide x = s) :
    ∃ a : Fin q, x = strandColour s a := by
  rcases x with a | a <;> cases s <;> simp [shoreSide] at hx <;> exact ⟨a, rfl⟩

/-- Strand colours are injective. -/
theorem strandColour_inj' (s : Bool) {a b : Fin q} : strandColour s a = strandColour s b ↔ a = b :=
  ⟨fun h => strandColour_injective s h, fun h => h ▸ rfl⟩

/-- The shore of a strand colour is its side. -/
theorem shoreSide_strandColour (s : Bool) (a : Fin q) : shoreSide (strandColour (q := q) s a) = s := by
  cases s <;> rfl

/-- **The duplication of a strand from its straight wire** (Theorem 14.1): the leaf of three neutral arms. -/
theorem dupGadget_of_wire (s : Bool)
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) 0 0) (c : P.field.K) (hc : c ≠ 0)
    (table : ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0) :
    ∃ (G' : MarkedRectangularOperator R (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0))
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G'.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0 := by
  have unitRead : ∀ x z : Fin q ⊕ Fin q, G.table (fun _ => x) (fun _ => z) =
      if z = x ∧ shoreSide x = s then c else 0 := by
    intro x z
    rw [table]
    by_cases h : x = z
    · subst h; simp
    · have h' : ¬ z = x := fun e => h e.symm
      simp [h, h']
  have happ : ∀ j : Fin (1 + 1), Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) j = s := fun j => by
    fin_cases j <;> rfl
  refine ⟨G.openedSourceCopy, c ^ 3, pow_ne_zero 3 hc, fun y x => ?_⟩
  by_cases typed : (∀ j, shoreSide (x j) = s) ∧ ∀ j, shoreSide (y j) = Fin.append (fun _ : Fin 1 => s)
      (fun _ : Fin 1 => s) j
  · obtain ⟨c0, hc0⟩ := exists_decoderOutput s (x 0) (typed.1 0)
    obtain ⟨a, ha⟩ := exists_decoderOutput s (y 0) ((typed.2 0).trans (happ 0))
    obtain ⟨b, hb⟩ := exists_decoderOutput s (y 1) ((typed.2 1).trans (happ 1))
    have hx : x = decoderOutput s c0 := funext fun j => by
      rw [Subsingleton.elim j 0, hc0, decoderOutput_apply]
    have hy : y = Fin.append (decoderOutput s a) (decoderOutput s b) := by
      funext j
      fin_cases j
      · change y 0 = decoderOutput s a 0
        rw [ha, decoderOutput_apply]
      · change y 1 = decoderOutput s b 0
        rw [hb, decoderOutput_apply]
    rw [hx, hy, openedSourceCopy_read G c unitRead c0 a b]
    change _ = if decoderOutput s a 0 = decoderOutput s c0 0 ∧ decoderOutput s b 0 = decoderOutput s c0 0 ∧
      shoreSide (decoderOutput s c0 0) = s then c ^ 3 else 0
    simp only [decoderOutput_apply, strandColour_inj', shoreSide_strandColour, and_true]
  · rw [table_eq_zero_of_untyped R G.openedSourceCopy x y typed]
    rw [ite_eq_right]
    rintro ⟨h0, h1, hs⟩
    apply typed
    refine ⟨fun j => by rw [Subsingleton.elim j 0]; exact hs, fun j => ?_⟩
    rw [happ j]
    fin_cases j
    · change shoreSide (y 0) = s
      rw [h0, hs]
    · change shoreSide (y 1) = s
      rw [h1, hs]

end SymPlGH.Record.Direct
