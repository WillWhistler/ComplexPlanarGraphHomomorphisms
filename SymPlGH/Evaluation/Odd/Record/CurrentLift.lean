module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMatricesTransfer
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank

/-!
# Lifting port currents to a fine palette (Lemma 15.16)

Lemma 15.16 (the fine palette with the exact transfer of its bank), Lemma 15.16.

The reduction of port currents of a fine palette modulo the orders of the local palette (`reduceCurrent`) is
surjective, since a ring homomorphism into `ZMod n` is surjective:

* `liftCurrent`, `reduceCurrent_liftCurrent`, `liftCurrent_zero`: a preimage of each local port current, zero at zero;
* `LocalToFine.mem_lift`, `LocalToFine.scaledMem_lift`: **a member of the local bank, scaled or not, is a member of the
  bank of the fine palette at the lifted currents**, with the same charts;
* `liftCurrent_append`, `liftCurrent_zero_fun`: the lifts of appended and of zero lists of currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

section Lift

variable {Q : Presentation q q} {R : ResiduePalette Q} (R' : ResiduePalette P) (hl : R'.leftOrder ∣ R.leftOrder)
  (hr : R'.rightOrder ∣ R.rightOrder)

open Classical in
/-- **A lift of a port current along the reduction**: zero at zero, otherwise a preimage under the two reductions. -/
def liftCurrent (c : R'.PortCurrent) : R.PortCurrent :=
  if c = 0 then 0 else
    (Function.surjInv (ZMod.ringHom_surjective (ZMod.castHom hl (ZMod R'.leftOrder))) c.1,
      Function.surjInv (ZMod.ringHom_surjective (ZMod.castHom hr (ZMod R'.rightOrder))) c.2)

/-- **The lift is a section of the reduction.** -/
theorem reduceCurrent_liftCurrent (c : R'.PortCurrent) : reduceCurrent R' hl hr (liftCurrent R' hl hr c) = c := by
  unfold liftCurrent
  split_ifs with h
  · rw [h, reduceCurrent_zero]
  · exact Prod.ext (Function.surjInv_eq _ _) (Function.surjInv_eq _ _)

/-- The lift of the zero current is zero. -/
theorem liftCurrent_zero : liftCurrent R' hl hr (0 : R'.PortCurrent) = 0 := by
  simp [liftCurrent]
/-- The lift of a zero list of currents is zero. -/
theorem liftCurrent_zero_fun {n : ℕ} :
    (fun i => liftCurrent R' hl hr ((0 : Fin n → R'.PortCurrent) i)) = 0 := by
  funext i
  exact liftCurrent_zero R' hl hr


/-- The lift of an appended list of currents is the appended list of the lifts. -/
theorem liftCurrent_append {m n : ℕ} (a : Fin m → R'.PortCurrent) (b : Fin n → R'.PortCurrent) :
    (fun i => liftCurrent R' hl hr (Fin.append a b i)) =
      Fin.append (fun i => liftCurrent R' hl hr (a i)) (fun i => liftCurrent R' hl hr (b i)) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

end Lift

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}

/-- **A member of the local bank is a member of the bank of the fine palette at the lifted currents.** -/
theorem LocalToFine.mem_lift (h : LocalToFine D period X hl hr) {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z]
    {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (hT : T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v p p' J K) :
    T ∈ X.palette.currentCodeMapBank u v
      (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))
      (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) J K := by
  apply h
  have e1 : (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      (liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))) = p :=
    funext fun i => reduceCurrent_liftCurrent _ hl hr _
  have e2 : (fun i => reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      (liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i))) = p' :=
    funext fun i => reduceCurrent_liftCurrent _ hl hr _
  rw [e1, e2]
  exact hT

/-- **A scaled member of the local bank is a scaled member of the bank of the fine palette at the lifted
currents.** -/
theorem LocalToFine.scaledMem_lift (h : LocalToFine D period X hl hr) {a b : ℕ} {Y Z : Type} [Fintype Y]
    [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (hT : T ∈ (FramedCyclicPresentation.localPalette D period).ScaledMem u v p p' J K) :
    T ∈ X.palette.ScaledMem u v
      (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p i))
      (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr (p' i)) J K := by
  obtain ⟨c, hc, hm⟩ := hT
  exact ⟨c, hc, h.mem_lift hm⟩

end SymPlGH.Evaluation.Odd.Record
