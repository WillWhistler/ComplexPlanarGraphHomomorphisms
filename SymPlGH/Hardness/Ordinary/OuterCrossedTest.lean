module

public import SymPlGH.Hardness.Ordinary.ResidualOCodeColours
public import SymPlGH.Hardness.Ordinary.OuterLabelKit
public import SymPlGH.Problem.CableAtoms
public import SymPlGH.Problem.CableFamilyLift
public import SymPlGH.Problem.RealPresentation

/-!
# The crossed test of width two from a seed core

Reading the width-two atoms on pair colours (base strand, outer strand).

* `rightPins_eq`, `leftPins_eq`: the pins of a right atom read
  `o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃` (outer strand first), those of a left atom
  `b₀ o₀ b₁ o₁`.
* `tied_iff`: all base strands lie in one class of `X` exactly when
  consecutive ones are related.
* `crossOO_normalised_glued`, `eq_normalised`: the normalised values of the
  crossing and of the equality atom on pair colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators ComplexConjugate Classical

variable {ι : Type} [Fintype ι]

/-- The pins of a right atom of arity four on pair colours. -/
theorem rightPins_eq (x : Fin 4 → Fin (Fintype.card (Fin 2 → ι))) (h : 4 * 2 = 8) :
    (fun q : Fin 8 => strandPins (pairColour ι) true x (Fin.cast h.symm q)) =
      ![pairColour ι (x 0) 1, pairColour ι (x 0) 0, pairColour ι (x 1) 1, pairColour ι (x 1) 0,
        pairColour ι (x 2) 1, pairColour ι (x 2) 0, pairColour ι (x 3) 1, pairColour ι (x 3) 0] := by
  funext q
  fin_cases q <;> simp [strandPins, strandEdge, strandIndex, strand, Fin.rev]

/-- The pins of a left atom of arity two on pair colours. -/
theorem leftPins_eq (x : Fin 2 → Fin (Fintype.card (Fin 2 → ι))) (h : 2 * 2 = 4) :
    (fun q : Fin 4 => strandPins (pairColour ι) false x (Fin.cast h.symm q)) =
      ![pairColour ι (x 0) 0, pairColour ι (x 0) 1, pairColour ι (x 1) 0, pairColour ι (x 1) 1] := by
  funext q
  fin_cases q <;> simp [strandPins, strandEdge, strandIndex, strand]

omit [Fintype ι] in
/-- All base strands in one class of `X`. -/
theorem tied_iff (X : Setoid ι) (c : Fin 4 → ι) :
    (∀ p q, Quotient.mk X (c p) = Quotient.mk X (c q)) ↔
      X.r (c 0) (c 1) ∧ X.r (c 1) (c 2) ∧ X.r (c 2) (c 3) := by
  constructor
  · intro h
    exact ⟨Quotient.exact (h 0 1), Quotient.exact (h 1 2), Quotient.exact (h 2 3)⟩
  · rintro ⟨h01, h12, h23⟩
    have all : ∀ p, Quotient.mk X (c p) = Quotient.mk X (c 0) := by
      intro p
      fin_cases p
      · rfl
      · exact (Quotient.sound h01).symm
      · exact (Quotient.sound (X.trans h01 h12)).symm
      · exact (Quotient.sound (X.trans (X.trans h01 h12) h23)).symm
    intro p q
    rw [all p, all q]

omit [Fintype ι] in
/-- Two colours are tied exactly when they are related. -/
theorem tied_iff_two (X : Setoid ι) (c : Fin 2 → ι) :
    (∀ p q, Quotient.mk X (c p) = Quotient.mk X (c q)) ↔ X.r (c 0) (c 1) := by
  constructor
  · intro h; exact Quotient.exact (h 0 1)
  · intro h01 p q
    have all : ∀ p, Quotient.mk X (c p) = Quotient.mk X (c 0) := by
      intro p; fin_cases p
      · rfl
      · exact (Quotient.sound h01).symm
    rw [all p, all q]

variable [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- **The normalised crossing on the glued form.** -/
theorem crossOO_normalised_glued (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (incl : X ≤ hadamardColumnDual H hH X) (o b : Fin 4 → ι) :
    ((a : ℂ)⁻¹) ^ 7 * ((e : ℂ)⁻¹) ^ 12 *
        glued H X (hadamardColumnDual H hH X) (projectedSquare H (hadamardColumnDual H hH X)) o b =
      if (hadamardColumnDual H hH X).r (o 0) (o 2) ∧ (hadamardColumnDual H hH X).r (o 1) (o 3) ∧
        X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then 1 else 0 := by
  rw [← crossOOGadget_eq_glued, ← crossOOGraph_eq_gadget]
  exact crossOOGraph_normalised hH X a e wX wE sat incl o b

/-- **The normalised seed on the glued form.** -/
theorem seed_normalised_glued (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Y : Matrix ι ι ℂ) (o b : Fin 4 → ι) :
    ((a : ℂ)⁻¹) ^ 6 * ((e : ℂ)⁻¹) ^ 9 *
        glued H X (hadamardColumnDual H hH X) (seedCore (hadamardColumnDual H hH X) Y) o b =
      if X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) ∧
        (hadamardColumnDual H hH X).r (o 0) (o 3) ∧ (hadamardColumnDual H hH X).r (o 1) (o 2) then
        outerSum (hadamardColumnDual H hH X) Y (o 0) (o 1) else 0 := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero X a wX (o 0)
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero _ e wE (o 0)
  rw [← seedGadget, seedGadget_eq hH X a e wX wE sat]
  split_ifs
  · field_simp
  · simp

/-- **The normalised equality atom**: with the class averages on the four
spokes and the four loops, the base/outer square reads `(a e)⁻² [b₀ ~X b₁][o₀ ~E o₁]`. -/
theorem eq_normalised (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (b₀ o₀ b₁ o₁ : ι) :
    ((a : ℂ)⁻¹) ^ 4 * ((e : ℂ)⁻¹) ^ 4 * baseOuterSquare H X (hadamardColumnDual H hH X) b₀ o₀ b₁ o₁ =
      if X.r b₀ b₁ ∧ (hadamardColumnDual H hH X).r o₀ o₁ then (((a * e : ℕ) : ℂ)⁻¹) ^ 2 else 0 := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero X a wX b₀
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast width_ne_zero _ e wE b₀
  rw [baseOuterSquare_eq hH X a e wX wE sat]
  split_ifs
  · push_cast; field_simp
  · simp

omit [DecidableEq ι] in
/-- The class average read in `ℂ`. -/
theorem classAverage_complex (S : Setoid ι) (w : ℕ) (wS : ClassAverageWidth S w) (u v : ι) :
    ((matrixClassAverage S u v : ℝ) : ℂ) = if S.r u v then ((w : ℂ))⁻¹ else 0 := by
  unfold matrixClassAverage
  rw [wS u]
  split_ifs <;> simp

/-- **The value of the left equality atom on pair colours.** -/
theorem eqAtom_value {K : Type} [Field K] {b nT : ℕ} (ce : K →+* ℂ) (hsym : ∀ i j, H i j = H j i)
    (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Ts : Fin nT → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b nT)
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → ι))) :
    ce ((eqGadget k.hp k.hm k.hm k.avX k.avE).value M
        ![pairColour ι (x 0) 0, pairColour ι (x 0) 1, pairColour ι (x 1) 0, pairColour ι (x 1) 1]) =
      if (∀ p q, Quotient.mk X (pairColour ι (x p) 0) = Quotient.mk X (pairColour ι (x q) 0)) then
        (((a * e : ℕ) : ℂ)⁻¹) ^ 2 *
          (if outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 1)
            then 1 else 0)
      else 0 := by
  rw [eqGadget_value M ce H X (hadamardColumnDual H hH X) ((a : ℂ)⁻¹) ((e : ℂ)⁻¹) k.hp k.hm k.hm k.avX k.avE
    reads.hp (fun u v => by rw [reads.hm, hsym]) reads.hm
    (fun u v => by rw [reads.avX, classAverage_complex X a wX])
    (fun u v => by rw [reads.avE, classAverage_complex _ e wE])]
  have hm := eq_normalised hH X a e wX wE sat (pairColour ι (x 0) 0) (pairColour ι (x 0) 1)
    (pairColour ι (x 1) 0) (pairColour ι (x 1) 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hm]
  have ht := tied_iff_two X (fun p => pairColour ι (x p) 0)
  have hk : outerClass (hadamardColumnDual H hH X) (x 0) = outerClass (hadamardColumnDual H hH X) (x 1) ↔
      (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 1) 1) :=
    setoidIndex_eq_iff _ _ _
  by_cases h1 : X.r (pairColour ι (x 0) 0) (pairColour ι (x 1) 0)
  · rw [ite_eq_left (ht.mpr h1)]
    by_cases h2 : (hadamardColumnDual H hH X).r (pairColour ι (x 0) 1) (pairColour ι (x 1) 1)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (hk.mpr h2), mul_one]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 (hk.mp h)), mul_zero]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 (ht.mp h))]


end SymPlGH.Hardness.Ordinary.Outer
