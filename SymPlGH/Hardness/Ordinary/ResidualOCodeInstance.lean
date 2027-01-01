module

public import SymPlGH.Hardness.Ordinary.OuterCrossAtom
public import SymPlGH.Hardness.Ordinary.OuterCrossedBuilder
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Hardness.Ordinary.ResidualSeedCore

/-!
# The crossed test on the outer code from the drawn atoms

* `seedAtom`: the tree core of the first available binary `Y` glued to the
  base/outer squares, with `6` loops of the average of `X` and `9` of that of
  `E`; plane with ports `o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃`, tallies zero, linked, and
  value the block factor times the class sums of `Y` (`seedAtom_value`).
* `o_code_test_statement`: the crossed test on the outer code at every level, by
  `rankOne_of_atoms` with the crossing atom `crossAtom` and the seed atom.
* `exact_o_crossed_test`: the exact crossed test on the outer code of every
  separated chart (`exactOCrossedTest_of`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators ComplexConjugate Classical

variable {b : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)
variable {nT : ℕ}

/-- The right seed atom of the first available binary. -/
def seedAtom (k : LabelKit b (nT + 1)) : Gadget b 8 :=
  loopN (loopN (gluedGadget (liftCore (treeCore (k.lab 0) k.indE)) k.hp k.hp k.hm k.hm k.indX k.indX
    k.indE k.indE) 1 k.avX 6) 0 k.avE 9

/-! ### The seed atom -/

/-- The first available binary read in `ℂ`. -/
def firstC (Ts : Fin (nT + 1) → Matrix ι ι ℝ) : Matrix ι ι ℂ := (Ts 0).map (fun r => (r : ℂ))

/-- **The value of the seed atom**: the block factor times the class sums of
the first available binary. -/
theorem seedAtom_value {K : Type} [Field K] (ce : K →+* ℂ) (hsym : ∀ i j, H i j = H j i)
    (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Ts : Fin (nT + 1) → Matrix ι ι ℝ) (M : Fin b → Matrix ι ι K) (k : LabelKit b (nT + 1))
    (reads : k.Reads ce H X (hadamardColumnDual H hH X) Ts M) (y : Fin 8 → ι) :
    ce ((seedAtom k).value M y) =
      if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
        (hadamardColumnDual H hH X).r (y 0) (y 6) ∧ (hadamardColumnDual H hH X).r (y 2) (y 4)
      then outerSum (hadamardColumnDual H hH X) (firstC Ts) (y 0) (y 2) else 0 := by
  unfold seedAtom
  rw [loopN_value, loopN_value, map_mul, map_mul, map_pow, map_pow,
    diag_avX hH X ce a wX Ts M k reads, diag_avE hH X ce e wE Ts M k reads,
    glued_reads hH X ce hsym Ts M k reads (liftCore (treeCore (k.lab 0) k.indE))
      (fun k₀ _ k₁ k₂ _ k₃ => seedCore (hadamardColumnDual H hH X) (firstC Ts) k₀ k₁ k₂ k₃)
      (fun z => by
        rw [liftCore_value, treeCore_value_map M ce (hadamardColumnDual H hH X) (firstC Ts) (k.lab 0) k.indE
          reads.indE (fun u v => by rw [reads.lab]; rfl)]
        rfl) y]
  have h := seed_normalised_glued hH X a e wX wE sat (firstC Ts) ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7]
  have hg : gluedB H X (hadamardColumnDual H hH X)
      (fun k₀ _ k₁ k₂ _ k₃ => seedCore (hadamardColumnDual H hH X) (firstC Ts) k₀ k₁ k₂ k₃)
      ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7] =
      glued H X (hadamardColumnDual H hH X) (seedCore (hadamardColumnDual H hH X) (firstC Ts))
        ![y 0, y 2, y 4, y 6] ![y 1, y 3, y 5, y 7] := rfl
  rw [hg, show ∀ u v w : ℂ, u * v * w = v * w * u from fun u v w => by ring, h]
  rfl

/-- The seed atom is linked. -/
theorem seedAtom_linked (k : LabelKit b (nT + 1)) : Linked (seedAtom k) :=
  loopN_linked _ _ _ _ (loopN_linked _ _ _ _ (gluedGadget_linked_of_linkedOn _ _ _ _ _ _ _ _ _
    (liftCore_linkedOn _ (treeCore_linked _ _))))

/-- With charged kit labels, the seed atom has zero tally. -/
theorem seedAtom_tallied (k : LabelKit b (nT + 1)) (charge : Fin b → ℤ) (chg : k.Charged charge) :
    Tallied (seedAtom k) charge (fun _ => 0) :=
  loopN_tallied charge _ _ _ _ chg.avE (loopN_tallied charge _ _ _ _ chg.avX
    (glued_tallied charge k chg _ (treeCore_tallied charge _ _ (chg.lab 0) chg.indE)))

end SymPlGH.Hardness.Ordinary.Outer

namespace SymPlGH.Hardness.Ordinary

open Outer SymPlGH.TwoSorted SymPlGH.Core

/-- The outer sum depends on its arguments only through their `E`-classes. -/
theorem outerSumR_congr {ι : Type} [Fintype ι] (E : Setoid ι) (Y : Matrix ι ι ℝ) {z₁ z₂ z₁' z₂' : ι}
    (h₁ : E.r z₁ z₁') (h₂ : E.r z₂ z₂') : outerSumR E Y z₁ z₂ = outerSumR E Y z₁' z₂' := by
  apply Complex.ofReal_injective
  rw [← outerSum_ofReal, ← outerSum_ofReal, outerSum_congr E _ h₁ h₂]

/-- **The crossed test on the outer code at every level.** -/
theorem o_code_test_statement : OCodeTestStatement := by
  intro h host nonhard ι _ _ H hH hsym Av access X a e Y avX avE avXa avEe wX wE sat incl avY symmY psdY nnY
    z z' hne
  set E := hadamardColumnDual H hH X with hE
  let NB : Quotient X → Fin (setoidCount E) → Fin (setoidCount E) → ℝ :=
    fun _ k₁ k₂ => outerSumR E Y (setoidRep E k₁) (setoidRep E k₂)
  have toRep : ∀ u v, outerSumR E Y u v = NB (Quotient.mk X u) (setoidIndex E u) (setoidIndex E v) :=
    fun u v => outerSumR_congr E Y (setoidRep_rel E u) (setoidRep_rel E v)
  have key := rankOne_of_atoms hH X host nonhard hsym Av access a e wX wE sat avX avE avXa avEe
    (nT := 1) ![Y] (fun i => by fin_cases i; exact avY)
    (fun k => crossAtom k)
    (fun ce M k reads y => crossAtom_value hH X ce hsym a e wX wE sat incl ![Y] M k reads y)
    (fun k => crossAtom_linked k) (fun k charge chg => crossAtom_tallied k charge chg)
    NB (fun k => seedAtom k)
    (fun ce M k reads y => by
      rw [seedAtom_value hH X ce hsym a e wX wE sat ![Y] M k reads y]
      have : outerSum E (firstC ![Y]) (y 0) (y 2) =
          ((NB (Quotient.mk X (y 1)) (setoidIndex E (y 0)) (setoidIndex E (y 2)) : ℝ) : ℂ) := by
        rw [← toRep]
        exact outerSum_ofReal E Y (y 0) (y 2)
      rw [this])
    (fun k => seedAtom_linked k) (fun k charge chg => seedAtom_tallied k charge chg)
    (fun _ k₁ k₂ => outerSumR_symm E symmY _ _) (fun _ k₁ k₂ => outerSumR_nonneg E nnY _ _)
    (fun _ k₁ k₂ hk => outerSumR_diag_ne_zero E psdY symmY hk)
  rw [toRep z z', toRep z' z, toRep z z, toRep z' z'] at *
  exact key (Quotient.mk X z) _ _ hne

/-- **The exact crossed test on the outer code of every separated chart.** -/
theorem exact_o_crossed_test {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (nh : ¬ SymPlGH.GHStatement.IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) : ExactOCrossedTest C :=
  exactOCrossedTest_of o_code_test_statement nh hX C

end SymPlGH.Hardness.Ordinary
