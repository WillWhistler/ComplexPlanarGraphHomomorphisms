module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFieldWriter
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# Fixed periodic selectors for framed field tables

A fixed table indexed by a degree residue and an input field label is
compiled into a polynomial-time binary selector. The selector returns
zero on labels outside the table and agrees exactly with the typed
table on every valid mark. The period and table are fixed by the
palette, so their finite control is independent of the query size.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted
open PlanarHom.Complexity
open PairProjectionMachines

abbrev TwoSortedFramedGaugePeriodicSelector.N := BitEncoding.nat
open TwoSortedFramedGaugePeriodicSelector

/-- Select a fixed output label by the degree residue and input mark.
The zero default makes the function total on arbitrary binary words. -/
def periodicFieldLabel (period arity : ℕ)
    (table : Fin period → Fin arity → ℕ)
    (degree label : ℕ) : ℕ :=
  ∑ pair : Fin period × Fin arity,
    if degree % period = pair.1.val then
      if label = pair.2.val then table pair.1 pair.2 else 0
    else 0

private theorem fp_finiteNatSum {A I : Type} [DecidableEq I]
    (ea : PlanarHom.Complexity.BitEncoding A) (S : Finset I) (f : A → I → ℕ) :
    (∀ i ∈ S, FP ea N (fun a => f a i)) →
      FP ea N (fun a => ∑ i ∈ S, f a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simpa using (fp_const ea N 0)
  | @insert i S hi ih =>
      intro hf
      have hfi := hf i (by simp)
      have hfs : ∀ j ∈ S, FP ea N (fun a => f a j) := by
        intro j hj
        exact hf j (by simp [hj])
      have hsum := PlanarHom.RadialPotts.Numeric.fp_add hfi (ih hfs)
      exact hsum.congr (by intro a; simp [Finset.sum_insert hi])

/-- Every fixed residue-and-mark table has a standard polynomial-time
binary selector. -/
theorem periodicFieldLabel_fp (period arity : ℕ)
    (table : Fin period → Fin arity → ℕ) :
    FP (N.prod N) N
      (fun p => periodicFieldLabel period arity table p.1 p.2) := by
  classical
  let ea := N.prod N
  have hdegree : FP ea N Prod.fst := fp_fst N N
  have hlabel : FP ea N Prod.snd := fp_snd N N
  have hmod : FP ea N (fun p : ℕ × ℕ => p.1 % period) :=
    PlanarHom.RadialPotts.Numeric.fp_mod hdegree (fp_const ea N period)
  have hterm (pair : Fin period × Fin arity) :
      FP ea N (fun p : ℕ × ℕ =>
        if p.1 % period = pair.1.val then
          if p.2 = pair.2.val then table pair.1 pair.2 else 0
        else 0) := by
    have hr : FP ea BitEncoding.bool
        (fun p : ℕ × ℕ => decide (p.1 % period = pair.1.val)) :=
      PlanarHom.RadialPotts.Numeric.fp_eq hmod
        (fp_const ea N pair.1.val)
    have hi : FP ea BitEncoding.bool
        (fun p : ℕ × ℕ => decide (p.2 = pair.2.val)) :=
      PlanarHom.RadialPotts.Numeric.fp_eq hlabel
        (fp_const ea N pair.2.val)
    exact (hr.ite (hi.ite (fp_const ea N (table pair.1 pair.2))
      (fp_const ea N 0)) (fp_const ea N 0)).congr (by intro p; simp)
  have hsum := fp_finiteNatSum ea
    (Finset.univ : Finset (Fin period × Fin arity))
    (fun p pair =>
      if p.1 % period = pair.1.val then
        if p.2 = pair.2.val then table pair.1 pair.2 else 0
      else 0)
    (by intro pair _; exact hterm pair)
  exact hsum.congr (by intro p; rfl)

/-- On a typed input mark, the total selector reads the selected
table entry exactly. -/
theorem periodicFieldLabel_fin (period arity : ℕ)
    (hperiod : 0 < period)
    (table : Fin period → Fin arity → ℕ)
    (degree : ℕ) (label : Fin arity) :
    periodicFieldLabel period arity table degree label.val =
      table ⟨degree % period, Nat.mod_lt _ hperiod⟩ label := by
  let chosen : Fin period × Fin arity :=
    (⟨degree % period, Nat.mod_lt _ hperiod⟩, label)
  have htest (pair : Fin period × Fin arity) :
      (degree % period = pair.1.val ∧ label.val = pair.2.val) ↔
        pair = chosen := by
    constructor
    · rintro ⟨hr, hi⟩
      apply Prod.ext
      · exact Fin.ext hr.symm
      · exact Fin.ext hi.symm
    · intro h
      subst pair
      simp [chosen]
  calc
    periodicFieldLabel period arity table degree label.val =
        ∑ pair : Fin period × Fin arity,
          if pair = chosen then table pair.1 pair.2 else 0 := by
      unfold periodicFieldLabel
      apply Finset.sum_congr rfl
      intro pair _
      by_cases h : pair = chosen
      · subst pair
        simp [chosen]
      · by_cases hr : degree % period = pair.1.val
        · have hi : label.val ≠ pair.2.val := by
            intro hi
            exact h ((htest pair).mp ⟨hr, hi⟩)
          simp [h, hr, hi]
        · simp [h, hr]
    _ = table chosen.1 chosen.2 := by simp
    _ = table ⟨degree % period, Nat.mod_lt _ hperiod⟩ label := rfl

/-- A fixed typed residue table supplies both a total polynomial-time
numeric selector and its exact agreement on valid palette labels. -/
theorem exists_periodicTypedFieldSelector
    (period arity target : ℕ) (hperiod : 0 < period)
    (table : Fin period → Fin arity → Fin target) :
    ∃ label : ℕ → ℕ → ℕ,
      FP (N.prod N) N (fun p => label p.1 p.2) ∧
        ∀ degree (mark : Fin arity),
          label degree mark.val =
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark).val := by
  refine ⟨periodicFieldLabel period arity
    (fun residue mark => (table residue mark).val),
    periodicFieldLabel_fp period arity _, ?_⟩
  intro degree mark
  exact periodicFieldLabel_fin period arity hperiod
    (fun residue mark => (table residue mark).val) degree mark

end SymPlGH.TwoSorted
