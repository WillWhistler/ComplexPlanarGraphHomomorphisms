module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeMarkWordWriter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFieldWriter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeTranslation
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicSelector

/-!
# Fixed periodic selectors of field words

A fixed two-dimensional table of finite words is compiled by two
charged list lookups. The selector is total on arbitrary numeric
inputs and agrees with the typed table at valid residue and mark
indices.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Reduction.Exact

abbrev N_twoSortedFramedGaugePeriodicWordSelector := BitEncoding.nat

/-- Select a fixed word by degree residue and source mark, returning
the empty word on an out-of-range mark. -/
def periodicFieldWord (period arity : ℕ)
    (table : Fin period → Fin arity → List ℕ)
    (degree label : ℕ) : List ℕ :=
  ((List.ofFn fun residue : Fin period =>
      List.ofFn fun mark : Fin arity => table residue mark).getD
        (degree % period) []).getD label []

/-- A fixed residue-and-mark word table has a standard polynomial-time
binary selector; the table is a constant of the finite palette. -/
theorem periodicFieldWord_fp (period arity : ℕ)
    (table : Fin period → Fin arity → List ℕ) :
    FP (N_twoSortedFramedGaugePeriodicWordSelector.prod N_twoSortedFramedGaugePeriodicWordSelector) N_twoSortedFramedGaugePeriodicWordSelector.list
      (fun p => periodicFieldWord period arity table p.1 p.2) := by
  let ea := N_twoSortedFramedGaugePeriodicWordSelector.prod N_twoSortedFramedGaugePeriodicWordSelector
  let rows : List (List (List ℕ)) :=
    List.ofFn fun residue : Fin period =>
      List.ofFn fun mark : Fin arity => table residue mark
  have hdegree : FP ea N_twoSortedFramedGaugePeriodicWordSelector Prod.fst := fp_fst N_twoSortedFramedGaugePeriodicWordSelector N_twoSortedFramedGaugePeriodicWordSelector
  have hlabel : FP ea N_twoSortedFramedGaugePeriodicWordSelector Prod.snd := fp_snd N_twoSortedFramedGaugePeriodicWordSelector N_twoSortedFramedGaugePeriodicWordSelector
  have hmod : FP ea N_twoSortedFramedGaugePeriodicWordSelector (fun p : ℕ × ℕ => p.1 % period) :=
    PlanarHom.RadialPotts.Numeric.fp_mod hdegree (fp_const ea N_twoSortedFramedGaugePeriodicWordSelector period)
  have hrow : FP ea N_twoSortedFramedGaugePeriodicWordSelector.list.list
      (fun p : ℕ × ℕ => rows.getD (p.1 % period) []) :=
    ((fp_const ea N_twoSortedFramedGaugePeriodicWordSelector.list.list.list rows).pair hmod).comp
      (PlanarHom.FisherCodeMachines.fp_getD N_twoSortedFramedGaugePeriodicWordSelector.list.list [])
  exact (hrow.pair hlabel).comp
    (PlanarHom.FisherCodeMachines.fp_getD N_twoSortedFramedGaugePeriodicWordSelector.list [])

/-- On a typed source mark, the total selector returns exactly the
word stored at that residue and mark. -/
theorem periodicFieldWord_fin (period arity : ℕ)
    (hperiod : 0 < period)
    (table : Fin period → Fin arity → List ℕ)
    (degree : ℕ) (label : Fin arity) :
    periodicFieldWord period arity table degree label.val =
      table ⟨degree % period, Nat.mod_lt _ hperiod⟩ label := by
  unfold periodicFieldWord
  have hrow :
      (List.ofFn fun residue : Fin period =>
        List.ofFn fun mark : Fin arity => table residue mark).getD
          (degree % period) [] =
        List.ofFn (fun mark : Fin arity =>
          table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [Nat.mod_lt _ hperiod])]
    simp
  rw [hrow]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp)]
  simp

/-- A fixed typed word table supplies the costed numeric selector and
its agreement with every valid source mark. -/
theorem exists_periodicTypedFieldWordSelector
    (period arity target : ℕ) (hperiod : 0 < period)
    (table : Fin period → Fin arity → List (Fin target)) :
    ∃ word : ℕ → ℕ → List ℕ,
      FP (N_twoSortedFramedGaugePeriodicWordSelector.prod N_twoSortedFramedGaugePeriodicWordSelector) N_twoSortedFramedGaugePeriodicWordSelector.list (fun p => word p.1 p.2) ∧
        ∀ degree (mark : Fin arity),
          word degree mark.val =
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark).map Fin.val := by
  refine ⟨periodicFieldWord period arity
      (fun residue mark => (table residue mark).map Fin.val),
    periodicFieldWord_fp period arity _, ?_⟩
  intro degree mark
  exact periodicFieldWord_fin period arity hperiod
    (fun residue mark => (table residue mark).map Fin.val) degree mark

end SymPlGH.TwoSorted
