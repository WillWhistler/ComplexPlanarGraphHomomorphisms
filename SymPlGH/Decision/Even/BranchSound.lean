module

public import SymPlGH.Decision.Even.SoundEnd
public import SymPlGH.Decision.Bounded.Shapes

/-!
# Soundness of the sorted even branch from its four inputs

Lemma 45.1 (in the sorted case the primary checks are run; a failed test rules out finite type, and at success
the equivalence of Theorem 11.1 gives one cyclic datum) with Section 42 and Theorem 41.3.
At a sorted sheet, a passing certificate of the even branch supplies (`EvenSoundInputs`):

* the cyclic datum `C` of Theorem 11.1 with an embedding `e` of its field;
* the names, the frame and rules of the interval calculation and lists closed under the rules, with
  the head and tail tests on the test vectors (Theorem 42.2), at digit exponents detecting torsion at a period `N`;
* the containment of every neutral table of `C`: its reading is a nonzero multiple of a table with values in
  `ℚ(ζ_N)` whose mixed replica, times a nonzero scalar, is a finite sum of end readings Theorem 42.1;
* the decision direction of Theorem 11.1 (`bridge`): flat neutral tables of `C` give flat exact-degree
  tables of the sheet.

`EvenSoundInputs.frt` gives finite raw type (`frt_of_endReadings_sheet`), and
`branchSoundBP_sortedEven` gives soundness of the branch in the bounded form when every passing
certificate supplies the inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even

open SymPlGH.TwoSorted SymPlGH.Decision.Replica SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Arithmetic

/-- **The inputs of the soundness of the even branch** at the sheet `Sh` (Theorems 41.3 and 42.1). -/
structure EvenSoundInputs (Sh : EdgeProblem) (sheet : Sh.IsSheet) where
  /-- The size and period of the cyclic datum. -/
  q : ℕ
  entryPeriod : ℕ
  /-- The cyclic datum of Theorem 11.1. -/
  P : Presentation q q
  R : ResiduePalette P
  D : FramedProductData P R
  C : FramedCyclicPresentation D entryPeriod
  /-- The embedding of its field. -/
  e : C.field.K →+* ℂ
  /-- The period of the cyclotomic field and the digit exponents of the mixed replica, `p + 1` digits. -/
  N : ℕ
  p : ℕ
  lam : Fin (p + 1) → ℕ
  hlam : DetectsTorsion N lam
  /-- The names, with `H_0 = ℂ`. -/
  ι : Type
  Hc : ι → Type
  finHc : ∀ i, Fintype (Hc i)
  decHc : ∀ i, DecidableEq (Hc i)
  Nm : NameData (K := ℂ) Hc
  /-- The frame and rules of the interval calculation (Section 42). -/
  F : IntervalFrame (K := ℂ) (Fin (p + 1) → Fin q) Hc
  Rl : ∀ t, Set (Rule ℂ F.V t)
  /-- The lists of Theorem 42.2, closed under the rules. -/
  L : ∀ t, Set (F.V t)
  hL : ∀ t, ∀ r ∈ Rl t, ∀ x : ∀ i, F.V (r.input i),
    (∀ i, x i ∈ L (r.input i)) → r.map x ∈ Submodule.span ℂ (L t)
  /-- The head and tail tests on the test vectors (Theorem 41.3). -/
  tests : ∀ v ∈ testVectors (N := Nm) (F := F) L, ∀ x y,
    zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y)
  /-- **The containment** (Theorem 42.1): the reading of every neutral table is a nonzero multiple of a table with
  values in `ℚ(ζ_N)` whose mixed replica, times a nonzero scalar, is a finite sum of end readings. -/
  contain : ∀ f ∈ C.leftNeutralTables,
    ∃ (g : Fin q × Fin q → cycField N) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ),
        (∀ t ∈ terms, EndReading Nm F Rl t) ∧ zipL (p + 1) terms.sum = c • mixedReplica N lam g
  /-- **The decision direction of Theorem 11.1.** -/
  bridge : (∀ f ∈ C.leftNeutralTables, SymPlGH.HasTorsionRatios f) → Sh.ExactFlat (Sh.sheetPeriod sheet)

attribute [instance] EvenSoundInputs.finHc EvenSoundInputs.decHc

/-- **The inputs give finite raw type.** -/
theorem EvenSoundInputs.frt {Sh : EdgeProblem} {sheet : Sh.IsSheet} (I : EvenSoundInputs Sh sheet) :
    Sh.FRT :=
  frt_of_endReadings_sheet I.C I.e I.hlam I.Nm I.F I.Rl I.L I.hL I.tests I.contain sheet I.bridge

end SymPlGH.Decision.Even
