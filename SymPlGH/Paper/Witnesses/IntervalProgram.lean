module

public import SymPlGH.Paper.Witnesses.Interval
public import SymPlGH.Complexity.Structured.IntegerArithmetic

/-!
# The interval rule in polynomial time

The rule `step` and its inverse `down` (Section 48) as structured
programs on binary integers: both read only the signs and magnitudes of the two
child imbalances, compare and add or subtract magnitudes.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

theorem integerSignedMagnitude_eq (z : ℤ) :
    integerSignedMagnitude z = (decide (z < 0), z.natAbs) := by
  cases z with
  | ofNat n =>
      rw [integerSignedMagnitude_ofNat]
      simp
  | negSucc n =>
      rw [integerSignedMagnitude_negSucc]
      simp

/-- The outcome of the rule as a tagged natural: `true` for a pair. -/
def stepCode : StepOutcome → Bool × ℕ
  | .up r => (false, r)
  | .pair r => (true, r)

theorem stepCode_injective : Function.Injective stepCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [stepCode]

theorem decide_opposite (a b : ℤ) :
    decide (Opposite a b) =
      (decide (0 < a.natAbs) && decide (0 < b.natAbs) && (decide (a < 0) != decide (b < 0))) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide]
  unfold Opposite
  omega

abbrev IntervalProgram.Z := intBitEncoding
open IntervalProgram
abbrev IntervalProgram.N := natBitEncoding
abbrev IntervalProgram.B := boolBitEncoding

/-- Signs, magnitudes, the minimum magnitude and the opposite-sign test of two
integers. -/
noncomputable def pairDataProgram {Input : Type} {I : BitEncoding Input}
    (a b : Program Input ℤ I Z) :
    Program Input (Bool × (ℕ × (ℕ × ℕ))) I (prodBitEncoding B
        (prodBitEncoding N (prodBitEncoding N N))) := by
  let sa := integerSignedMagnitudeProgram.comp a
  let sb := integerSignedMagnitudeProgram.comp b
  let signA := (projectFirst B N).comp sa
  let signB := (projectFirst B N).comp sb
  let ma := (projectSecond B N).comp sa
  let mb := (projectSecond B N).comp sb
  let posA := lessThan.comp ((constant I N 0).fanout ma)
  let posB := lessThan.comp ((constant I N 0).fanout mb)
  let opp := (ofFiniteDomain (prodBitEncoding B (prodBitEncoding B (prodBitEncoding B B))) B
    (fun x : Bool × Bool × Bool × Bool => x.1 && x.2.1 && (x.2.2.1 != x.2.2.2))).comp
      (posA.fanout (posB.fanout (signA.fanout signB)))
  let mn := (selectByBool N).comp ((lessThan.comp (ma.fanout mb)).fanout (ma.fanout mb))
  exact opp.fanout (ma.fanout (mb.fanout mn))

theorem pairDataProgram_run {Input : Type} {I : BitEncoding Input}
    (a b : Program Input ℤ I Z) (x : Input) :
    (pairDataProgram a b).run x =
      (decide (Opposite (a.run x) (b.run x)), (a.run x).natAbs, (b.run x).natAbs,
        min (a.run x).natAbs (b.run x).natAbs) := by
  simp +zetaDelta only [pairDataProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, integerSignedMagnitudeProgram_run, integerSignedMagnitude_eq, constant_run,
    lessThan_run, ofFiniteDomain_run, selectByBool_run]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
  · exact (decide_opposite _ _).symm
  · by_cases h : (a.run x).natAbs < (b.run x).natAbs <;> simp [h, min_def] <;> omega

/-- **The inverse rule `down` in polynomial time.** -/
noncomputable def downProgram :
    Program ((ℤ × ℤ) × ℕ) (Bool × ℕ) (prodBitEncoding (prodBitEncoding Z Z) N)
      (prodBitEncoding B N) := by
  let I := prodBitEncoding (prodBitEncoding Z Z) N
  let a := (projectFirst Z Z).comp (projectFirst (prodBitEncoding Z Z) N)
  let b := (projectSecond Z Z).comp (projectFirst (prodBitEncoding Z Z) N)
  let r : Program _ ℕ I N := projectSecond (prodBitEncoding Z Z) N
  let d := pairDataProgram a b
  let opp := (projectFirst B _).comp d
  let ma := (projectFirst N _).comp ((projectSecond B _).comp d)
  let mb := (projectFirst N N).comp ((projectSecond N _).comp ((projectSecond B _).comp d))
  let mn := (projectSecond N N).comp ((projectSecond N _).comp ((projectSecond B _).comp d))
  let oppOut := (lessThan.comp (ma.fanout mb)).fanout (add.comp (r.fanout mn))
  let lowOut := (constant I B false).fanout r
  let highOut := (constant I B true).fanout (subtract.comp (r.fanout ma))
  let nonOut := (selectByBool (prodBitEncoding B N)).comp
    ((lessThan.comp (r.fanout ma)).fanout (lowOut.fanout highOut))
  exact ((selectByBool (prodBitEncoding B N)).comp (opp.fanout (oppOut.fanout nonOut))).transport
    (fun x => down x.1.1 x.1.2 x.2) (by
      rintro ⟨⟨a, b⟩, r⟩
      simp +zetaDelta only [Program.fanout_run, Program.comp_run, projectFirst_run,
          projectSecond_run,
        pairDataProgram_run, constant_run, lessThan_run, selectByBool_run, add_run, subtract_run,
        down, decide_eq_true_eq]
      split_ifs <;> simp_all)

@[simp] theorem downProgram_run (a b : ℤ) (r : ℕ) : downProgram.run ((a, b), r) = down a b r := rfl

/-- **The rule `step` in polynomial time**, on the tagged form of its outcome. -/
noncomputable def stepProgram :
    Program ((ℤ × ℤ) × (Bool × ℕ)) (Bool × ℕ)
      (prodBitEncoding (prodBitEncoding Z Z) (prodBitEncoding B N)) (prodBitEncoding B N) := by
  let I := prodBitEncoding (prodBitEncoding Z Z) (prodBitEncoding B N)
  let a := (projectFirst Z Z).comp (projectFirst (prodBitEncoding Z Z) (prodBitEncoding B N))
  let b := (projectSecond Z Z).comp (projectFirst (prodBitEncoding Z Z) (prodBitEncoding B N))
  let sr := projectSecond (prodBitEncoding Z Z) (prodBitEncoding B N)
  let s : Program _ Bool I B := (projectFirst B N).comp sr
  let r : Program _ ℕ I N := (projectSecond B N).comp sr
  let d := pairDataProgram a b
  let opp := (projectFirst B _).comp d
  let ma := (projectFirst N _).comp ((projectSecond B _).comp d)
  let mn := (projectSecond N N).comp ((projectSecond N _).comp ((projectSecond B _).comp d))
  let pairOut := (constant I B true).fanout r
  let tailOut := (constant I B false).fanout (subtract.comp (r.fanout mn))
  let oppOut := (selectByBool (prodBitEncoding B N)).comp
    ((lessThan.comp (r.fanout mn)).fanout (pairOut.fanout tailOut))
  let nonOut := (constant I B false).fanout ((selectByBool N).comp
    (s.fanout ((add.comp (ma.fanout r)).fanout r)))
  exact ((selectByBool (prodBitEncoding B N)).comp (opp.fanout (oppOut.fanout nonOut))).transport
    (fun x => stepCode (step x.1.1 x.1.2 x.2.1 x.2.2)) (by
      rintro ⟨⟨a, b⟩, s, r⟩
      simp +zetaDelta only [Program.fanout_run, Program.comp_run, projectFirst_run,
          projectSecond_run,
        pairDataProgram_run, constant_run, lessThan_run, selectByBool_run, add_run, subtract_run,
        step, decide_eq_true_eq]
      split_ifs <;> simp_all [stepCode])

@[simp] theorem stepProgram_run (a b : ℤ) (s : Bool) (r : ℕ) :
    stepProgram.run ((a, b), (s, r)) = stepCode (step a b s r) := rfl

end SymPlGH.Paper.Witnesses
