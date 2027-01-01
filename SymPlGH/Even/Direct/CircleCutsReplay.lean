module

public import SymPlGH.Even.Direct.CircleCutsBound
public import SymPlGH.Even.Direct.CircleCutsCount
public import SymPlGH.Even.Direct.PrefixMoves
public import SymPlGH.Even.Direct.Replay.ReplayPolynomial

/-!
# The circle cuts along the replay

See Section 14.

The circle cuts of a state of the replay are the cuts of its owners, owner by owner (`circleCount_eq_nodeCutSum`). For
any count of the states: when every move of the schedule, from a state with the invariant of the prefixes, raises the
count by at most `B x`, the final state of the replay has at most the count of the seed plus `B x` per move
(`count_replay_le`), and when `B` and the count of the seed are polynomial in the size of the input, so is the count of
the replay (`countPolynomial_of_moves`), the length of the schedule being polynomial. The circle cuts are one such count
(`circleCount_replay_le`, `circleCutsPolynomial_of_moves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open scoped NumberField

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

omit [Fintype (CommGroup.torsion G)] in
/-- **The circle cuts of a state are those of its owners**, when the owner recipes read words of the program. -/
theorem circleCount_eq_nodeCutSum {s : DirectState MacroState G k}
    (hwf : ∀ v ∈ s.1.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.1.length) :
    circleCount listOne tsrc rail s = nodeCutSum listOne tsrc rail s.1.1.1 s.1.1.2.2 :=
  length_circleCuts_respellState listOne tsrc rail hwf

omit [Fintype (CommGroup.torsion G)] in
/-- **The circle cuts of a state given as a pair**, its owner recipes reading words of its program. -/
theorem circleCount_pair (m : MacroState) (e : ScalarLedger G k)
    (hwf : ∀ v ∈ m.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.1.length) :
    circleCount listOne tsrc rail ((m, e) : DirectState MacroState G k) = nodeCutSum listOne tsrc rail m.1.1 m.1.2.2 :=
  length_circleCuts_respellState listOne tsrc rail hwf

variable [NumberField (Fld D d)] {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d)))}
  {embedding : ScalarLedger G k →* S.unit (Fld D d)} {K' : Type} [Field K'] [StarRing K'] {ι : Fld D d →+* K'}

/-- **A count of the final state of the replay** (Section 14): when every move of the schedule, from a state with
the invariant of the prefixes that writes the live map, raises a count of the states by at most `B x`, the final state
has at most the count of the seed plus `B x` per move of the schedule. -/
theorem count_replay_le {T : ReplayTable K'} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    (moves : PrefixMoves S embedding ι T shoreBit design) (cnt : DirectState MacroState G k → ℕ)
    (B : Input D → ℕ)
    (hstep : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active)
      (s : DirectState MacroState G k), moves.good x clock s →
      StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      cnt ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)) ≤ cnt s + B x)
    (x : Input D) :
    cnt (design.replay.run x) ≤ cnt (design.seed.run x) + (trace D x).length * B x := by
  let moves' : PrefixMoves S embedding ι T shoreBit design :=
    { good := fun x clock s => moves.good x clock s ∧ cnt s ≤ cnt (design.seed.run x) + clock * B x
      seedGood := fun x => ⟨moves.seedGood x, by simp⟩
      seedDenotes := moves.seedDenotes
      seedValue := moves.seedValue
      step := fun x clock active cut s h den => by
        obtain ⟨g, d', v⟩ := moves.step x clock active cut s h.1 den
        refine ⟨⟨g, ?_⟩, d', v⟩
        have e := hstep x clock active cut s h.1 den
        have e' := h.2
        rw [Nat.add_mul, Nat.one_mul]
        omega
      fits := fun x clock s hc h => moves.fits x clock s hc h.1 }
  exact (moves'.result x).1.2

/-- **A count of the replay is polynomial** (Section 14): when every move raises a count of the states by at most
`B x`, `B` and the count of the seed being polynomial in the size of the input. -/
theorem countPolynomial_of_moves {T : ReplayTable K'} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    (moves : PrefixMoves S embedding ι T shoreBit design) (cnt : DirectState MacroState G k → ℕ)
    (B : Input D → ℕ) (hB : PolynomiallyBoundedBy B (InputBits D).size)
    (hseed : PolynomiallyBoundedBy (fun x => cnt (design.seed.run x)) (InputBits D).size)
    (hstep : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active)
      (s : DirectState MacroState G k), moves.good x clock s →
      StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      cnt ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)) ≤ cnt s + B x) :
    PolynomiallyBoundedBy (fun x => cnt (design.replay.run x)) (InputBits D).size :=
  (hseed.add (polynomiallyBounded_traceLength.mul hB)).mono_output fun x => count_replay_le moves cnt B hstep x

/-- **The circle cuts of the replay are polynomially many** (Section 14): when every move adds at most `B x`
circle cuts, `B` and the circle cuts of the seed being polynomial in the size of the input. -/
theorem circleCutsPolynomial_of_moves {T : ReplayTable K'} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    (moves : PrefixMoves S embedding ι T shoreBit design) (B : Input D → ℕ)
    (hB : PolynomiallyBoundedBy B (InputBits D).size)
    (hseed : PolynomiallyBoundedBy (fun x => circleCount listOne tsrc rail (design.seed.run x)) (InputBits D).size)
    (hstep : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active)
      (s : DirectState MacroState G k), moves.good x clock s →
      StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      circleCount listOne tsrc rail ((design.move cut.physicalTag).run (s, (trace D x).get ⟨clock, active⟩)) ≤
        circleCount listOne tsrc rail s + B x) :
    CircleCutsPolynomial design listOne tsrc rail :=
  countPolynomial_of_moves moves (circleCount listOne tsrc rail) B hB hseed hstep

end SymPlGH.Record.Direct
