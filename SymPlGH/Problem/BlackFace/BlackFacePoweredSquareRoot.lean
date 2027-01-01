module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSquareRoot
public import SymPlGH.Problem.BlackFace.BlackFacePoweredLeftWire

/-!
# The retained square-class root at each positive arm count

Power the class star and the charged retaining wire before closing
at the common COPY centre. The neutral fine lane is attached once.
The resulting root reads the original fine colour and its full
inverse-phase class vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perLeft : shoreComponent R false grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (leftSquareRows H) q)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- A period of at least two is positive. -/
theorem poweredSquareRoot_period_pos {n : ℕ} (large : 2 ≤ n) : 0 < n := by omega

local notation "Pass" => checkerboardCyclicSignedLeftArm R period (poweredSquareRoot_period_pos wide) leftPeriod rightPeriod perLeft
local notation "Star" => checkerboardCyclicSquareStar R period wide leftPeriod rightPeriod perLeft
local notation "Unit" => checkerboardCyclicNeutralLeftUnit R period (poweredSquareRoot_period_pos wide) leftPeriod rightPeriod
local notation "WireScale" => checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar
local notation "StarScale" => checkerboardCyclicFaceCapScale (P := P) period edgeScalar

/-- Keep the class vector at work current `(n+1) • grade`. -/
def checkerboardPoweredLeftSquareRoot (n : ℕ) : CheckerboardSiteRoot (R := R) false grade n :=
  checkerboardRootWithCopy (turnCheckerboardWire (checkerboardPoweredLeftWire Pass n))
    (checkerboardPoweredLeftWire Star n) Unit

/-- The inverse phase is raised to the positive arm count,
with the class support and typed shore unchanged. -/
def checkerboardPoweredInverseSquareVector (n : ℕ) (a : Fin q) : PortState P 1 := fun pins =>
  checkerboardLeftInverseSquareVector embed conj a pins ^ (n+1)

/-- The square-class root scale at arm count `n`. -/
def checkerboardPoweredSquareRootScale (n : ℕ) : P.field.K :=
  (WireScale ^ (n+1) * WireScale) * StarScale ^ (n+1)

/-- The powered square root scale at `n` is `StarScale ^ (3 * (n + 1) + 2)`. -/
theorem checkerboardPoweredSquareRootScale_eq (n : ℕ) :
    checkerboardPoweredSquareRootScale (P := P) period edgeScalar n = StarScale ^ (3*(n+1)+2) := by
  unfold checkerboardPoweredSquareRootScale checkerboardCyclicNeutralUnitScale
  simp only [← pow_mul,← pow_add]
  congr 1
  omega

/-- The powered square root scale is nonzero. -/
theorem checkerboardPoweredSquareRootScale_ne_zero (inhabited : 0 < q) (live : edgeScalar ≠ 0) (n : ℕ) :
    checkerboardPoweredSquareRootScale (P := P) period edgeScalar n ≠ 0 := by
  rw [checkerboardPoweredSquareRootScale_eq]
  exact pow_ne_zero _ (checkerboardCyclicFaceCapScale_ne_zero (P := P) period edgeScalar inhabited live)

include block torsion hadamard compatible chart in
private theorem squareStar_inverseColumn (a : Fin q) (c : Fin q ⊕ Fin q) :
    (Star).table one[c] one[Sum.inl a] =
      StarScale * embed (fieldReaderPhase conj (leftSquareRows H) q a) *
        checkerboardLeftInverseSquareVector embed conj a one[c] := by
  rcases c with c | c
  · rw [checkerboardCyclicSquareStar_table R period wide leftPeriod rightPeriod perLeft
      embed edgeScalar block torsion hadamard conj compatible chart]
    by_cases same : fieldReaderClass (leftSquareRows H) c = fieldReaderClass (leftSquareRows H) a
    · simp [checkerboardLeftInverseSquareVector,same,mul_assoc]
    · simp [checkerboardLeftInverseSquareVector,same]
  · rw [(Star).table_eq_zero_of_wrong_output one[Sum.inl a] one[Sum.inr c]]
    · simp [checkerboardLeftInverseSquareVector]
    · intro typed
      have wrong : true = false := typed 0
      cases wrong

include block torsion hadamard compatible chart in
/-- The actual powered root satisfies the root equation on the
whole ordered class-then-fine output word. -/
theorem checkerboardPoweredLeftSquareRoot_read (n : ℕ) (a : Fin q) (pins : Fin 2 → Fin q ⊕ Fin q) :
    (checkerboardPoweredLeftSquareRoot R period wide leftPeriod rightPeriod perLeft n).table pins one[Sum.inl a] =
      (checkerboardPoweredSquareRootScale (P := P) period edgeScalar n *
        (embed (fieldReaderPhase conj (leftSquareRows H) q a)) ^ (n+1)) *
        checkerboardWorkState (checkerboardPoweredInverseSquareVector embed conj n a) (.inl a) pins := by
  let keep := turnCheckerboardWire (checkerboardPoweredLeftWire Pass n)
  let arm := checkerboardPoweredLeftWire Star n
  have keepRead (x z : Fin q ⊕ Fin q) : keep.table one[x] one[z] =
      if z = x ∧ shoreSide x = false then WireScale ^ (n+1) else 0 := by
    dsimp only [keep]
    rw [table_turnCheckerboardWire,checkerboardPoweredLeftWire_table,
      checkerboardCyclicSignedLeftArm_table R period (poweredSquareRoot_period_pos wide)
        leftPeriod rightPeriod perLeft embed edgeScalar block torsion hadamard]
    by_cases same : z = x
    · subst z
      by_cases typed : shoreSide x = false <;> simp [typed]
    · simp [same,Ne.symm same]
  have unitRead := checkerboardCyclicNeutralLeftUnit_table R period (poweredSquareRoot_period_pos wide)
    leftPeriod rightPeriod embed edgeScalar block torsion hadamard
  have classRead (c : Fin q ⊕ Fin q) : arm.table one[c] one[Sum.inl a] =
      StarScale ^ (n+1) * (embed (fieldReaderPhase conj (leftSquareRows H) q a)) ^ (n+1) *
        checkerboardPoweredInverseSquareVector embed conj n a one[c] := by
    dsimp only [arm]
    rw [checkerboardPoweredLeftWire_table,
      squareStar_inverseColumn R period wide leftPeriod rightPeriod perLeft embed edgeScalar
        block torsion hadamard conj compatible chart, mul_pow,mul_pow]
    rfl
  obtain ⟨⟨c,f⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  have first : one[c 0] = c := funext fun i => congrArg c (Fin.eq_zero i).symm
  have last : one[f 0] = f := funext fun i => congrArg f (Fin.eq_zero i).symm
  rw [← first,← last]
  change (checkerboardRootWithCopy keep arm Unit).table (Fin.append one[c 0] one[f 0]) one[Sum.inl a] = _
  rw [table_checkerboardRootWithCopy keep arm Unit (WireScale ^ (n+1)) WireScale keepRead unitRead _ _ _ rfl,
    classRead,checkerboardWorkState]
  have word : (Fin.appendEquiv 1 1) (one[c 0],one[f 0]) = Fin.append one[c 0] one[f 0] := rfl
  rw [word,appendState_at]
  have fixed : one[f 0] = one[Sum.inl a] ↔ f 0 = Sum.inl a := by
    constructor
    · exact fun h => congrFun h (0 : Fin 1)
    · exact fun h => congrArg (fun x _ => x) h
  unfold checkerboardPoweredSquareRootScale portDelta
  simp only [fixed]
  ring

end SymPlGH.Record
