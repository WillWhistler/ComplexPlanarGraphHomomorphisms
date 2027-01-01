module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFixedSuffixUnary
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOnePinDisequality

/-!
# The first-port probe and the opposite probe

Pin the chosen suffix to its actual word. Swapping the two
remaining unary entries with a scaled left disequality gives their
inverse ratio in the original field. A cancelled trace identifies
that inverse ratio as the opposite probe.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The pinning and swapping resources used in the planar arity reduction. -/
structure CaiFuLemma38PinResources {K : Type} [Field K] (palette : Palette K 2) where
  zero_pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)
  onePin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)
  disequality : PaletteFormalBoundary palette (fun _ : Fin 2 => true)
  zeroScale : K
  oneScale : K
  flipScale : K
  zeroNe : zeroScale ≠ 0
  oneNe : oneScale ≠ 0
  flipNe : flipScale ≠ 0
  readZero : ∀ bit : Fin 2, zero_pin.sourceValue ![bit] = if bit = 0 then zeroScale else 0
  readOne : ∀ bit : Fin 2, onePin.sourceValue ![bit] = if bit = 1 then oneScale else 0
  readFlip : ∀ output input : Fin 2, disequality.sourceValue ![output,input] =
    if input = output + 1 then flipScale else 0

/-- A live one fibre yields an exact actual left unary with the ratio
of the zero entry to the one entry at the fixed suffix. -/
theorem CaiFuLemma38PinResources.firstProbe_of_fibreRatio
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette) (k : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (k + 1) => false))
    (word : Fin k → Fin 2) (weight : P.K)
    (oneLive : source.sourceValue (Fin.cons 1 word) ≠ 0)
    (ratio : source.sourceValue (Fin.cons 0 word) =
      weight * source.sourceValue (Fin.cons 1 word))
    :
    ∃ (opposite : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true)) (scalar : P.K),
      scalar ≠ 0 ∧ ∀ bit : Fin 2, opposite.sourceValue ![bit] =
        scalar * (if bit = 0 then 1 else weight) := by
  obtain ⟨unary, unaryScale, unaryNe, unaryRead⟩ :=
    caiFuActualFixedSuffix_unary resources.zero_pin resources.onePin resources.zeroScale resources.oneScale
      resources.zeroNe resources.oneNe resources.readZero resources.readOne k source word
  let flip (bit : Fin 2) := bit + 1
  let probe := caiFuActualParityReadoutBoundary P.palette 1 resources.disequality unary
  let scale := resources.flipScale * unaryScale * source.sourceValue (Fin.cons 1 word)
  have exactRead (bit : Fin 2) : probe.sourceValue ![bit] =
      resources.flipScale * (unaryScale * source.sourceValue (Fin.cons (flip bit) word)) := by
    rw [show probe = caiFuActualParityReadoutBoundary P.palette 1 resources.disequality unary by rfl,
      caiFuActualBinaryUnaryReadout_selector resources.disequality unary flip resources.flipScale resources.readFlip,
      unaryRead]
  have flipZero : flip 0 = 1 := by decide
  have flipOne : flip 1 = 0 := by decide
  refine ⟨probe, scale, mul_ne_zero (mul_ne_zero resources.flipNe unaryNe) oneLive, ?_⟩
  intro bit
  rw [exactRead]
  fin_cases bit
  · simp [scale, flipZero]
    ring
  · simp [scale, flipOne, ratio]
    ring

/-- A cancellation gives the opposite probe. -/
theorem CaiFuLemma38PinResources.oppositeProbe_of_cancellation
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette) (k : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (k + 1) => false))
    (word : Fin k → Fin 2) (weight : P.K)
    (oneLive : source.sourceValue (Fin.cons 1 word) ≠ 0)
    (cancel : source.sourceValue (Fin.cons 0 word) +
      weight * source.sourceValue (Fin.cons 1 word) = 0) :
    ∃ (opposite : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true)) (scalar : P.K),
      scalar ≠ 0 ∧ ∀ bit : Fin 2, opposite.sourceValue ![bit] =
        scalar * (if bit = 0 then 1 else -weight) :=
  resources.firstProbe_of_fibreRatio k source word (-weight) oneLive (by linear_combination cancel)

/-- A right delta-one and a named left parity ternary provide the
left swapping resource directly. -/
def CaiFuLemma38PinResources.ofRightOne
    {P : Presentation 2}
    (zero_pin onePin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (zeroScale oneScale : P.K) (zeroNe : zeroScale ≠ 0) (oneNe : oneScale ≠ 0)
    (readZero : ∀ bit : Fin 2, zero_pin.sourceValue ![bit] = if bit = 0 then zeroScale else 0)
    (readOne : ∀ bit : Fin 2, onePin.sourceValue ![bit] = if bit = 1 then oneScale else 0)
    (rightOne : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (rightScale : P.K) (rightNe : rightScale ≠ 0)
    (readRightOne : ∀ bit : Fin 2, rightOne.sourceValue ![bit] = if bit = 1 then rightScale else 0)
    (ternary : CaiFuEvenParityGateResource P.palette 2) :
    CaiFuLemma38PinResources P.palette := by
  have oneWord (bits : Fin 1 → Fin 2) : bits = ![bits 0] := by
    funext i
    fin_cases i
    rfl
  have rightValue : rightOne.sourceValue (fun _ => 1) = rightScale := by
    rw [oneWord (fun _ : Fin 1 => 1), readRightOne]
    simp
  have rightSupport (bits : Fin 1 → Fin 2) (live : rightOne.sourceValue bits ≠ 0) :
      bits = fun _ => 1 := by
    have one : bits 0 = 1 := by
      by_contra wrong
      apply live
      rw [oneWord bits, readRightOne, ite_eq_right wrong]
    funext i
    fin_cases i
    exact one
  refine ⟨zero_pin, onePin, caiFuActualOnePinDisequality rightOne ternary,
    zeroScale, oneScale, rightScale, zeroNe, oneNe, rightNe, readZero, readOne, ?_⟩
  intro output input
  rw [caiFuActualOnePinDisequality_table rightOne ternary rightScale rightValue rightSupport]
  fin_cases output <;> fin_cases input <;> simp

end SymPlGH.Bridge
