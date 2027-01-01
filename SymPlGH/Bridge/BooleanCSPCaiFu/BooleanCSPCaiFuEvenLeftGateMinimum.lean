module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenLeftGateDescent
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredPrefixPath

/-!
# Minimum-arity reduction for either parity

Double an odd source along two disjoint components to obtain even
support, then take a minimum-arity actual even nonaffine boundary.
The adjacent flip path normalizes any zero vacuum at arity at least
three. Binary boundaries directly supply the exceptional ratio.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine BinaryAffineSupport
  binaryAffineRowEval binaryAffineRowEval_eq_coefficientLinear binaryWordBits binaryWordBitsEquiv)

private theorem singleton_evenSmall_affine (P : Presentation 2) (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (point : Fin m → Fin 2) (present : source.sourceValue point ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  classical
  have evenPoint : booleanHammingWeight point % 2 = 0 := by
    by_contra odd
    exact present (even point odd)
  have notVacuum : point ≠ (fun _ => 0) := by
    intro same
    exact present (same ▸ vacuumZero)
  have sameOrZero (x y : Fin m → Fin 2)
      (hx : booleanHammingWeight x % 2 = 0) (hy : booleanHammingWeight y % 2 = 0) :
      x = (fun _ => 0) ∨ y = (fun _ => 0) ∨ x = y := by
    revert x y
    interval_cases m <;> decide
  let rows := List.ofFn (fun i : Fin m =>
    ((fun j : Fin m => if j = i then (1 : ZMod 2) else 0), binaryWordBits point i))
  have exactRows (word : Fin m → Fin 2) : BinaryAffineSupport rows word ↔ word = point := by
    unfold BinaryAffineSupport rows
    rw [List.forall_mem_ofFn_iff]
    have delta (i : Fin m) :
        binaryAffineRowEval (fun j : Fin m => if j = i then (1 : ZMod 2) else 0) word =
          binaryWordBits word i := by
      rw [binaryAffineRowEval_eq_coefficientLinear]
      simp [affineCoefficientLinear, ite_mul]
    simp only [delta]
    exact ⟨fun values => (binaryWordBitsEquiv m).injective (funext values),
      fun same i => congrFun (congrArg binaryWordBits same) i⟩
  let emb := presentationComplexEmbedding P
  refine ⟨emb (source.sourceValue point), rows, [], fun word => ?_⟩
  change Fin m → Fin 2 at word
  change emb (source.sourceValue word) =
    if BinaryAffineSupport rows word then
      emb (source.sourceValue point) * fourthPhase Complex.I (affineCoefficientRawExponent [] (binaryWordBits word))
    else 0
  rw [exactRows]
  by_cases equal : word = point
  · subst word
    simp [affineCoefficientRawExponent, fourthPhase, emb]
  · have zero : source.sourceValue word = 0 := by
      by_cases odd : booleanHammingWeight word % 2 ≠ 0
      · exact even word odd
      · rcases sameOrZero word point (not_ne_iff.mp odd) evenPoint with rfl | bad | bad
        · exact vacuumZero
        · exact (notVacuum bad).elim
        · exact (equal bad).elim
    simp [zero, equal]

private theorem caiFuActualEvenSmall_diagonal_of_nonaffine (P : Presentation 2)
    (m : ℕ) (small : m ≤ 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0 := by
  classical
  have vacuum : source.sourceValue (fun _ => 0) ≠ 0 := by
    intro zero
    apply outside
    by_cases supported : ∃ word, source.sourceValue word ≠ 0
    · obtain ⟨word, present⟩ := supported
      exact singleton_evenSmall_affine P m small source word present zero even
    · push Not at supported
      exact ⟨0, [], [], fun word => by simp [caiFuComplexBoundarySignature, supported word, BinaryAffineSupport]⟩
  obtain ⟨word, present, notRoot⟩ :
      ∃ word, source.sourceValue word ≠ 0 ∧
        (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 ≠ 1 := by
    by_contra! roots
    exact outside (caiFuActualEvenSmall_fourthRoots_affine P m small source vacuum roots even)
  have onEven : booleanHammingWeight word % 2 = 0 := by
    by_contra odd
    exact present (even word odd)
  have width : m = 2 := by
    by_contra different
    have onlyVacuum (j : ℕ) (short : j ≤ 1) : ∀ w : Fin j → Fin 2,
        booleanHammingWeight w % 2 = 0 → w = fun _ => 0 := by
      interval_cases j <;> decide
    have vacWord := onlyVacuum m (by omega) word onEven
    exact notRoot (by rw [vacWord, div_self vacuum, one_pow])
  subst m
  have topWord : word = ![1,1] := by
    rcases (by decide : ∀ w : Fin 2 → Fin 2, booleanHammingWeight w % 2 = 0 →
        w = (fun _ => 0) ∨ w = ![1,1]) word onEven with zero | top
    · exact (notRoot (by rw [zero, div_self vacuum, one_pow])).elim
    · exact top
  let scale := source.sourceValue (fun _ => 0)
  let ratio := source.sourceValue word / scale
  have last : scale * ratio = source.sourceValue ![1,1] := by
    dsimp [ratio]
    rw [mul_comm, div_mul_cancel₀ _ vacuum, topWord]
  refine ⟨source, scale, ratio, vacuum, div_ne_zero present vacuum, notRoot, fun x y => ?_⟩
  have first : source.sourceValue ![0,0] = scale := congrArg source.sourceValue (by decide)
  fin_cases x <;> fin_cases y <;>
    simp [first, last, even ![0,1] (by decide), even ![1,0] (by decide)]

/-- Any actual parity source outside the affine class yields a
non-fourth-root diagonal or an actual full ternary or quaternary
fourth-root chart, with only the stated low gates. -/
theorem caiFuActualParityLeftGates_diagonal_or_smallChart
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (signScale : P.K) (signScaleNZ : signScale ≠ 0)
    (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0)
    (pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pairScale : P.K) (pairScaleNZ : pairScale ≠ 0)
    (pairValue : pairedOne.sourceValue (fun _ => 1) = pairScale)
    (onlyOne : ∀ word, pairedOne.sourceValue word ≠ 0 → word = fun _ => 1)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    (∃ (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0) ∨
    ∃ input : CaiFuSmallFourthRootSource P, input.chart.dimension + 1 = input.n + 2 := by
  classical
  let _ : CharZero P.K := algebraRat.charZero P.K
  obtain ⟨doubled, doubledEven, doubledOutside⟩ :=
    caiFuActualParityDouble_nonaffineEven P m source parityClass supported outside
  let has (k : ℕ) : Prop :=
    ∃ boundary : PaletteFormalBoundary P.palette (fun _ : Fin k => false),
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → boundary.sourceValue word = 0) ∧
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P boundary)
  have inhabited : ∃ k, has k := ⟨m + m, doubled, doubledEven, doubledOutside⟩
  let k := Nat.find inhabited
  have atMinimum : has k := Nat.find_spec inhabited
  have minimal (j : ℕ) (smaller : j < k) : ¬ has j := Nat.find_min inhabited smaller
  clear_value k
  obtain ⟨current, currentEven, currentOutside⟩ := atMinimum
  by_cases short : k ≤ 2
  · exact Or.inl (caiFuActualEvenSmall_diagonal_of_nonaffine P k short current currentEven currentOutside)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have positive : 0 < n := by omega
  have nonzero : ∃ word, current.sourceValue word ≠ 0 := by
    by_contra! allZero
    exact currentOutside ⟨0, [], [], fun word => by
      simp [caiFuComplexBoundarySignature, allZero word, BinaryAffineSupport]⟩
  have normalized :
      ∃ ready : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false),
        ready.sourceValue (fun _ => 0) ≠ 0 ∧
        (∀ word, booleanHammingWeight word % 2 ≠ 0 → ready.sourceValue word = 0) ∧
        ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P ready) := by
    by_cases vacuum : current.sourceValue (fun _ => 0) = 0
    · have supportEven (word : Fin (n + 2) → Fin 2) (present : current.sourceValue word ≠ 0) :
          booleanHammingWeight word % 2 = 0 := by
        by_contra odd
        exact present (currentEven word odd)
      obtain ⟨point, factor, ready, pointNZ, _, factorNZ, value, readyVacuum⟩ :=
        caiFuActual_zeroVacuum_evenPointNormalize P.palette pin binary ternary
          (binary.actualEqualityCaps wire wireValue) n positive current nonzero vacuum supportEven
      exact ⟨ready, readyVacuum,
        caiFuActualXorShift_even P current ready point factor value (supportEven point pointNZ) currentEven,
        caiFuActualXorShift_nonaffine P current ready point factor factorNZ value currentOutside⟩
    · exact ⟨current, vacuum, currentEven, currentOutside⟩
  obtain ⟨ready, vacuum, readyEven, readyOutside⟩ := normalized
  exact caiFuActualEvenLeftGates_diagonal_or_smallChart P n positive ready pin binary ternary wire wireValue
    sign signScale signScaleNZ signValue pairedOne pairScale pairScaleNZ pairValue onlyOne
    vacuum readyEven readyOutside
    (fun child childEven => Classical.byContradiction fun bad =>
      minimal (n + 1) (by omega) ⟨child, childEven, bad⟩)

end SymPlGH.Bridge
