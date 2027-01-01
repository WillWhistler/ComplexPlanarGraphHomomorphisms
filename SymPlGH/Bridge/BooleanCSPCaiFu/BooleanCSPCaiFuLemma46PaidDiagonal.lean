module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46LowGateEndpoint
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMarkedRightDiagonalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDirectZeroTop
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# The original-palette query for Cai–Fu Lemma 4.6

Two copies of the actual sign supply scaled right equality. A
fixed-label substitution pays that scale. In the resulting palette,
minimum arity descent supplies the actual diagonal, whose own scale
is removed by a second fixed-label query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- A right-palette extension retains the original named left zero pin. -/
def CaiFuZeroPinResource.extendRight
    {K : Type} [Field K] {palette : Palette K 2}
    (pin : CaiFuZeroPinResource palette) (rows : List (SymPlGH.Statement.Signature K 2)) :
    CaiFuZeroPinResource (palette.extend [] rows) := by
  change CaiFuZeroPinResource ⟨palette.left ++ [], palette.right ++ rows⟩
  rw [List.append_nil]
  exact ⟨pin.label, pin.arityEq, pin.table⟩

/-- A right-palette extension retains the original named left parity gate. -/
def CaiFuEvenParityGateResource.extendRight
    {K : Type} [Field K] {palette : Palette K 2} {n : ℕ}
    (gate : CaiFuEvenParityGateResource palette n) (rows : List (SymPlGH.Statement.Signature K 2)) :
    CaiFuEvenParityGateResource (palette.extend [] rows) n := by
  change CaiFuEvenParityGateResource ⟨palette.left ++ [], palette.right ++ rows⟩ n
  rw [List.append_nil]
  exact ⟨gate.label, gate.arityEq, gate.table⟩

/-- The sign and paired-one resources of Lemma 4.6 pay a
non-fourth-root diagonal and a unit right equality in the original
palette. The returned query removes both fixed right labels. -/
theorem caiFuLemma46_diagonalAndEqualityFiniteQuery
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (sign pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (signScale : P.K) (signScaleNZ : signScale ≠ 0)
    (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0)
    (pairScale : P.K) (pairScaleNZ : pairScale ≠ 0)
    (pairValue : pairedOne.sourceValue (fun _ => 1) = pairScale)
    (onlyOne : ∀ word, pairedOne.sourceValue word ≠ 0 → word = fun _ => 1)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    let Q := P.extend [] [caiFuRightEqualitySignature (F := P.K)]
    ∃ ratio : P.K, ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      Nonempty (StructuredFiniteQuery
        (planeInputBitEncoding (caiFuMarkedRightDiagonalPresentation Q 1 ratio))
        (planeInputBitEncoding P) (valueBitEncoding P) (valueBitEncoding P)
        (planarHolantTarget (caiFuMarkedRightDiagonalPresentation Q 1 ratio))
        (planarHolantTarget P)) := by
  dsimp only
  let eqSig := caiFuRightEqualitySignature (F := P.K)
  let Q := P.extend [] [eqSig]
  let pinQ := pin.extendRight [eqSig]
  let binaryQ := binary.extendRight [eqSig]
  let ternaryQ := ternary.extendRight [eqSig]
  let eqRow := caiFuAppendedNamedRightTable P eqSig
  let wire := eqRow.boundary
  have wireValue (x y : Fin 2) : wire.sourceValue ![x,y] = if x = y then 1 else 0 := by
    exact eqRow.boundary_table ![x,y]
  let signQ := sign.extend [] [eqSig]
  let pairedQ := pairedOne.extend [] [eqSig]
  let sourceQ := source.extend [] [eqSig]
  let leftSign := caiFuActualLeftBinaryOfRight (binaryQ.actualEqualityCaps wire wireValue) signQ
  have leftValue (x y : Fin 2) : leftSign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0 := by
    dsimp only [leftSign]
    rw [caiFuActualLeftBinaryOfRight_value]
    exact signValue x y
  obtain ⟨cap, scale, ratio, scaleNZ, ratioNZ, notRoot, capValue⟩ :=
    caiFuActualParityLeftGates_exists_diagonal Q pinQ binaryQ ternaryQ wire wireValue leftSign
      signScale signScaleNZ leftValue pairedQ pairScale pairScaleNZ pairValue onlyOne
      m sourceQ parityClass supported outside
  let rawWire := caiFuSparseCrossSignSquaredWire binary sign
  have rawWireValue (word : Fin 2 → Fin 2) :
      rawWire.sourceValue word = signScale ^ 2 * eqSig.table word := by
    have form : word = ![word 0, word 1] := by
      funext i
      fin_cases i <;> rfl
    rw [form]
    rw [show rawWire.sourceValue ![word 0, word 1] = if word 0 = word 1 then signScale ^ 2 else 0 from
      caiFuSparseCrossSignSquaredWire_value binary sign signScale signValue _ _]
    change _ = signScale ^ 2 * (if word 0 = word 1 then 1 else 0)
    split_ifs <;> simp
  let removeWire := caiFuRightSignatureStructuredFiniteQuery P eqSig rawWire
    (signScale ^ 2) (pow_ne_zero _ signScaleNZ) rawWireValue
  let diagSig := guoWilliamsMarkedDiagonalSignature (1 : Q.K) ratio
  have exactDiagonal (word : Fin 2 → Fin 2) : cap.sourceValue word = scale * diagSig.table word := by
    have form : word = ![word 0,word 1] := by
      funext i
      fin_cases i <;> rfl
    rw [form, capValue, guoWilliamsMarkedDiagonalSignature_table]
    generalize word 0 = x
    generalize word 1 = y
    fin_cases x <;> fin_cases y <;> simp [guoWilliamsDiagonal]
  let removeDiagonal := caiFuRightSignatureStructuredFiniteQuery Q diagSig cap scale scaleNZ exactDiagonal
  exact ⟨ratio, ratioNZ, notRoot, ⟨removeWire.comp removeDiagonal⟩⟩

end SymPlGH.Bridge
