module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelProvenance
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelTransport

/-!
# Scaled binary gadget transport at a fixed equality degree

The substitution runs over a palette with a single left signature.
Every printed row consequently has the required equality arity.
The final label table restores its canonical degree label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (M : Matrix (Fin 2) (Fin 2) P.K)

abbrev BooleanCSPCaiFuGWFixedBinaryGadgetTransport.single := caiFuGWBinarySinglePresentation P M
open BooleanCSPCaiFuGWFixedBinaryGadgetTransport
abbrev BooleanCSPCaiFuGWFixedBinaryGadgetTransport.full := caiFuBoundedCopyPresentation (single P M) 4

private def restricted (k : ℕ) : Presentation 2 :=
  P.withPalette ⟨[caiFuCopySignature k], (single P M).palette.right⟩

private theorem full_left_index (k : ℕ) (within : k < 6) :
    k < (full P M).palette.left.length := by
  simpa [full, caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette, Presentation.withPalette] using within

private theorem fullLeft_get (k : ℕ) (within : k < (full P M).palette.left.length) :
    (full P M).palette.left.get ⟨k, within⟩ = caiFuCopySignature (F := P.K) k := by
  simp [full, caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette,
    List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rfl

private theorem restrictedLeft_decoder (k : ℕ) (within : k < 6) (arity : ℕ) :
    closedPaletteSignature (restricted P M k).palette arity (false, 0) =
      closedPaletteSignature (full P M).palette arity (false, k) := by
  funext assignment
  have first : 0 < (restricted P M k).palette.left.length := Nat.zero_lt_succ _
  have other := full_left_index P M k within
  let value (sig : Statement.Signature P.K 2) :=
    if h : arity = sig.arity then sig.table (fun port => assignment (Fin.rev (Fin.cast h.symm port))) else 0
  change (if h : 0 < (restricted P M k).palette.left.length then
      value ((restricted P M k).palette.left.get ⟨0, h⟩) else 0) =
    (if h : k < (full P M).palette.left.length then value ((full P M).palette.left.get ⟨k, h⟩) else 0)
  simp only [dite_eq_left first, dite_eq_left other]
  exact congrArg value (fullLeft_get P M k other).symm

private def restrictBoundary (k : ℕ) (within : k < 6)
    (actual : PaletteFormalBoundary (full P M).palette (fun _ : Fin 2 => false))
    (uses : actual.UsesLabels (fun label => label.1 = false → label.2 = k)) :
    PaletteFormalBoundary (restricted P M k).palette (fun _ : Fin 2 => false) := by
  let label := actual.cert.labels
  let mapped (v : Fin actual.gadget.shape.vertexCount) : Bool × ℕ :=
    if (label v).1 then label v else (false, 0)
  let arity (v : Fin actual.gadget.shape.vertexCount) := actual.gadget.shape.arity v
  have labelFour (v : Fin actual.gadget.shape.vertexCount) (side : (label v).1 = false) :
      label v = (false, k) := Prod.ext side (uses v side)
  refine actual.relabelPalette mapped ?_ ?_ ?_
  · intro v
    cases side : (label v).1 with
    | true =>
      have valid := actual.cert.supported v
      change PaletteLabelValid (full P M).palette (arity v) (label v) at valid
      have unchanged : mapped v = label v := by simp [mapped, side]
      have pair : label v = (true, (label v).2) := Prod.ext side rfl
      rw [unchanged, pair]
      rw [pair] at valid
      exact valid
    | false =>
      have valid : PaletteLabelValid (full P M).palette (arity v) (label v) :=
        actual.cert.supported v
      rw [labelFour v side] at valid
      obtain ⟨index, hindex, exactArity⟩ := valid
      have indexEq : index = ⟨k, full_left_index P M k within⟩ := Fin.ext hindex
      subst index
      change ((full P M).palette.left.get ⟨k, full_left_index P M k within⟩).arity = arity v at exactArity
      rw [fullLeft_get P M k] at exactArity
      rw [show mapped v = (false, 0) by simp [mapped, side]]
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, exactArity⟩
  · intro v
    cases side : (label v).1 <;> simp [mapped, side, label] at *
  · intro v
    cases side : (label v).1 with
    | true =>
      change closedPaletteSignature (restricted P M k).palette (arity v) (mapped v) =
        closedPaletteSignature (full P M).palette (arity v) (label v)
      rw [show mapped v = label v by simp [mapped, side],
        show label v = (true, (label v).2) from Prod.ext side rfl]
      rfl
    | false =>
      change closedPaletteSignature (restricted P M k).palette (arity v) (mapped v) =
        closedPaletteSignature (full P M).palette (arity v) (label v)
      rw [show mapped v = (false, 0) by simp [mapped, side], labelFour v side]
      exact restrictedLeft_decoder P M k within (arity v)

private theorem restricted_right_value (k : ℕ) (within : k < 6)
    (actual : PaletteFormalBoundary (full P M).palette (fun _ : Fin 2 => false))
    (uses : actual.UsesLabels (fun label => label.1 = false → label.2 = k)) :
    (restrictBoundary P M k within actual uses).sourceValue = actual.sourceValue := rfl

private def liftLabels (k : ℕ) (within : k < 6) :
    PaletteLabelTable (restricted P M k).palette (full P M).palette where
  leftImages := [k]
  rightImages := [0]
  leftCorrect := by
    intro i
    change Fin 1 at i
    have zero : i = 0 := Fin.eq_zero i
    subst i
    exact ⟨full_left_index P M k within, fullLeft_get P M k _⟩
  rightCorrect := by
    intro i
    change Fin 1 at i
    have zero : i = 0 := Fin.eq_zero i
    subst i
    exact ⟨Nat.zero_lt_succ _, rfl⟩

private theorem restricted_degree (k : ℕ) (input : PlaneInput (restricted P M k)) :
    ∀ row ∈ input.val.left, row.ports.length = k := by
  intro row occurs
  obtain ⟨index, arity⟩ := input.property.1.1 row occurs
  have zero : row.label = 0 := by
    change row.label < 1 at index
    omega
  change row.ports.length =
    ([caiFuCopySignature (F := P.K) k].get ⟨row.label, index⟩).arity at arity
  rwa [show (⟨row.label, index⟩ : Fin 1) = 0 from Fin.ext zero] at arity

private def exactFixedOutput (k : ℕ) (degree : k = 3 ∨ k = 4)
    (input : PlaneInput (restricted P M k)) : CaiFuGWBinaryPlaneFixedDegreeModel (single P M) k := by
  let table := liftLabels P M k (by omega)
  let out := (paletteLabelOfficialProgram (restricted P M k) (full P M).palette table).run input
  have allK : ∀ row ∈ out.val.left, row.ports.length = k := by
    intro row occurs
    change row ∈ input.val.left.map (Row.mapLabel (numericImage table.leftImages)) at occurs
    obtain ⟨old, appears, rfl⟩ := List.mem_map.mp occurs
    exact restricted_degree P M k input old appears
  exact ⟨⟨out, fun row occurs => by rw [allK row occurs]; exact degree⟩, allK⟩

private def exactFixedOutputProgram (k : ℕ) (degree : k = 3 ∨ k = 4) :
    Program (PlaneInput (restricted P M k)) (CaiFuGWBinaryPlaneFixedDegreeModel (single P M) k)
      (planeInputBitEncoding (restricted P M k))
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (single P M) k) := by
  let raw := paletteLabelOfficialProgram (restricted P M k) (full P M).palette
    (liftLabels P M k (by omega))
  exact {
    run := exactFixedOutput P M k degree
    outputSize := PolynomialOutputSize.transport_encoding (inputMap := id) (rawFunction := raw.run)
      (function := exactFixedOutput P M k degree)
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding (inputMap := id) (rawFunction := raw.run)
      (function := exactFixedOutput P M k degree)
      (fun _ => rfl) (fun _ => rfl) raw.polytime }

private def exactFixedOutputQuery (k : ℕ) (degree : k = 3 ∨ k = 4) :
    StructuredFiniteQuery
      (planeInputBitEncoding (restricted P M k))
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (single P M) k)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (restricted P M k))
      (fun output => planarHolantTarget (full P M) output.val.val) := by
  refine (show ProgramRecovery _ _ _ _ _ _ from {
    transformProgram := exactFixedOutputProgram P M k degree
    recoverProgram := projectSecond (planeInputBitEncoding (restricted P M k)) (valueBitEncoding P)
    correct := ?_ }).toStructuredFiniteQuery 0
  intro input
  let table := liftLabels P M k (by omega)
  exact table.mapPlaneInput_value (restricted P M k) (full P M).palette input

/-- A literal scaled binary gadget transfers fixed-degree hardness.
The substitution compiler pays the scalar at every right
occurrence. The output encoder retains the exact equality promise. -/
theorem guoWilliamsFixedBinaryHard_of_scaledBoundary
    (next : Matrix (Fin 2) (Fin 2) P.K) (k : ℕ) (degree : k = 3 ∨ k = 4)
    (actual : PaletteFormalBoundary (full P M).palette (fun _ : Fin 2 => false))
    (uses : actual.UsesLabels (fun label => label.1 = false → label.2 = k))
    (scale : P.K) (nonzero : scale ≠ 0)
    (value : ∀ p : Fin 2 → Fin 2, actual.sourceValue p = scale * next (p 0) (p 1))
    (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard (single P next) k) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard (single P M) k := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  let Q := restricted P M k
  let narrow := restrictBoundary P M k (by omega) actual uses
  let readSource := guoWilliamsFixedBinaryToAdjoinedFiniteQuery Q next ⟨0, Nat.zero_lt_succ _⟩ k rfl
  let substitute := caiFuBinaryCoreStructuredFiniteQuery Q (fun p => next (p 0) (p 1))
    narrow scale nonzero (fun p => (congrFun (restricted_right_value P M k (by omega) actual uses) p).trans (value p))
  let wrap := exactFixedOutputQuery P M k degree
  let inner := wrap.comp (substitute.comp readSource)
  obtain ⟨constant, exponent, bound⟩ := planarHolantTarget_polynomialOutputSize (full P M)
  exact ⟨outer.compOfOracleOutputSize inner [] ⟨constant, exponent, fun input => bound input.val.val⟩⟩

/-- Normalize a nonzero middle entry, charging that scalar once per
right vertex on the exact degree-three or degree-four model. -/
theorem guoWilliamsFixedBinaryHard_of_normalized (x y z : P.K) (k : ℕ) (degree : k = 3 ∨ k = 4)
    (nonzero : y ≠ 0)
    (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (single P (guoWilliamsGenerator (x / y) (z / y))) k) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard (single P (caiFuSymmetricBinaryMatrix x y z)) k := by
  let a := x / y
  let b := z / y
  let M := caiFuSymmetricBinaryMatrix x y z
  let target := full P M
  let index : Fin (paletteSide target.palette true).length := ⟨0, Nat.zero_lt_succ _⟩
  let actual := PaletteFormalBoundary.paletteCorollaBoundaryAtArity target.palette true index 2 rfl
  have labels : actual.UsesLabels (fun label => label.1 = false → label.2 = k) :=
    PaletteFormalBoundary.usesLabels_corolla _ _ _ _ (by simp)
  have first : y * a = x := by dsimp only [a]; field_simp [nonzero]
  have last : y * b = z := by dsimp only [b]; field_simp [nonzero]
  have table (p : Fin 2 → Fin 2) : actual.sourceValue p = y * guoWilliamsGenerator a b (p 0) (p 1) := by
    rw [show actual.sourceValue =
      fun q => ((paletteSide target.palette true).get index).table (q ∘ Fin.cast rfl)
      from PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue _ _ _ _ _]
    change M (p 0) (p 1) = y * guoWilliamsGenerator a b (p 0) (p 1)
    generalize p 0 = i
    generalize p 1 = j
    fin_cases i <;> fin_cases j <;> simp [M, caiFuSymmetricBinaryMatrix, guoWilliamsGenerator, first, last]
  exact guoWilliamsFixedBinaryHard_of_scaledBoundary P M (guoWilliamsGenerator a b)
    k degree actual labels y nonzero table hard

end

end SymPlGH.Bridge
