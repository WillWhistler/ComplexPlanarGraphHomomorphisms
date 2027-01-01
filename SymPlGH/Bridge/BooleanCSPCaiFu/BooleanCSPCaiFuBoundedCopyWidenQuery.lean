module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyBoundTransport

/-!
# A paid widening of a bounded direct-copy oracle

Only the bound on the supply of copy rows changes. The numeric
planar query, its evaluation, and the answer bits stay identical.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- Extending the bounded copy presentation on the right by signatures equals the bounded copy
    presentation of the extended presentation. -/
theorem caiFuBoundedCopyPresentation_extendRight_eq
    (P : Presentation 2) (bound : ℕ) (rows : List (SymPlGH.Statement.Signature P.K 2)) :
    (caiFuBoundedCopyPresentation P bound).extend [] rows =
      caiFuBoundedCopyPresentation (P.extend [] rows) bound := by
  let narrow := (caiFuBoundedCopyPresentation P bound).extend [] rows
  let extended := caiFuBoundedCopyPresentation (P.extend [] rows) bound
  have same : narrow.palette = extended.palette := by
    let left := (caiFuBoundedCopyPalette P.palette.right bound).left
    exact congrArg (fun leftRows : List (SymPlGH.Statement.Signature P.K 2) =>
      (⟨leftRows, P.palette.right ++ rows⟩ : Palette P.K 2)) (List.append_nil left)
  calc
    _ = P.withPalette narrow.palette := rfl
    _ = P.withPalette extended.palette := congrArg P.withPalette same
    _ = _ := rfl

theorem boundedCopy_getLeft
    {K : Type} [Field K] (right : List (SymPlGH.Statement.Signature K 2)) (bound label : ℕ)
    (valid : label < (caiFuBoundedCopyPalette right bound).left.length) :
    (caiFuBoundedCopyPalette right bound).left.get ⟨label, valid⟩ = caiFuCopySignature label := by
  simp [caiFuBoundedCopyPalette, List.get_eq_getElem, List.getElem_map, List.getElem_range]

theorem boundedCopy_widen_label
    {K : Type} [Field K] {right : List (SymPlGH.Statement.Signature K 2)} {small large label : ℕ}
    (hle : small ≤ large) (labelSmall : label < (caiFuBoundedCopyPalette right small).left.length) :
    label < (caiFuBoundedCopyPalette right large).left.length := by
  simp only [caiFuBoundedCopyPalette, List.length_map, List.length_range] at labelSmall ⊢
  omega

/-- A plane input for a smaller copy bound, as a plane input for a larger one. -/
def caiFuBoundedCopyWidenPlaneInput (P : Presentation 2) {small large : ℕ} (hle : small ≤ large)
    (input : PlaneInput (caiFuBoundedCopyPresentation P small)) :
    PlaneInput (caiFuBoundedCopyPresentation P large) := by
  refine ⟨input.val, ⟨?_, input.property.2⟩⟩
  obtain ⟨leftValid, rightValid, leftOnce, rightOnce⟩ := input.property.1
  refine ⟨fun row mem => ?_, rightValid, leftOnce, rightOnce⟩
  obtain ⟨valid, degree⟩ := leftValid row mem
  let validLarge := boundedCopy_widen_label hle valid
  refine ⟨validLarge, ?_⟩
  have old := boundedCopy_getLeft P.palette.right small row.label valid
  have new := boundedCopy_getLeft P.palette.right large row.label validLarge
  exact degree.trans (congrArg SymPlGH.Statement.Signature.arity (old.trans new.symm))

/-- Widening a plane input to a larger copy bound keeps its planar Holant value. -/
theorem caiFuBoundedCopy_widenPlaneInput_value
    (P : Presentation 2) {small large : ℕ} (hle : small ≤ large)
    (input : PlaneInput (caiFuBoundedCopyPresentation P small)) :
    planarHolantTarget (caiFuBoundedCopyPresentation P large) (caiFuBoundedCopyWidenPlaneInput P hle input) =
      planarHolantTarget (caiFuBoundedCopyPresentation P small) input := by
  classical
  let source := caiFuBoundedCopyPalette P.palette.right small
  let target := caiFuBoundedCopyPalette P.palette.right large
  change holant target input.val = holant source input.val
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  have equalLeft : input.val.left.map (rowValue target.left assignment) =
      input.val.left.map (rowValue source.left assignment) := by
    apply List.map_congr_left
    intro row member
    obtain ⟨oldLabel, _⟩ := input.property.1.1 row member
    change row.label < source.left.length at oldLabel
    have largeLabel : row.label < target.left.length := boundedCopy_widen_label hle oldLabel
    have equalRow : target.left.get ⟨row.label, largeLabel⟩ = source.left.get ⟨row.label, oldLabel⟩ :=
      (boundedCopy_getLeft P.palette.right large row.label largeLabel).trans
        (boundedCopy_getLeft P.palette.right small row.label oldLabel).symm
    unfold rowValue
    rw [dite_eq_left largeLabel, dite_eq_left oldLabel]
    exact congrArg (fun sig : SymPlGH.Statement.Signature P.K 2 =>
      if degree : row.ports.length = sig.arity then
        sig.table (fun i => assignment (row.ports.get ⟨i.val, by rw [degree]; exact i.isLt⟩))
      else 0) equalRow
  rw [equalLeft]
  rfl

/-- The degree-bound widening is one exact standard-TM2 query. -/
noncomputable def caiFuBoundedCopyWidenFiniteQuery (P : Presentation 2) {small large : ℕ} (hle : small ≤ large) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P small))
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P large))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuBoundedCopyPresentation P small))
      (planarHolantTarget (caiFuBoundedCopyPresentation P large)) := by
  let inputBits := planeInputBitEncoding (caiFuBoundedCopyPresentation P small)
  let outputBits := planeInputBitEncoding (caiFuBoundedCopyPresentation P large)
  let rawBits := bitizedEncoding encodeRawCode encodeRawCode_injective
  let widen := caiFuBoundedCopyWidenPlaneInput P hle
  have polytime : PolytimeComputable inputBits outputBits widen := by
    apply PolytimeComputable.transport_encoding
      (rawInputEncoding := rawBits) (rawOutputEncoding := rawBits)
      (inputMap := Subtype.val) (rawFunction := id) (function := widen)
    · intro input
      rfl
    · intro input
      rfl
    · exact (Program.identity rawBits).polytime
  let recode : ProgramParsimonious inputBits outputBits
      (planarHolantTarget (caiFuBoundedCopyPresentation P small))
      (planarHolantTarget (caiFuBoundedCopyPresentation P large)) :=
    ⟨Program.ofPolytime inputBits outputBits widen polytime,
      caiFuBoundedCopy_widenPlaneInput_value P hle⟩
  exact (ProgramRecovery.ofParsimonious (valueBitEncoding P) recode).toStructuredFiniteQuery 0

/-- The finite-query reduction widening the copy bound of a right extension. -/
noncomputable def caiFuBoundedCopyWidenRightExtensionFiniteQuery
    (P : Presentation 2) (rows : List (SymPlGH.Statement.Signature P.K 2))
    {small large : ℕ} (hle : small ≤ large) :
    StructuredFiniteQuery
      (planeInputBitEncoding ((caiFuBoundedCopyPresentation P small).extend [] rows))
      (planeInputBitEncoding ((caiFuBoundedCopyPresentation P large).extend [] rows))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget ((caiFuBoundedCopyPresentation P small).extend [] rows))
      (planarHolantTarget ((caiFuBoundedCopyPresentation P large).extend [] rows)) := by
  let first := (caiFuBoundedCopyPresentation P small).extend [] rows
  let last := (caiFuBoundedCopyPresentation P large).extend [] rows
  let extended := P.extend [] rows
  have firstEq : first = caiFuBoundedCopyPresentation extended small :=
    caiFuBoundedCopyPresentation_extendRight_eq P small rows
  have lastEq : last = caiFuBoundedCopyPresentation extended large :=
    caiFuBoundedCopyPresentation_extendRight_eq P large rows
  change StructuredFiniteQuery (planeInputBitEncoding first) (planeInputBitEncoding last)
    (valueBitEncoding first) (valueBitEncoding last) (planarHolantTarget first) (planarHolantTarget last)
  rw [firstEq, lastEq]
  exact caiFuBoundedCopyWidenFiniteQuery extended hle

end SymPlGH.Bridge
