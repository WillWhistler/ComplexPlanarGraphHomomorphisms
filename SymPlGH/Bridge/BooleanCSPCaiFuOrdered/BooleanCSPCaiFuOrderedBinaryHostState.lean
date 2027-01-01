module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryPositiveHost

/-!
# Bound-independent state for repeated fixed actual insertions

The encoded state is only a closed raw-backed labelled code.  Its
source-dependent bounded-parity palette and its planar validity are
erased certificates.  The fixed actual gadget has a fixed smaller
bound, and the same larger bound remains valid after each insertion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity

abbrev BooleanCSPCaiFuOrderedBinaryHostState.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedBinaryHostState
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryHostState.CodeBits := closedLabelledRawBackedBitEncoding

/-- One physical host with an erased parity bound at least the fixed
actual gadget's bound.  Its byte string is exactly its labelled code. -/
abbrev CaiFuEQcBinaryHost
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :=
  { code : Code // ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedEQcPresentation P large).palette.extend []
          [caiFuBinaryCoreSignature table]),
        host.code = code }

/-- The bit encoding of `CaiFuEQcBinaryHost P table small`. -/
noncomputable def caiFuEQcBinaryHostBitEncoding
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) : BitEncoding (CaiFuEQcBinaryHost P table small) :=
  BitEncoding.restrict CodeBits (fun code =>
    ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedEQcPresentation P large).palette.extend []
          [caiFuBinaryCoreSignature table]),
        host.code = code)

/-- Pack a certified physical source without recording its parity bound
in the encoded input. -/
def CaiFuEQcBinaryHost.ofClosed
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small large : ℕ} (hle : small ≤ large)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    CaiFuEQcBinaryHost P table small :=
  ⟨host.code, large, hle, host, rfl⟩

/-- The structural positive input exists exactly when the fixed paid
label scanner finds an appended right vertex. -/
noncomputable def CaiFuEQcBinaryHost.toPositive
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small)
    (hpresent : (caiFuActualForeignPresentProgram P).run state.val = true) :
    CaiFuEQcBinaryPositiveHost P table := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  have hp : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code := by
    have hs := caiFuEQcBinaryForeignPresentProgram_semantic
      P table large host
    rw [← hcode] at hpresent
    rw [hs] at hpresent
    exact of_decide_eq_true hpresent
  exact CaiFuEQcBinaryPositiveHost.ofClosed P table large host hp

/-- A binary host state with a foreign vertex becomes a positive host with the same code. -/
theorem CaiFuEQcBinaryHost.toPositive_code
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small)
    (hpresent : (caiFuActualForeignPresentProgram P).run state.val = true) :
    (state.toPositive P table hpresent).val = state.val := by
  unfold CaiFuEQcBinaryHost.toPositive
  exact Classical.choose_spec
    (Classical.choose_spec state.property).2

/-- The semantic guarded step uses the same erased source bound and
the same fixed raw gadget.  The zero-foreign branch is the identity. -/
noncomputable def CaiFuEQcBinaryHost.step
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    CaiFuEQcBinaryHost P table small := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedEQcPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · let actualWide := actual.widenCaiFuEQcBound hlarge.1
    have htableWide : ∀ ports : Fin 2 → Fin 2,
        actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
      exact htable ports
    let family := caiFuBinaryCoreSubstitutionFamily
      Q table actualWide scalar hscalar htableWide
    let selected := firstForeignVertex Q.palette host.code hp
    let next := host.replaceForeign Q []
      [caiFuBinaryCoreSignature table] family selected
      (firstForeignVertex_foreign Q.palette host.code hp)
    exact CaiFuEQcBinaryHost.ofClosed P table hlarge.1 next
  · exact state

/-- The guarded semantic step's raw bytes are exactly the fixed paid
positive insertion when the label scanner succeeds, and are unchanged
when it fails.  This is the local equality used by the costed fold. -/
theorem CaiFuEQcBinaryHost.step_code
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    (state.step P table actual scalar hscalar htable).val =
      if hpresent : (caiFuActualForeignPresentProgram P).run state.val = true
      then (caiFuEQcBinaryPositiveInsertionProgram P table actual).run
        (state.toPositive P table hpresent)
      else state.val := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedEQcPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [← hcode, caiFuEQcBinaryForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuEQcBinaryPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode.symm
    rw [hinput]
    have htableWide : ∀ ports : Fin 2 → Fin 2,
        (actual.widenCaiFuEQcBound hlarge.1).sourceValue ports =
          scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
      exact htable ports
    rw [caiFuEQcBinaryPositiveInsertionProgram_replaceForeign
      P table actual hlarge.1 scalar hscalar htableWide host hp]
    dsimp only [CaiFuEQcBinaryHost.step]
    split_ifs with h
    · rfl
    · exact False.elim (h hp)
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [← hcode, caiFuEQcBinaryForeignPresentProgram_semantic, hzero]
      decide
    rw [dite_eq_right habsent]
    dsimp only [CaiFuEQcBinaryHost.step]
    split_ifs with h
    · exact False.elim (hp h)
    · rfl

end SymPlGH.Bridge
