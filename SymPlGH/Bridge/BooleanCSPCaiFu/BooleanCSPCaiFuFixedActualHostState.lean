module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualPositiveHost

/-!
# Bound-independent state for repeated fixed actual insertions

The encoded state is only a closed raw-backed labelled code.  Its
source-dependent bounded-copy palette and its planar validity are
erased certificates.  The fixed actual gadget has a fixed smaller
bound, and the same larger bound remains valid after each insertion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity

abbrev BooleanCSPCaiFuFixedActualHostState.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuFixedActualHostState
noncomputable abbrev BooleanCSPCaiFuFixedActualHostState.CodeBits := closedLabelledRawBackedBitEncoding

/-- One physical host with an erased copy bound at least the fixed
actual gadget's bound.  Its byte string is exactly its labelled code. -/
abbrev CaiFuActualHost
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :=
  { code : Code // ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedCopyPresentation P large).palette.extend []
          [caiFuActualTernarySignature table]),
        host.code = code }

/-- The bit encoding of `CaiFuActualHost P table small`. -/
noncomputable def caiFuActualHostBitEncoding
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) : BitEncoding (CaiFuActualHost P table small) :=
  BitEncoding.restrict CodeBits (fun code =>
    ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedCopyPresentation P large).palette.extend []
          [caiFuActualTernarySignature table]),
        host.code = code)

/-- Pack a certified physical source without recording its copy bound
in the encoded input. -/
def CaiFuActualHost.ofClosed
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small large : ℕ} (hle : small ≤ large)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    CaiFuActualHost P table small :=
  ⟨host.code, large, hle, host, rfl⟩

/-- The structural positive input exists exactly when the fixed paid
label scanner finds an appended right vertex. -/
noncomputable def CaiFuActualHost.toPositive
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuActualHost P table small)
    (hpresent : (caiFuActualForeignPresentProgram P).run state.val = true) :
    CaiFuActualPositiveHost P table := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  have hp : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code := by
    have hs := caiFuActualForeignPresentProgram_semantic
      P table large host
    rw [← hcode] at hpresent
    rw [hs] at hpresent
    exact of_decide_eq_true hpresent
  exact CaiFuActualPositiveHost.ofClosed P table large host hp

/-- A host state with a foreign vertex becomes a positive host with the same code. -/
theorem CaiFuActualHost.toPositive_code
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuActualHost P table small)
    (hpresent : (caiFuActualForeignPresentProgram P).run state.val = true) :
    (state.toPositive P table hpresent).val = state.val := by
  unfold CaiFuActualHost.toPositive
  exact Classical.choose_spec
    (Classical.choose_spec state.property).2

/-- The semantic guarded step uses the same erased source bound and
the same fixed raw gadget.  The zero-foreign branch is the identity. -/
noncomputable def CaiFuActualHost.step
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuActualHost P table small) :
    CaiFuActualHost P table small := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedCopyPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · let actualWide := actual.widenCaiFuCopyBound hlarge.1
    have htableWide : ∀ ports : Fin 3 → Fin 2,
        actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
      exact htable ports
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let selected := firstForeignVertex Q.palette host.code hp
    let next := host.replaceForeign Q []
      [caiFuActualTernarySignature table] family selected
      (firstForeignVertex_foreign Q.palette host.code hp)
    exact CaiFuActualHost.ofClosed P table hlarge.1 next
  · exact state

/-- The guarded semantic step's raw bytes are exactly the fixed paid
positive insertion when the label scanner succeeds, and are unchanged
when it fails.  This is the local equality used by the costed fold. -/
theorem CaiFuActualHost.step_code
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuActualHost P table small) :
    (state.step P table actual scalar hscalar htable).val =
      if hpresent : (caiFuActualForeignPresentProgram P).run state.val = true
      then (caiFuActualPositiveInsertionProgram P table actual).run
        (state.toPositive P table hpresent)
      else state.val := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedCopyPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [← hcode, caiFuActualForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuActualPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode.symm
    rw [hinput]
    have htableWide : ∀ ports : Fin 3 → Fin 2,
        (actual.widenCaiFuCopyBound hlarge.1).sourceValue ports =
          scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
      exact htable ports
    rw [caiFuActualPositiveInsertionProgram_replaceForeign
      P table actual hlarge.1 scalar hscalar htableWide host hp]
    dsimp only [CaiFuActualHost.step]
    split_ifs with h
    · rfl
    · exact False.elim (h hp)
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [← hcode, caiFuActualForeignPresentProgram_semantic, hzero]
      decide
    rw [dite_eq_right habsent]
    dsimp only [CaiFuActualHost.step]
    split_ifs with h
    · exact False.elim (hp h)
    · rfl

end SymPlGH.Bridge
