module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCopyNetworkReverseValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEQcRawRename

/-!
# Exact unrestricted parity value at the reverse CSP source

The right-major edge permutation, closed-network Hadamard identity,
and direct-copy incidence identity compose without changing the
encoded source. The only scalar is two per physical left row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open scoped Classical BigOperators

/-- The Hadamard transform keeps every right signature's arity and
numeric label position. -/
theorem caiFuHadamardRightValid_base
    (P : Presentation 2) {edgeCount : ℕ}
    (row : Row edgeCount)
    (hvalid : row.Valid
      (P.palette.right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))))) :
    row.Valid P.palette.right := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hbase : row.label < P.palette.right.length := by
    simpa using hlabel
  refine ⟨hbase, ?_⟩
  simpa [List.get_eq_getElem] using harity

/-- The unrestricted `EQᶜ(F̂)` source, after its costed reverse
incidence interpretation as planar `#CSP(F)`, satisfies the exact
closed-network value law. Empty left rows contribute their two
choices and repeated occurrences remain separate edges. -/
theorem caiFuEQcRawReverseSource_exactValue
    (P : Presentation 2)
    (input : CaiFuEQcRawSource
      (P.palette.right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))))) :
    (2 : P.K) ^ input.val.left.length *
      caiFuEQcRawValue
        (P.palette.right.map
          (Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))) input =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        (caiFuEQcRawReverseSourceFor P _
          (caiFuHadamardRightValid_base P) input) := by
  let sourceRight := P.palette.right.map
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := P.K)))
  let rename := rawCodeRightMajorPermutation input.val
    input.property.rightOnce
  let major := input.val.renameEdges rename
  let majorInput := input.renameEdges sourceRight rename
  have hrename :
      caiFuEQcRawValue sourceRight majorInput =
        caiFuEQcRawValue sourceRight input :=
    caiFuEQcRawValue_renameEdges sourceRight input rename
  have hcopy := caiFuEQcRawValue_copyHolant P majorInput
  have hreverse := caiFuEQcRawReverseSourceFor_copyValue
    P sourceRight (caiFuHadamardRightValid_base P) input
  calc
    (2 : P.K) ^ input.val.left.length *
        caiFuEQcRawValue sourceRight input =
      (2 : P.K) ^ majorInput.val.left.length *
        caiFuEQcRawValue sourceRight majorInput := by
      rw [hrename]
      simp [majorInput, CaiFuEQcRawSource.renameEdges,
        RawCode.renameEdges]
    _ = holant
          (caiFuBoundedCopyPalette
            P.palette.right major.edgeCount)
          (caiFuLeftArityRelabel major) := by
      simpa [major, majorInput, CaiFuEQcRawSource.renameEdges]
        using hcopy
    _ = fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right)
          (caiFuEQcRawReverseSourceFor P sourceRight
            (caiFuHadamardRightValid_base P) input) := by
      simpa [major, rename, sourceRight] using hreverse

end SymPlGH.Bridge
