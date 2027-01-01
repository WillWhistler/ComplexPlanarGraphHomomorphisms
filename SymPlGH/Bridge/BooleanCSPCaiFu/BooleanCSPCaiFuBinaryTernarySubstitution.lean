module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernaryResources
public import SymPlGH.Bridge.ActualBoundarySubstitution
public import SymPlGH.Bridge.ReversedPortPaletteDecoder
public import SymPlGH.Bridge.Gadget.GadgetFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Costed planar substitution of the Cai–Fu ternary signature

Given literal left degree-three copy and right ordered binary
resources in one fixed palette, the actual three-copy boundary
replaces an adjoined symmetric ternary right symbol. The
fixed-palette compiler prints planar host substitutions and carries
standard polynomial-time query and recovery programs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

private theorem cai_fu_right_table_decoder
    {K : Type} [Field K] {d : ℕ}
    (palette : Palette K d) (label : Fin palette.right.length)
    (sig : Statement.Signature K d)
    (hget : palette.right.get label = sig)
    (ports : Fin sig.arity → Fin d) :
    closedPaletteSignature palette sig.arity (true, label.val)
      (ports ∘ Fin.revPerm) = sig.table ports := by
  cases hget
  rw [closedPaletteSignature_valid_right]
  congr 1
  funext i
  simp [Function.comp_def]

/-- The closed palette signature of the appended ternary right label, read at the reversed ports,
    is the table of the binary-ternary signature. -/
theorem cai_fu_ternary_right_decoder
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (ports : Fin 3 → Fin 2) :
    closedPaletteSignature
        (P.palette.extend [] [caiFuBinaryTernarySignature matrix])
        3 (true, P.palette.right.length)
        (ports ∘ Fin.revPerm) =
      (caiFuBinaryTernarySignature matrix).table ports := by
  let target := P.palette.extend [] [caiFuBinaryTernarySignature matrix]
  let label : Fin target.right.length :=
    ⟨P.palette.right.length, by simp [target, Palette.extend]⟩
  have hget : target.right.get label =
      caiFuBinaryTernarySignature matrix := by
    simp [target, label, Palette.extend,
      List.get_eq_getElem, List.getElem_append_right]
  exact cai_fu_right_table_decoder target label
    (caiFuBinaryTernarySignature matrix) hget ports

/-- In the palette extended by a single right signature, a valid foreign label is unique. -/
theorem caiFuSingletonRight_foreign_unique
    (palette : Palette F 2)
    (matrix : Fin 2 → Fin 2 → F)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend [] [caiFuBinaryTernarySignature matrix])
      arity label)
    (hforeign : IsForeignLabel palette label) :
    arity = 3 ∧ label = (true, palette.right.length) := by
  rcases label with ⟨side, number⟩
  obtain ⟨index, hindex, harity⟩ := hvalid
  cases side with
  | false =>
      have hlt : index.val < palette.left.length := by
        simpa [paletteSide, Palette.extend] using index.isLt
      have hge : palette.left.length ≤ number := by
        simpa [IsForeignLabel, paletteSide] using hforeign
      omega
  | true =>
      have hlt : index.val < palette.right.length + 1 := by
        simpa [paletteSide, Palette.extend] using index.isLt
      have hge : palette.right.length ≤ number := by
        simpa [IsForeignLabel, paletteSide] using hforeign
      have hnumber : number = palette.right.length := by omega
      have hindexVal : index.val = palette.right.length := by omega
      have hindexEq : index = ⟨palette.right.length, by
          simp [paletteSide, Palette.extend]⟩ :=
        Fin.ext hindexVal
      subst index
      have hternary :
          (caiFuBinaryTernarySignature matrix).arity = arity := by
        simpa [paletteSide, Palette.extend, List.get_eq_getElem,
          List.getElem_append_right] using harity
      exact ⟨hternary.symm, by simp [hnumber]⟩

end SymPlGH.Bridge
