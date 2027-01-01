module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualArityDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Costed substitution of any actual Cai–Fu ternary right table

An actual three-port right boundary supplies an exact replacement for
one adjoined ordered ternary symbol. A nonzero projective scale is
also supported; the fixed-palette compiler corrects that scale at
each occurrence. The table need not be symmetric or arise from the
named binary-to-ternary construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The ordered ternary right table to adjoin. -/
def caiFuActualTernarySignature
    {F : Type} (table : (Fin 3 → Fin 2) → F) :
    Statement.Signature F 2 where
  arity := 3
  table := table

private theorem cai_fu_actual_ternary_right_decoder
    {F : Type} [Field F]
    (palette : Palette F 2)
    (label : Fin palette.right.length)
    (sig : Statement.Signature F 2)
    (hget : palette.right.get label = sig)
    (ports : Fin sig.arity → Fin 2) :
    closedPaletteSignature palette sig.arity
        (true, label.val) (ports ∘ Fin.revPerm) =
      sig.table ports := by
  cases hget
  rw [closedPaletteSignature_valid_right]
  congr 1
  funext i
  simp [Function.comp_def]

/-- The right decoder's port reversal cancels the ordered
three-boundary substitution reversal. -/
theorem caiFuActualTernary_closedDecoder
    {F : Type} [Field F]
    (palette : Palette F 2)
    (table : (Fin 3 → Fin 2) → F)
    (ports : Fin 3 → Fin 2) :
    closedPaletteSignature
        (palette.extend [] [caiFuActualTernarySignature table])
        3 (true, palette.right.length)
        (ports ∘ Fin.revPerm) = table ports := by
  let target := palette.extend []
    [caiFuActualTernarySignature table]
  let label : Fin target.right.length :=
    ⟨palette.right.length, by simp [target, Palette.extend]⟩
  have hget : target.right.get label =
      caiFuActualTernarySignature table := by
    simp [target, label, Palette.extend,
      List.get_eq_getElem, List.getElem_append_right]
  exact cai_fu_actual_ternary_right_decoder target label
    (caiFuActualTernarySignature table) hget ports

/-- A one-symbol right extension has just its new ternary label. -/
theorem caiFuActualTernary_foreign_unique
    {F : Type}
    (palette : Palette F 2)
    (table : (Fin 3 → Fin 2) → F)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend [] [caiFuActualTernarySignature table])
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
      have hindexEq : index =
          ⟨palette.right.length, by
            simp [paletteSide, Palette.extend]⟩ :=
        Fin.ext hindexVal
      subst index
      have hternary :
          (caiFuActualTernarySignature table).arity = arity := by
        simpa [paletteSide, Palette.extend,
          List.get_eq_getElem, List.getElem_append_right]
          using harity
      exact ⟨hternary.symm, by simp [hnumber]⟩

/-- A scaled actual three-port boundary realizes every foreign
label in the one-symbol right extension. -/
noncomputable def caiFuActualTernarySubstitutionFamily
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    FixedPaletteSubstitution P []
      [caiFuActualTernarySignature table] where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨harity, hlabel⟩ :=
      caiFuActualTernary_foreign_unique P.palette table
        arity label hvalid hforeign
    subst arity
    subst label
    exact AdjoinedGadgetRealization.ofScaledActualBoundary
      P [] [caiFuActualTernarySignature table]
      3 (true, P.palette.right.length)
      actual scalar hscalar (by
        intro ports
        rw [caiFuActualTernary_closedDecoder]
        exact htable ports)

end SymPlGH.Bridge
