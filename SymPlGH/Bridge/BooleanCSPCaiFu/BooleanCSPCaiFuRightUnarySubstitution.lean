module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu

/-!
# Paid right-unary substitution from an actual negative boundary

Cai–Fu Lemma 3.1 keeps the original right source vertex when it
contracts adjacent ports against left `EQᶜ₂` caps. Once its last
negative port has a projective table `s·[1,w]`, the generic fixed
palette eliminator removes the corresponding appended right symbol
by one standard-TM2 planar query to the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F]

omit [Field F] in
theorem unarySignature_table_cast_of_eq
    (first second : Statement.Signature F 2)
    (h : first = second)
    (bits : Fin second.arity → Fin 2) :
    first.table (bits ∘ Fin.cast (congrArg Statement.Signature.arity h)) =
      second.table bits := by
  cases h
  rfl

private theorem cai_fu_right_unary_decoder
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

/-- The right decoder's reversal cancels the reversed port order of
the physical gadget substitution interface. -/
theorem caiFuProjectiveRightUnary_closedDecoder
    (palette : Palette F 2) (w : F)
    (ports : Fin 1 → Fin 2) :
    closedPaletteSignature
        (palette.extend [] [caiFuProjectiveUnarySignature w])
        1 (true, palette.right.length)
        (ports ∘ Fin.revPerm) =
      (caiFuProjectiveUnarySignature w).table ports := by
  let target := palette.extend []
    [caiFuProjectiveUnarySignature w]
  let label : Fin target.right.length :=
    ⟨palette.right.length, by simp [target, Palette.extend]⟩
  have hget : target.right.get label =
      caiFuProjectiveUnarySignature w := by
    simp [target, label, Palette.extend, List.get_eq_getElem,
      List.getElem_append_right]
  exact cai_fu_right_unary_decoder target label
    (caiFuProjectiveUnarySignature w) hget ports

/-- The right one-symbol extension has exactly one foreign label. -/
theorem caiFuProjectiveRightUnary_foreign_unique
    (palette : Palette F 2) (w : F)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend [] [caiFuProjectiveUnarySignature w])
      arity label)
    (hforeign : IsForeignLabel palette label) :
    arity = 1 ∧ label = (true, palette.right.length) := by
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
      have hunary : (caiFuProjectiveUnarySignature w).arity =
          arity := by
        simpa [paletteSide, Palette.extend,
          List.get_eq_getElem, List.getElem_append_right]
          using harity
      exact ⟨hunary.symm, by simp [hnumber]⟩

/-- Exact projective table law in the generic reversed right decoder. -/
theorem caiFuProjectiveRightUnary_scaledTable
    (palette : Palette F 2)
    (actual : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (scalar w : F)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        scalar * (if state = 0 then 1 else w))
    (ports : Fin 1 → Fin 2) :
    actual.sourceValue ports =
      scalar * closedPaletteSignature
        (palette.extend [] [caiFuProjectiveUnarySignature w])
        1 (true, palette.right.length)
        (ports ∘ Fin.revPerm) := by
  rw [caiFuProjectiveRightUnary_closedDecoder]
  have hports : ports = ![ports 0] := by
    funext port
    fin_cases port
    rfl
  rw [hports, htable]
  by_cases hstate : ports 0 = 0
  · simp [caiFuProjectiveUnarySignature, hstate]
  · have hone : ports 0 = 1 :=
      Fin.eq_one_of_ne_zero (ports 0) hstate
    simp [caiFuProjectiveUnarySignature, hone]

/-- A physically realized right unary supplies the full fixed
replacement family, with its scalar handled per foreign occurrence. -/
noncomputable def caiFuScaledRightUnarySubstitutionFamily
    (P : Presentation 2)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (scalar w : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        scalar * (if state = 0 then 1 else w)) :
    FixedPaletteSubstitution P []
      [caiFuProjectiveUnarySignature w] where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨harity, hlabel⟩ :=
      caiFuProjectiveRightUnary_foreign_unique P.palette w
        arity label hvalid hforeign
    subst arity
    subst label
    exact AdjoinedGadgetRealization.ofScaledActualBoundary
      P [] [caiFuProjectiveUnarySignature w]
      1 (true, P.palette.right.length)
      actual scalar hscalar
      (caiFuProjectiveRightUnary_scaledTable
        P.palette actual scalar w htable)

/-- The actual right unary is eliminated by a source-paid one-query
planar reduction to the original palette. -/
noncomputable def caiFuScaledRightUnaryStructuredFiniteQuery
    (P : Presentation 2)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (scalar w : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        scalar * (if state = 0 then 1 else w)) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuProjectiveUnarySignature w]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuProjectiveUnarySignature w]))
      (planarHolantTarget P) := by
  let family := caiFuScaledRightUnarySubstitutionFamily
    P actual scalar w hscalar htable
  exact {
    toFiniteQuery := gadgetFiniteQuery P []
      [caiFuProjectiveUnarySignature w] family
    queryProgram := gadgetFiniteQueryQueriesProgram P []
      [caiFuProjectiveUnarySignature w] family
    recoveryProgram := gadgetFiniteQueryRecoveryProgram P []
      [caiFuProjectiveUnarySignature w] family
    queryProgram_run := by
      intro input
      exact gadgetFiniteQueryQueriesProgram_run P []
        [caiFuProjectiveUnarySignature w] family input
    recoveryProgram_run := by
      intro input
      exact gadgetFiniteQueryRecoveryProgram_run P []
        [caiFuProjectiveUnarySignature w] family input }

/-- Substituting a scaled right unary from an actual negative boundary is a one-query structured
    reduction. -/
theorem caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    (P : Presentation 2)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (scalar w : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ state : Fin 2,
      actual.sourceValue ![state] =
        scalar * (if state = 0 then 1 else w))
    (input : PlaneInput
      (P.extend [] [caiFuProjectiveUnarySignature w])) :
    ((caiFuScaledRightUnaryStructuredFiniteQuery
      P actual scalar w hscalar htable).queries input).length = 1 := by
  rfl

/-- The appended normalized row is a literal named right unary for
the extended palette, with unit projective scalar. -/
noncomputable def caiFuAdjoinedProjectiveRightUnary
    (P : Presentation 2) (w : P.K) :
    CaiFuNamedRightProjectiveUnary
      (P.extend [] [caiFuProjectiveUnarySignature w]) w := by
  let Q := P.extend [] [caiFuProjectiveUnarySignature w]
  let label : Fin Q.palette.right.length :=
    ⟨P.palette.right.length, by
      simp [Q, Presentation.extend, Palette.extend]⟩
  have hget : Q.palette.right.get label =
      caiFuProjectiveUnarySignature w := by
    simp [Q, label, Presentation.extend, Palette.extend,
      List.get_eq_getElem,
      List.getElem_append_right (Nat.le_refl P.palette.right.length)]
  refine ⟨label, ?_, 1, one_ne_zero, ?_⟩
  · exact congrArg Statement.Signature.arity hget ▸ rfl
  · intro state
    calc
      _ = (caiFuProjectiveUnarySignature w).table ![state] := by
        exact unarySignature_table_cast_of_eq _ _ hget ![state]
      _ = _ := by
        fin_cases state
        · change (1 : P.K) = (1 : P.K) * 1
          exact (one_mul _).symm
        · change w = (1 : P.K) * w
          exact (one_mul _).symm

end SymPlGH.Bridge
