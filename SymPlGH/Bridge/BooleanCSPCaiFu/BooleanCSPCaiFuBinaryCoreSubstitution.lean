module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution

/-!
# Costed planar substitution of a right signature

A fixed actual right boundary supplies a replacement for one adjoined
right symbol when its exact table equals a nonzero scalar times that
symbol's table. The fixed-palette compiler writes the planar query
and corrects the scalar at every occurrence. The binary core wrappers
specialize this construction to two ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type}

/-- The ordered binary table to adjoin to the right palette. -/
def caiFuBinaryCoreSignature
    (table : (Fin 2 → Fin 2) → F) :
    Statement.Signature F 2 where
  arity := 2
  table := table

private theorem cai_fu_selected_right_signature_decoder
    [Field F]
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

/-- The closed right decoder cancels the boundary reversal for a
single appended signature. -/
theorem caiFuRightSignature_closedDecoder
    [Field F]
    (palette : Palette F 2)
    (sig : Statement.Signature F 2)
    (ports : Fin sig.arity → Fin 2) :
    closedPaletteSignature (palette.extend [] [sig])
        sig.arity (true, palette.right.length) (ports ∘ Fin.revPerm) =
      sig.table ports := by
  let target := palette.extend [] [sig]
  let label : Fin target.right.length :=
    ⟨palette.right.length, by simp [target, Palette.extend]⟩
  have hget : target.right.get label = sig := by
    simp [target, label, Palette.extend,
      List.get_eq_getElem, List.getElem_append_right]
  exact cai_fu_selected_right_signature_decoder target label sig hget ports

/-- A one-symbol right extension has exactly one foreign label, of
the arity of its appended signature. -/
theorem caiFuRightSignature_foreign_unique
    (palette : Palette F 2)
    (sig : Statement.Signature F 2)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid (palette.extend [] [sig]) arity label)
    (hforeign : IsForeignLabel palette label) :
    arity = sig.arity ∧ label = (true, palette.right.length) := by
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
      have hindexVal : index.val = palette.right.length := by
        omega
      have hindexEq : index =
          ⟨palette.right.length, by
            simp [paletteSide, Palette.extend]⟩ :=
        Fin.ext hindexVal
      subst index
      have hsignature : sig.arity = arity := by
        simpa [paletteSide, Palette.extend,
          List.get_eq_getElem, List.getElem_append_right]
          using harity
      exact ⟨hsignature.symm, by simp [hnumber]⟩

/-- The foreign label of the ordered binary core. -/
theorem caiFuBinaryCore_foreign_unique
    (palette : Palette F 2)
    (table : (Fin 2 → Fin 2) → F)
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (palette.extend [] [caiFuBinaryCoreSignature table]) arity label)
    (hforeign : IsForeignLabel palette label) :
    arity = 2 ∧ label = (true, palette.right.length) :=
  caiFuRightSignature_foreign_unique palette (caiFuBinaryCoreSignature table)
    arity label hvalid hforeign

variable [Field F]

/-- The actual scaled boundary realizes the unique appended right
signature of the substitution family. -/
noncomputable def caiFuRightSignatureSubstitutionFamily
    (P : Presentation 2)
    (sig : Statement.Signature P.K 2)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin sig.arity => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports, actual.sourceValue ports = scalar * sig.table ports) :
    FixedPaletteSubstitution P [] [sig] where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨harity, hlabel⟩ :=
      caiFuRightSignature_foreign_unique P.palette sig
        arity label hvalid hforeign
    subst arity
    subst label
    exact AdjoinedGadgetRealization.ofScaledActualBoundary
      P [] [sig] sig.arity (true, P.palette.right.length)
      actual scalar hscalar (by
        intro ports
        rw [caiFuRightSignature_closedDecoder]
        exact htable ports)

/-- A scaled actual two-port boundary realizes an appended binary core. -/
noncomputable def caiFuBinaryCoreSubstitutionFamily
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    FixedPaletteSubstitution P [] [caiFuBinaryCoreSignature table] :=
  caiFuRightSignatureSubstitutionFamily P (caiFuBinaryCoreSignature table)
    actual scalar hscalar htable

/-- One planar query replaces a fixed actual right signature, with
standard polynomial-time query and scalar-corrected recovery programs. -/
noncomputable def caiFuRightSignatureStructuredFiniteQuery
    (P : Presentation 2)
    (sig : Statement.Signature P.K 2)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin sig.arity => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports, actual.sourceValue ports = scalar * sig.table ports) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding (P.extend [] [sig]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (P.extend [] [sig]))
      (planarHolantTarget P) := by
  let family := caiFuRightSignatureSubstitutionFamily
    P sig actual scalar hscalar htable
  exact {
    toFiniteQuery := gadgetFiniteQuery P [] [sig] family
    queryProgram := gadgetFiniteQueryQueriesProgram P [] [sig] family
    recoveryProgram := gadgetFiniteQueryRecoveryProgram P [] [sig] family
    queryProgram_run := gadgetFiniteQueryQueriesProgram_run P [] [sig] family
    recoveryProgram_run := gadgetFiniteQueryRecoveryProgram_run P [] [sig] family }

/-- The query and scalar-corrected answer writer have explicit
standard polynomial-time programs. -/
noncomputable def caiFuBinaryCoreStructuredFiniteQuery
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuBinaryCoreSignature table]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuBinaryCoreSignature table]))
      (planarHolantTarget P) :=
  caiFuRightSignatureStructuredFiniteQuery P (caiFuBinaryCoreSignature table)
    actual scalar hscalar htable

/-- Exact membership in the actual two-port set supplies the formal
boundary witness required by the substitution compiler. -/
theorem exists_caiFuBinaryCoreActualBoundary
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (scalar : P.K)
    (hactual :
      (fun ports : Fin 2 → Fin 2 => scalar * table ports) ∈
        actualBoundaryValues P.palette 2
          (fun _ : Fin 2 => false)) :
    ∃ actual : PaletteFormalBoundary P.palette
        (fun _ : Fin 2 => false),
      ∀ ports : Fin 2 → Fin 2,
        actual.sourceValue ports = scalar * table ports := by
  obtain ⟨gadget, hplane, ⟨cert, hword⟩, hvalue⟩ :=
    (mem_actualBoundaryValues_iff P.palette 2
      (fun _ : Fin 2 => false) _).mp hactual
  refine ⟨⟨gadget, hplane, cert, hword⟩, ?_⟩
  intro ports
  exact congrFun hvalue ports

/-- The source-facing adapter consumes an exact actual-boundary
membership theorem and constructs the costed one-query replacement. -/
noncomputable def caiFuBinaryCoreStructuredFiniteQueryOfMem
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hactual :
      (fun ports : Fin 2 → Fin 2 => scalar * table ports) ∈
        actualBoundaryValues P.palette 2
          (fun _ : Fin 2 => false)) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuBinaryCoreSignature table]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuBinaryCoreSignature table]))
      (planarHolantTarget P) := by
  classical
  let witness := exists_caiFuBinaryCoreActualBoundary
    P table scalar hactual
  let actual := Classical.choose witness
  have htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports :=
    Classical.choose_spec witness
  exact caiFuBinaryCoreStructuredFiniteQuery
    P table actual scalar hscalar htable

end SymPlGH.Bridge
