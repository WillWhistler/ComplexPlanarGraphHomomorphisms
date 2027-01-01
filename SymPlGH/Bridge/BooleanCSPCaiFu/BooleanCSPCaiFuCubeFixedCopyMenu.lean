module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualWeightedCopyPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies

/-!
# Cube-root actual menus from one right unary and fixed copies

The fixed bounded-copy palette contains EQ₂, EQ₃, and EQ₄. Capping
the latter two with one or two copies of a single right `[s,sω]`
unary yields positive weighted EQ₂ wires at `1,ω,ω²`. Its EQ₁,
EQ₂, and EQ₃ rows similarly yield positive unary probes at those
three weights.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- The direct copy signature on two retained ports and `k`
internal ports is the two-port equality delta. -/
theorem caiFuCopySignature_append_two_table
    (k : ℕ) (boundary : Fin 2 → Fin 2)
    (internal : Fin k → Fin 2) :
    (caiFuCopySignature (F := F) (2 + k)).table
        (Fin.append boundary internal) =
      if boundary 0 = boundary 1 ∧
          internal = (fun _ => boundary 0) then 1 else 0 := by
  have hconst (state : Fin 2) :
      Fin.append boundary internal =
          (fun _ : Fin (2 + k) => state) ↔
        boundary 0 = state ∧ boundary 1 = state ∧
          internal = (fun _ : Fin k => state) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have hv := congrFun h (Fin.castAdd k (0 : Fin 2))
        simpa using hv
      · have hv := congrFun h (Fin.castAdd k (1 : Fin 2))
        simpa using hv
      · funext j
        have hv := congrFun h (Fin.natAdd 2 j)
        simpa using hv
    · rintro ⟨hfirst, hsecond, hi⟩
      funext j
      cases j using Fin.addCases with
      | left j =>
          fin_cases j
          · simpa using hfirst
          · simpa using hsecond
      | right j =>
          simp [hi, Fin.append_right]
  simp only [caiFuCopySignature, hconst]
  generalize hfirst : boundary 0 = first
  generalize hsecond : boundary 1 = second
  fin_cases first <;> fin_cases second <;> simp_all

/-- The label of the `index`-th wire copy in the bounded copy palette. -/
def caiFuCubeWireCopyLabel
    (right : List (Statement.Signature F 2))
    (index : Fin 3) :
    Fin (caiFuBoundedCopyPalette right 4).left.length :=
  ⟨2 + index.val, by
    simp [caiFuBoundedCopyPalette]
    omega⟩

/-- The cube wire copy label carries the copy signature of arity `2 + index`. -/
theorem caiFuCubeWireCopyLabel_get
    (right : List (Statement.Signature F 2))
    (index : Fin 3) :
    (caiFuBoundedCopyPalette right 4).left.get
        (caiFuCubeWireCopyLabel right index) =
      caiFuCopySignature (F := F) (2 + index.val) := by
  simp [caiFuCubeWireCopyLabel, caiFuBoundedCopyPalette,
    List.get_eq_getElem, List.getElem_map,
    List.getElem_range]

/-- The named EQ₂/EQ₃/EQ₄ corolla selected by a cube-menu index. -/
def caiFuCubeWireCopyBoundary
    (right : List (Statement.Signature F 2))
    (index : Fin 3) :
    PaletteFormalBoundary
      (caiFuBoundedCopyPalette right 4)
      (fun _ : Fin (2 + index.val) => true) := by
  have harity :
      ((caiFuBoundedCopyPalette right 4).left.get
        (caiFuCubeWireCopyLabel right index)).arity =
          2 + index.val := by
    rw [caiFuCubeWireCopyLabel_get]
    rfl
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (caiFuBoundedCopyPalette right 4) false
    (caiFuCubeWireCopyLabel right index)
    (2 + index.val) harity

/-- The cube wire copy boundary is one exactly when the two boundary bits agree and all internal
    bits equal them. -/
theorem caiFuCubeWireCopyBoundary_table
    (right : List (Statement.Signature F 2))
    (index : Fin 3)
    (boundary : Fin 2 → Fin 2)
    (internal : Fin index.val → Fin 2) :
    (caiFuCubeWireCopyBoundary right index).sourceValue
        (Fin.append boundary internal) =
      if boundary 0 = boundary 1 ∧
          internal = (fun _ => boundary 0) then 1 else 0 := by
  exact caiFuCorollaPoint_of_get
    (caiFuBoundedCopyPalette right 4)
    (caiFuCubeWireCopyLabel right index)
    (caiFuCopySignature (F := F) (2 + index.val))
    (caiFuCubeWireCopyLabel_get right index)
    (2 + index.val) rfl
    (Fin.append boundary internal)
    (if boundary 0 = boundary 1 ∧
      internal = (fun _ => boundary 0) then 1 else 0)
    (caiFuCopySignature_append_two_table
      (F := F) index.val boundary internal)

/-- A single right `[s,sω]` row and the fixed EQ₂/EQ₃/EQ₄
corollas realize all three powered equality wires. -/
theorem caiFuBoundedCopy_cubeWireAtPower
    (P : Presentation 2)
    (rightUnary : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right 4)
      (fun _ : Fin 1 => false))
    (scalar omega : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else omega))
    (index : Fin 3) :
    ∃ wire : PaletteFormalBoundary
        (caiFuBoundedCopyPalette P.palette.right 4)
        (fun _ : Fin 2 => true),
      ∀ a b : Fin 2,
        wire.sourceValue ![a, b] =
          if a = b then
            scalar ^ index.val *
              (if a = 0 then 1 else omega ^ index.val)
          else 0 :=
  caiFuActualWeightedCopyPower_of_copy
    (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
    index.val
    (caiFuCubeWireCopyBoundary P.palette.right index)
    rightUnary
    (caiFuCubeWireCopyBoundary_table P.palette.right index)
    scalar omega htable

/-- The fixed degree-five copy palette supplies every positive
cube-menu unary probe from one actual right `[s,sω]` row. -/
theorem caiFuBoundedCopy_cubeProbes
    (P : Presentation 2)
    (rightUnary : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right 4)
      (fun _ : Fin 1 => false))
    (scalar omega : P.K)
    (hscalar : scalar ≠ 0)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else omega)) :
    CaiFuActualCubeProbes
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega := by
  have hpower (index : Fin 3) :
      ∃ scale : P.K, ∃ unary : Fin 2 → P.K,
        scale ≠ 0 ∧
        unaryBoundaryValue unary ∈
          actualBoundaryValues
            (caiFuBoundedCopyPalette P.palette.right 4)
            1 ![true] ∧
        ∀ state : Fin 2,
          unary state = scale *
            (if state = 0 then 1 else omega ^ index.val) := by
    let five : Fin 5 := ⟨index.val, by omega⟩
    refine ⟨scalar ^ index.val,
      caiFuPowerUnary (scalar ^ index.val) omega five,
      pow_ne_zero _ hscalar, ?_, ?_⟩
    · exact caiFuBoundedCopyFive_actualPowers
        P rightUnary scalar omega htable five
    · intro state
      fin_cases state <;> simp [caiFuPowerUnary, five]
  change ∀ weight : P.K,
    CaiFuCubeWeight omega weight →
      ∃ scale : P.K, ∃ unary : Fin 2 → P.K,
        scale ≠ 0 ∧
        unaryBoundaryValue unary ∈
          actualBoundaryValues
            (caiFuBoundedCopyPalette P.palette.right 4) 1 ![true] ∧
        ∀ state : Fin 2,
          unary state = scale *
            (if state = 0 then 1 else weight)
  intro weight hweight
  rcases hweight with hone | homega | homegaTwo
  · subst weight
    simpa only [Fin.val_zero, pow_zero] using hpower 0
  · subst weight
    simpa only [Fin.val_one,
      pow_one] using hpower 1
  · subst weight
    simpa only [Fin.val_two] using hpower 2

/-- The same fixed copy palette supplies actual positive weighted
equality wires for all three cube-menu weights. -/
theorem caiFuBoundedCopy_cubeWires
    (P : Presentation 2)
    (rightUnary : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right 4)
      (fun _ : Fin 1 => false))
    (scalar omega : P.K)
    (hscalar : scalar ≠ 0)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else omega)) :
    CaiFuActualCubeWires
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega := by
  have hpower (index : Fin 3) :
      ∃ scale : P.K,
        scale ≠ 0 ∧
        ∃ wire : PaletteFormalBoundary
          (caiFuBoundedCopyPalette P.palette.right 4)
          (fun _ : Fin 2 => true),
          ∀ a b : Fin 2,
            wire.sourceValue ![a, b] =
              if a = b then
                scale *
                  (if a = 0 then 1 else omega ^ index.val)
              else 0 := by
    obtain ⟨wire, hwire⟩ :=
      caiFuBoundedCopy_cubeWireAtPower
        P rightUnary scalar omega htable index
    exact ⟨scalar ^ index.val,
      pow_ne_zero _ hscalar, wire, hwire⟩
  change ∀ weight : P.K,
    CaiFuCubeWeight omega weight →
      ∃ scale : P.K,
        scale ≠ 0 ∧
        ∃ wire : PaletteFormalBoundary
          (caiFuBoundedCopyPalette P.palette.right 4)
          (fun _ : Fin 2 => true),
          ∀ a b : Fin 2,
            wire.sourceValue ![a, b] =
              if a = b then
                scale * (if a = 0 then 1 else weight)
              else 0
  intro weight hweight
  rcases hweight with hone | homega | homegaTwo
  · subst weight
    simpa only [Fin.val_zero,
      pow_zero] using hpower 0
  · subst weight
    simpa only [Fin.val_one,
      pow_one] using hpower 1
  · subst weight
    simpa only [Fin.val_two] using hpower 2

end SymPlGH.Bridge
