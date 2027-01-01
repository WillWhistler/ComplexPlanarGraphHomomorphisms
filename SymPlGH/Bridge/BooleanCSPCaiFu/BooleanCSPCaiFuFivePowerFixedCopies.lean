module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant

/-!
# Five fixed equality resources for unary powers

The bounded direct-copy palette with bound four literally lists the
degree-one through degree-five equality rows. Their one-vertex
corollas satisfy the exact retained-port equation used by the
physical unary-power construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- The direct Boolean copy signature on `1+k` ports is the
equality delta at its first retained port. -/
theorem caiFuCopySignature_append_table
    (k : ℕ) (boundary : Fin 1 → Fin 2)
    (internal : Fin k → Fin 2) :
    (caiFuCopySignature (F := F) (1 + k)).table
        (Fin.append boundary internal) =
      if internal = (fun _ => boundary 0) then 1 else 0 := by
  have hconst (state : Fin 2) :
      Fin.append boundary internal =
          (fun _ : Fin (1 + k) => state) ↔
        boundary 0 = state ∧
          internal = (fun _ : Fin k => state) := by
    constructor
    · intro h
      constructor
      · have hv := congrFun h (Fin.castAdd k (0 : Fin 1))
        simpa using hv
      · funext j
        have hv := congrFun h (Fin.natAdd 1 j)
        simpa using hv
    · rintro ⟨hb, hi⟩
      funext j
      cases j using Fin.addCases with
      | left j =>
          fin_cases j
          simpa using hb
      | right j =>
          simp [hi, Fin.append_right]
  simp only [caiFuCopySignature, hconst]
  generalize hstate : boundary 0 = state
  fin_cases state <;> simp_all

/-- The fixed palette index of the degree-`1+index` equality row. -/
def caiFuFivePowerCopyLabel
    (right : List (Statement.Signature F 2))
    (index : Fin 5) :
    Fin (caiFuBoundedCopyPalette right 4).left.length :=
  ⟨1 + index.val, by
    simp [caiFuBoundedCopyPalette]
    omega⟩

/-- The `index`-th five-power copy label selects the copy signature of arity `1 + index` in the
    bounded copy palette. -/
theorem caiFuFivePowerCopyLabel_get
    (right : List (Statement.Signature F 2))
    (index : Fin 5) :
    (caiFuBoundedCopyPalette right 4).left.get
        (caiFuFivePowerCopyLabel right index) =
      caiFuCopySignature (F := F) (1 + index.val) := by
  simp [caiFuFivePowerCopyLabel, caiFuBoundedCopyPalette,
    List.get_eq_getElem, List.getElem_map,
    List.getElem_range]

/-- A palette label carrying a signature gives a corolla point of that signature. -/
theorem caiFuCorollaPoint_of_get
    (palette : Palette F 2)
    (label : Fin palette.left.length)
    (sig : Statement.Signature F 2)
    (hget : palette.left.get label = sig)
    (arity : ℕ) (harity : sig.arity = arity)
    (assignment : Fin arity → Fin 2) (value : F)
    (htable : sig.table
      (assignment ∘ Fin.cast harity) = value) :
    (PaletteFormalBoundary.paletteCorollaBoundaryAtArity
      palette false label arity
      (by
        change (palette.left.get label).arity = arity
        rw [hget]
        exact harity)).sourceValue assignment = value := by
  cases hget
  have hsource :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
      palette false label arity harity
  exact (congrFun hsource assignment).trans htable

/-- The fixed bounded-copy palette contains a direct equality row
at every one of the five degrees used in the orbit argument. -/
def caiFuFivePowerCopyBoundary
    (right : List (Statement.Signature F 2))
    (index : Fin 5) :
    PaletteFormalBoundary
      (caiFuBoundedCopyPalette right 4)
      (fun _ : Fin (1 + index.val) => true) := by
  have harity :
      ((caiFuBoundedCopyPalette right 4).left.get
        (caiFuFivePowerCopyLabel right index)).arity =
        1 + index.val := by
    rw [caiFuFivePowerCopyLabel_get]
    rfl
  exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (caiFuBoundedCopyPalette right 4)
    false (caiFuFivePowerCopyLabel right index)
    (1 + index.val) harity

/-- Each fixed corolla has the exact copy table required by the
five-power physical theorem. -/
theorem caiFuFivePowerCopyBoundary_table
    (right : List (Statement.Signature F 2))
    (index : Fin 5)
    (boundary : Fin 1 → Fin 2)
    (internal : Fin index.val → Fin 2) :
    (caiFuFivePowerCopyBoundary right index).sourceValue
        (Fin.append boundary internal) =
      if internal = (fun _ => boundary 0) then 1 else 0 := by
  exact caiFuCorollaPoint_of_get
    (caiFuBoundedCopyPalette right 4)
    (caiFuFivePowerCopyLabel right index)
    (caiFuCopySignature (F := F) (1 + index.val))
    (caiFuFivePowerCopyLabel_get right index)
    (1 + index.val) rfl
    (Fin.append boundary internal)
    (if internal = (fun _ => boundary 0) then 1 else 0)
    (caiFuCopySignature_append_table
      (F := F) index.val boundary internal)

/-- The five literal copy rows discharge the actual-power premise
for the fixed bounded-copy presentation. Its right signature list is
the original list, so no additional right symbol is introduced. -/
theorem caiFuBoundedCopyFive_actualPowers
    (P : Presentation 2)
    (rightUnary : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right 4)
      (fun _ : Fin 1 => false))
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    ∀ index : Fin 5,
      unaryBoundaryValue
          (caiFuPowerUnary (scalar ^ index.val) weight index) ∈
        actualBoundaryValues
          (caiFuBoundedCopyPalette P.palette.right 4)
          1 ![true] := by
  exact caiFuFiveActualPowers_of_copies
    (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
    (caiFuFivePowerCopyBoundary P.palette.right)
    (caiFuFivePowerCopyBoundary_table P.palette.right)
    rightUnary scalar weight htable

end SymPlGH.Bridge
