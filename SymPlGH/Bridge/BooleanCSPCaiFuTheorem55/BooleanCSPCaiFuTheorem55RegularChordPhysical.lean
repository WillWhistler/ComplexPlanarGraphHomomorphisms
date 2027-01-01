module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularOuterAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryPair
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstSign

/-!
# Physical two-copy chord for Cai–Fu Theorem 5.5

The second four-port boundary is turned by two clicks. A literal
right diagonal is transferred to the left shore by unit equality
caps, and the other joined wire is a unit left equality cap. The
result is the ordered source table used in the regular matrix proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- A half-turn of an all-right ordered four-port boundary. -/
def caiFuFourRotateTwo
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  (source.rotateN 2).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- Rotating a four-port boundary by two clicks permutes its arguments cyclically by two. -/
@[simp] theorem caiFuFourRotateTwo_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (a b c d : Fin 2) :
    (caiFuFourRotateTwo source).sourceValue ![a,b,c,d] =
      source.sourceValue ![c,d,a,b] := by
  rw [caiFuFourRotateTwo,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A literal all-right two-copy gadget with one weighted left
chord. The right diagonal is turned to the left shore through actual
unit equality caps before the planar pair contraction. -/
def caiFuFourRegularChordPhysical
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuLemma46QuaternaryPair source (caiFuFourRotateTwo source)
    (caiFuActualLeftBinaryOfRight caps diagonal) (caps.cap false)

/-- The physical gadget is exactly the paper's three-variable
two-copy sum after the two unit equality constraints are eliminated. -/
theorem caiFuFourRegularChordPhysical_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (table : (Fin 4 → Fin 2) → K) (z : K)
    (hsource : source.sourceValue = table)
    (hdiag : ∀ u v : Fin 2,
      diagonal.sourceValue ![u,v] =
        if u = v then (if u = 0 then 1 else z) else 0)
    (bits : Fin 4 → Fin 2) :
    (caiFuFourRegularChordPhysical caps source diagonal).sourceValue bits =
      caiFuFourRegularChordChild table z bits := by
  have hcap (u v : Fin 2) :
      (caps.cap false).sourceValue ![u,v] =
        if u = v then 1 else 0 := by
    simpa using congrFun (caps.value false) ![u,v]
  rw [caiFuFourRegularChordPhysical,
    caiFuLemma46QuaternaryPair_value]
  simp_rw [caiFuActualLeftBinaryOfRight_value,
    caiFuFourRotateTwo_value, hsource, hdiag, hcap]
  simp [caiFuFourRegularChordChild, Fin.sum_univ_two]
  ring

/-- Unit equality caps remain literal and unit-weight after a right
signature is appended. -/
def ActualEqualityCaps.extendRight
    (caps : ActualEqualityCaps palette)
    (sig : Statement.Signature K 2) :
    ActualEqualityCaps (palette.extend [] [sig]) where
  cap side := (caps.cap side).extend [] [sig]
  value := by
    intro side
    rw [PaletteFormalBoundary.extend_sourceValue]
    exact caps.value side

def appendedRightDiagonalLabel
    (palette : Palette K 2) (z : K) :
    Fin (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).right.length :=
  ⟨palette.right.length, by simp [Palette.extend]⟩

theorem appendedRightDiagonalLabel_get
    (palette : Palette K 2) (z : K) :
    (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).right.get
      (appendedRightDiagonalLabel palette z) =
      guoWilliamsMarkedDiagonalSignature 1 z := by
  simp [appendedRightDiagonalLabel, Palette.extend,
    List.get_eq_getElem, List.getElem_append_right]

/-- The newly appended right `[1,0,z]` row is an actual planar
two-port corolla. -/
def caiFuAppendedRightDiagonal
    (palette : Palette K 2) (z : K) :
    PaletteFormalBoundary
      (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
      (fun _ : Fin 2 => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
    true (appendedRightDiagonalLabel palette z) 2 (by
      change ((palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).right.get
        (appendedRightDiagonalLabel palette z)).arity = 2
      rw [appendedRightDiagonalLabel_get]
      rfl)

/-- The appended right diagonal has value `1` at `(0, 0)`, `z` at `(1, 1)` and zero off the
    diagonal. -/
@[simp] theorem caiFuAppendedRightDiagonal_value
    (palette : Palette K 2) (z : K) (u v : Fin 2) :
    (caiFuAppendedRightDiagonal palette z).sourceValue ![u,v] =
      if u = v then (if u = 0 then 1 else z) else 0 := by
  have hvalue := congrFun
    (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
      (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
      true (appendedRightDiagonalLabel palette z) 2 (by
        change ((palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).right.get
          (appendedRightDiagonalLabel palette z)).arity = 2
        rw [appendedRightDiagonalLabel_get]
        rfl)) ![u,v]
  have htable := caiFuLemma53MarkedSignature_cast _ _
    (appendedRightDiagonalLabel_get palette z) ![u,v]
  calc
    _ = ((palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).right.get
        (appendedRightDiagonalLabel palette z)).table
          (![u,v] ∘ Fin.cast (by
            rw [appendedRightDiagonalLabel_get]
            rfl)) := by
      simpa [caiFuAppendedRightDiagonal, paletteSide] using hvalue
    _ = (guoWilliamsMarkedDiagonalSignature (1 : K) z).table ![u,v] := by
      convert htable using 1
      congr 1
    _ = _ := by
      fin_cases u <;> fin_cases v <;>
        simp [guoWilliamsMarkedDiagonalSignature]

/-- Every source four-port boundary obtains the regular chorded child
physically in the one-row marked extension. -/
def caiFuFourRegularChordFromMarked
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (z : K) :
    PaletteFormalBoundary
      (palette.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
      (fun _ : Fin 4 => false) :=
  caiFuFourRegularChordPhysical (caps.extendRight _)
    (source.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
    (caiFuAppendedRightDiagonal palette z)

/-- The regular chord built from a four-port boundary and the marked diagonal `z` has, at each bit
    word, the value of the regular chord child table `caiFuFourRegularChordChild` of the source
    table and `z`. -/
theorem caiFuFourRegularChordFromMarked_value
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (z : K) (bits : Fin 4 → Fin 2) :
    (caiFuFourRegularChordFromMarked caps source z).sourceValue bits =
      caiFuFourRegularChordChild source.sourceValue z bits := by
  exact caiFuFourRegularChordPhysical_value
    (caps.extendRight _) (source.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
    (caiFuAppendedRightDiagonal palette z) source.sourceValue z
    (PaletteFormalBoundary.extend_sourceValue source []
      [guoWilliamsMarkedDiagonalSignature 1 z])
    (caiFuAppendedRightDiagonal_value palette z) bits

end

end SymPlGH.Bridge
