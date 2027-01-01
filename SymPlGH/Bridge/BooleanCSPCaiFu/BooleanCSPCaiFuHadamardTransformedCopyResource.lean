module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardProjectiveCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources
public import SymPlGH.Problem.HolographicRows

/-!
# The named parity row after the Hadamard palette change

The original named ternary even-parity row becomes a four-scaled
ternary equality row at the same palette index and in the same
physical port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Problem
open SymPlGH.Problem.Holographic

variable {F : Type} [Field F]

/-- The named ternary parity row is four-scaled equality after the
Boolean Hadamard change of basis. The cast records the original
physical arity and preserves its ordered port indices. -/
theorem caiFuHadamard_namedParityThree_transformedTable
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 2)
    (bits : Fin 3 → Fin 2) :
    (leftSignature (caiFuHadamardMatrix (F := F))
      (palette.left.get gate.label)).table
        (bits ∘ Fin.cast gate.arityEq) =
      4 * (caiFuCopySignature (F := F) 3).table bits := by
  have hsource (assignment : Fin 3 → Fin 2) :
      (palette.left.get gate.label).table
          (assignment ∘ Fin.cast gate.arityEq) =
        (caiFuEvenParitySignature (F := F) 3).table assignment := by
    have h := congrFun gate.actual_ternary_table assignment
    have hb := congrFun
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false gate.label 3 gate.arityEq) assignment
    exact hb.symm.trans h
  have htransform := leftSignature_table_cast
    (caiFuHadamardMatrix (F := F))
    (palette.left.get gate.label) gate.arityEq.symm bits
  have hsum :
      (∑ input : Fin 3 → Fin 2,
        (palette.left.get gate.label).table
            (input ∘ Fin.cast gate.arityEq) *
          ∏ port : Fin 3,
            caiFuHadamardMatrix (F := F)
              (input port) (bits port)) =
      (Holographic.leftSignature
        (caiFuHadamardMatrix (F := F))
        (caiFuEvenParitySignature (F := F) 3)).table bits := by
    change _ = ∑ input : Fin 3 → Fin 2,
      (caiFuEvenParitySignature (F := F) 3).table input *
        ∏ port : Fin 3,
          caiFuHadamardMatrix (F := F) (input port) (bits port)
    apply Finset.sum_congr rfl
    intro input _
    rw [hsource input]
  calc
    _ = ∑ input : Fin 3 → Fin 2,
          (palette.left.get gate.label).table
              (input ∘ Fin.cast gate.arityEq) *
            ∏ port : Fin 3,
              caiFuHadamardMatrix (F := F)
                (input port) (bits port) := by
          convert htransform using 1 <;> rfl
    _ = _ := hsum.trans
      (caiFuHadamard_evenParityThree_eq_fourCopy bits)

/-- The same equation at the actual row of the transformed palette.
The row index stays numerically identical under the palette map. -/
theorem caiFuHadamard_namedParityThree_paletteRow
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 2)
    (index : Fin
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        palette).left.length)
    (hindex : index.val = gate.label.val)
    (harity : ((Holographic.palette
      (caiFuHadamardMatrix (F := F)) palette).left.get index).arity = 3)
    (bits : Fin 3 → Fin 2) :
    ((Holographic.palette (caiFuHadamardMatrix (F := F))
      palette).left.get index).table (bits ∘ Fin.cast harity) =
      4 * (caiFuCopySignature (F := F) 3).table bits := by
  have hget :
      (Holographic.palette (caiFuHadamardMatrix (F := F))
        palette).left.get index =
      leftSignature (caiFuHadamardMatrix (F := F))
        (palette.left.get gate.label) := by
    let sourceIndex : Fin palette.left.length :=
      ⟨index.val, by simpa [Holographic.palette] using index.isLt⟩
    have hsourceIndex : sourceIndex = gate.label := Fin.ext hindex
    have hmap :
        (palette.left.map (leftSignature
          (caiFuHadamardMatrix (F := F)))).get index =
        leftSignature (caiFuHadamardMatrix (F := F))
          (palette.left.get sourceIndex) := by
      calc
        _ = (palette.left.map (leftSignature
              (caiFuHadamardMatrix (F := F))))[index.val] :=
          List.get_eq_getElem
        _ = leftSignature (caiFuHadamardMatrix (F := F))
              palette.left[sourceIndex.val] := by
          exact List.getElem_map _
        _ = _ := by rw [List.get_eq_getElem]
    simpa [Holographic.palette, hsourceIndex] using hmap
  have htable := signatureTable_cast_congr
    ((Holographic.palette (caiFuHadamardMatrix (F := F))
      palette).left.get index)
    (leftSignature (caiFuHadamardMatrix (F := F))
      (palette.left.get gate.label)) hget harity.symm
      gate.arityEq.symm bits
  exact htable.trans
    (caiFuHadamard_namedParityThree_transformedTable gate bits)

/-- Once a scaled right equality collar is physically available in
the Hadamard palette, its transformed named ternary parity row gives
an actual one-to-two copy. Both nonzero scalars remain in the result. -/
noncomputable def caiFuHadamardActualOneStrandCopyOfRightCap
    [CharZero F]
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 2)
    (rightCap : PaletteFormalBoundary
      (Holographic.palette (caiFuHadamardMatrix (F := F)) palette)
      (fun _ : Fin 2 => false))
    (capScale : Fˣ)
    (hcap : rightCap.sourceValue =
      fun assignment : Fin 2 → Fin 2 =>
        if assignment 0 = assignment 1 then (capScale : F) else 0) :
    ActualOneStrandCopy
      (Holographic.palette (caiFuHadamardMatrix (F := F)) palette) := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F)) palette
  let index : Fin transformed.left.length :=
    ⟨gate.label.val, by simp [transformed, Holographic.palette]⟩
  have hindex : index.val = gate.label.val := rfl
  have harity : (transformed.left.get index).arity = 3 := by
    simpa [transformed, Holographic.palette, index] using gate.arityEq
  let rowScale : Fˣ := Units.mk0 4 (by norm_num)
  apply ActualOneStrandCopy.ofScaledLeftTernaryCorolla
    transformed rightCap capScale hcap index harity rowScale
  intro bits
  rw [caiFuHadamard_namedParityThree_paletteRow
    gate index hindex harity bits]
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  have hcopy (x y z : Fin 2) :
      (caiFuCopySignature (F := F) 3).table ![x,y,z] =
        if x = y ∧ y = z then 1 else 0 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]
  rw [hcopy]
  by_cases heq : bits 0 = bits 1 ∧ bits 1 = bits 2 <;>
    simp [heq, rowScale]

end SymPlGH.Bridge
