module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCrossingCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossPaid

/-!
# Low-arity tables of the Hadamard transformed crossing resources

The fixed four-port crossing and binary parity row survive the
unnormalized Boolean Hadamard change of basis with explicit scalars.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Problem.Holographic

variable {F : Type} [Field F]

/-- The named binary even-parity row becomes twice binary equality
under the unnormalized Boolean Hadamard transform. -/
theorem caiFuHadamard_evenParityTwo_eq_twoCopy
    (output : Fin 2 → Fin 2) :
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (caiFuEvenParitySignature (F := F) 2)).table output =
      2 * (caiFuCopySignature (F := F) 2).table output := by
  have hout : output = ![output 0,output 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hout]
  change (∑ input : Fin 2 → Fin 2,
      (caiFuEvenParitySignature (F := F) 2).table input *
        ∏ port : Fin 2,
          caiFuHadamardMatrix (F := F) (input port)
            (![output 0,output 1] port)) = _
  have hreindex :
      (∑ input : Fin 2 → Fin 2,
        (caiFuEvenParitySignature (F := F) 2).table input *
          ∏ port : Fin 2,
            caiFuHadamardMatrix (F := F) (input port)
              (![output 0,output 1] port)) =
      ∑ pair : Fin 2 × Fin 2,
        (caiFuEvenParitySignature (F := F) 2).table
          ![pair.1,pair.2] *
          ∏ port : Fin 2,
            caiFuHadamardMatrix (F := F)
              (![pair.1,pair.2] port)
              (![output 0,output 1] port) := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro input
    have hi : input = ![input 0,input 1] := by
      funext port
      fin_cases port <;> rfl
    change _ = _
    conv_lhs => rw [hi]
    rfl
  rw [hreindex]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_two,
    Fin.sum_univ_two]
  simp only [caiFuEvenParitySignature, caiFuCopySignature]
  generalize h0 : output 0 = o0
  generalize h1 : output 1 = o1
  fin_cases o0 <;> fin_cases o1 <;>
    norm_num [caiFuEvenParitySignature, booleanHammingWeight,
      caiFuCopySignature, caiFuHadamardMatrix,
      booleanHadamardEntry, funext_iff, Fin.forall_fin_succ]

/-- A named source `EQᶜ₂` row transforms to twice binary equality.
The source and output port orders are unchanged. -/
theorem caiFuHadamard_namedParityTwo_transformedTable
    {palette : Palette F 2}
    (gate : CaiFuEvenParityGateResource palette 1)
    (bits : Fin 2 → Fin 2) :
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (palette.left.get gate.label)).table
        (bits ∘ Fin.cast gate.arityEq) =
      2 * (caiFuCopySignature (F := F) 2).table bits := by
  have hsource (assignment : Fin 2 → Fin 2) :
      (palette.left.get gate.label).table
          (assignment ∘ Fin.cast gate.arityEq) =
        (caiFuEvenParitySignature (F := F) 2).table assignment := by
    have hb := congrFun
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false gate.label 2 gate.arityEq) assignment
    have hcap := congrFun (gate.binary_cap_table palette) assignment
    have hparity :
        (caiFuEvenParitySignature (F := F) 2).table assignment =
          if assignment 0 = assignment 1 then 1 else 0 := by
      have hword : assignment = ![assignment 0,assignment 1] := by
        funext port
        fin_cases port <;> rfl
      rw [hword]
      generalize h0 : assignment 0 = a
      generalize h1 : assignment 1 = b
      fin_cases a <;> fin_cases b <;>
        simp [caiFuEvenParitySignature, booleanHammingWeight]
    exact (hb.symm.trans hcap).trans hparity.symm
  have htransform := Holographic.leftSignature_table_cast
    (caiFuHadamardMatrix (F := F))
    (palette.left.get gate.label) gate.arityEq.symm bits
  have hsum :
      (∑ input : Fin 2 → Fin 2,
        (palette.left.get gate.label).table
            (input ∘ Fin.cast gate.arityEq) *
          ∏ port : Fin 2,
            caiFuHadamardMatrix (F := F)
              (input port) (bits port)) =
      (Holographic.leftSignature
        (caiFuHadamardMatrix (F := F))
        (caiFuEvenParitySignature (F := F) 2)).table bits := by
    change _ = ∑ input : Fin 2 → Fin 2,
      (caiFuEvenParitySignature (F := F) 2).table input *
        ∏ port : Fin 2,
          caiFuHadamardMatrix (F := F) (input port) (bits port)
    apply Finset.sum_congr rfl
    intro input _
    rw [hsource input]
  calc
    _ = ∑ input : Fin 2 → Fin 2,
          (palette.left.get gate.label).table
              (input ∘ Fin.cast gate.arityEq) *
            ∏ port : Fin 2,
              caiFuHadamardMatrix (F := F)
                (input port) (bits port) := by
          convert htransform using 1 <;> rfl
    _ = _ := hsum.trans
      (caiFuHadamard_evenParityTwo_eq_twoCopy bits)

private def caiFuFourBooleanWordEquiv :
    (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun bits := (bits 0, bits 1, bits 2, bits 3)
  invFun tuple := ![tuple.1,tuple.2.1,tuple.2.2.1,tuple.2.2.2]
  left_inv bits := by funext port; fin_cases port <;> rfl
  right_inv tuple := by rcases tuple with ⟨a,b,c,d⟩; rfl

variable [CharZero F]

/-- The inverse-Hadamard image of the literal clockwise crossing is
one fourth of the same crossing in the same cyclic port order. -/
theorem caiFuHadamard_rightCrossing_eq_quarter
    (output : Fin 4 → Fin 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := F))
      (caiFuSparseCrossingSignature (K := F))).table output =
      (4 : F)⁻¹ * (caiFuSparseCrossingSignature (K := F)).table output := by
  have hout : output = ![output 0,output 1,output 2,output 3] := by
    funext port
    fin_cases port <;> rfl
  rw [hout]
  change (∑ input : Fin 4 → Fin 2,
      (caiFuSparseCrossingSignature (K := F)).table input *
        ∏ port : Fin 4,
          (caiFuHadamardMatrix (F := F))⁻¹
            (![output 0,output 1,output 2,output 3] port)
            (input port)) = _
  have hreindex :
      (∑ input : Fin 4 → Fin 2,
        (caiFuSparseCrossingSignature (K := F)).table input *
          ∏ port : Fin 4,
            (caiFuHadamardMatrix (F := F))⁻¹
              (![output 0,output 1,output 2,output 3] port)
              (input port)) =
      ∑ tuple : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (caiFuSparseCrossingSignature (K := F)).table
          ![tuple.1,tuple.2.1,tuple.2.2.1,tuple.2.2.2] *
          ∏ port : Fin 4,
            (caiFuHadamardMatrix (F := F))⁻¹
              (![output 0,output 1,output 2,output 3] port)
              (![tuple.1,tuple.2.1,tuple.2.2.1,tuple.2.2.2] port) := by
    apply Fintype.sum_equiv caiFuFourBooleanWordEquiv
    intro input
    have hi : input = ![input 0,input 1,input 2,input 3] := by
      funext port
      fin_cases port <;> rfl
    change _ = _
    conv_lhs => rw [hi]
    rfl
  rw [hreindex]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four,
    Fin.sum_univ_two]
  simp only [caiFuSparseCrossingSignature]
  simp_rw [caiFuSparseCrossTopTable_one_crossing]
  generalize h0 : output 0 = o0
  generalize h1 : output 1 = o1
  generalize h2 : output 2 = o2
  generalize h3 : output 3 = o3
  fin_cases o0 <;> fin_cases o1 <;> fin_cases o2 <;>
    fin_cases o3 <;>
    norm_num [caiFuHadamardMatrix_inv, caiFuHadamardMatrix,
      booleanHadamardEntry, Fin.prod_univ_four,
      Fin.sum_univ_two]

end SymPlGH.Bridge
