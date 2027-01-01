module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedFourCoverHardness

/-!
# Paid Lemma 38 fixed-degree cover hardness transport

The source has exact planar EQ_k rows and the binary cover interaction.
A named same-shore EQ_k in the target pays for source equality rows;
an actual two-port Figure 4.2 path pays for each cover row. The
cover hard seed and both costed queries are composed here. The
interpolation that supplies the named diagonal recognizers is a
separate published step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2)

/-- The two physical transformations compose to one standard-TM2
finite query from the fixed-degree cover source into the original
palette. Its answer correction is exact identity. -/
noncomputable def guoWilliamsCoverFixedToPaletteFiniteQuery
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k)
    (hcover :
      (fun ports : Fin 2 → Fin 2 =>
        guoWilliamsGenerator (0 : P.K) 1 (ports 0) (ports 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false)) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding
        (caiFuGWBinarySinglePresentation P
          (guoWilliamsGenerator 0 1)) k)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel
          (caiFuGWBinarySinglePresentation P
            (guoWilliamsGenerator 0 1)) k =>
        planarHolantTarget
          (caiFuBoundedCopyPresentation
            (caiFuGWBinarySinglePresentation P
              (guoWilliamsGenerator 0 1)) 4)
          input.val.val)
      (planarHolantTarget P) := by
  let first := guoWilliamsCoverFixedToAdjoinedFiniteQuery P eqIndex k heq
  let second := caiFuBinaryCoreStructuredFiniteQueryOfMem P
    (fun ports : Fin 2 → Fin 2 =>
      guoWilliamsGenerator (0 : P.K) 1 (ports 0) (ports 1))
    1 (by norm_num) (by simpa only [one_mul] using hcover)
  exact second.comp first

private theorem guoWilliamsCoverMatrix_eq :
    guoWilliamsGenerator (0 : P.K) 1 =
      caiFuSymmetricBinaryMatrix 0 1 1 := by
  funext first second
  fin_cases first <;> fin_cases second <;>
    simp [guoWilliamsGenerator, caiFuSymmetricBinaryMatrix]

/-- The checked degree-three cover seed is stated with the same
literal `[0,1,1]` matrix as Figure 4.2. -/
theorem guo_williams_cover_fixed_three_encoded_hard :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P
        (guoWilliamsGenerator 0 1)) 3 := by
  rw [guoWilliamsCoverMatrix_eq P]
  exact cai_fu_gw_cover_fixed_three_encoded_hard P

/-- The degree-four seed uses the checked perfect-matching selector,
including the empty source graph. -/
theorem guo_williams_cover_fixed_four_encoded_hard :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P
        (guoWilliamsGenerator 0 1)) 4 := by
  rw [guoWilliamsCoverMatrix_eq P]
  exact cai_fu_gw_cover_fixed_four_encoded_hard P

end SymPlGH.Bridge
