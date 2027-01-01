module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandFixedFourSource
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedCoverFieldTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicPerfectMask

/-!
# Unconditional degree-four cover hardness

The paid perfect matching procedure on the cubic bipartite source
supplies the mask for the regular-cover compiler. The official query
has equality arity four at every left vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- The degree-four plane NAND model is encoded hard. -/
theorem cai_fu_gw_nand_fixed_four_encoded_hard :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard caiFuGWNandSinglePresentation 4 := by
  apply caiFuGWNandFixedFourEncodedHard_of_matchingMask caiFuXZZCubicBipartitePerfectMaskProgram
  intro input
  exact caiFuXZZCubicBipartitePerfectMaskProgram_perfect input

/-- The fixed degree-four cover model is encoded hard over every presentation. -/
theorem cai_fu_gw_cover_fixed_four_encoded_hard (P : Presentation 2) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix 0 1 1)) 4 :=
  caiFuGWCoverFixedDegreeEncodedHard_over P 4 cai_fu_gw_nand_fixed_four_encoded_hard

end SymPlGH.Bridge
