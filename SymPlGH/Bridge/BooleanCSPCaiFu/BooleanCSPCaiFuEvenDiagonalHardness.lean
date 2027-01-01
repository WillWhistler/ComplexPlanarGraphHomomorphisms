module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidenceQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDressedEdge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicFixedDegreeClassification
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge

/-!
# Hard nonaffine diagonal with even copies and parity

Double the strands of a fixed-degree Guo–Williams hard instance and
replace each right row by the actual dressed parity edge. The two
strands agree through the left copies. The fixed-palette substitution
pays the scale of the diagonal three times per right occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact CaiFuDoubledIncidence

noncomputable section

def fourSignature {K : Type} (table : (Fin 4 → Fin 2) → K) :
    Statement.Signature K 2 := ⟨4, table⟩

def doubledLabelTable (P : Presentation 2) (degree : ℕ)
    (table : (Fin 4 → Fin 2) → P.K)
    (label : Fin P.palette.left.length)
    (copy : P.palette.left.get label = caiFuCopySignature (2 * degree)) :
    PaletteLabelTable (doubledBinaryPalette degree table)
      (P.extend [] [fourSignature table]).palette where
  leftImages := [label.val]
  rightImages := [P.palette.right.length]
  leftCorrect := by
    intro index
    have bound : index.val < 1 := index.isLt
    have zero : index = ⟨0, Nat.zero_lt_succ 0⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound))
    subst index
    refine ⟨by simp [numericImage, Presentation.extend, Palette.extend], ?_⟩
    simpa [numericImage, Presentation.extend, Palette.extend, doubledBinaryPalette,
      List.get_eq_getElem] using copy
  rightCorrect := by
    intro index
    have bound : index.val < 1 := index.isLt
    have zero : index = ⟨0, Nat.zero_lt_succ 0⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound))
    subst index
    refine ⟨by simp [numericImage, Presentation.extend, Palette.extend], ?_⟩
    simp [numericImage, Presentation.extend, Palette.extend, doubledBinaryPalette,
      List.get_eq_getElem, List.getElem_append_right, fourSignature]

def doubledToAdjoinedQuery (P : Presentation 2) (degree : ℕ)
    (table : (Fin 2 → Fin 2) → P.K) (doubled : (Fin 4 → Fin 2) → P.K)
    (relation : ∀ u v : Fin 2, doubled ![u,u,v,v] = table ![u,v])
    (label : Fin P.palette.left.length)
    (copy : P.palette.left.get label = caiFuCopySignature (2 * degree)) :
    StructuredFiniteQuery
      (planeInputBitEncoding (binaryPresentation P degree table))
      (planeInputBitEncoding (P.extend [] [fourSignature doubled]))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (binaryPresentation P degree table))
      (planarHolantTarget (P.extend [] [fourSignature doubled])) := by
  let mid := doubledBinaryPresentation P degree doubled
  let target := P.extend [] [fourSignature doubled]
  let images := doubledLabelTable P degree doubled label copy
  let write := doubledPlaneInputProgram P degree table doubled
  let relabel := paletteLabelOfficialProgram mid target.palette images
  refine (show ProgramRecovery _ _ _ _ _ _ from {
    transformProgram := relabel.comp write
    recoverProgram := projectSecond (planeInputBitEncoding (binaryPresentation P degree table))
      (valueBitEncoding P)
    correct := ?_ }).toStructuredFiniteQuery 0
  intro input
  change holant target.palette (images.mapPlaneInput mid target.palette (write.run input)).val =
    planarHolantTarget (binaryPresentation P degree table) input
  exact (images.mapPlaneInput_value mid target.palette (write.run input)).trans
    ((congrArg (planarHolantTarget mid)
      (doubledPlaneInputProgram_run P degree table doubled input)).trans
      (doubledPlaneInput_value P degree table doubled relation input))

/-- The complete paid one-query reduction through a four-port actual
boundary with the prescribed table on the two repeated bits. -/
def caiFuDoubledFixedBinaryStructuredFiniteQuery (P : Presentation 2)
    (M : Matrix (Fin 2) (Fin 2) P.K) (degree : ℕ)
    (label : Fin P.palette.left.length)
    (copy : P.palette.left.get label = caiFuCopySignature (2 * degree))
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (scale : P.K) (nonzero : scale ≠ 0)
    (hvalue : ∀ u v : Fin 2, actual.sourceValue ![u,u,v,v] = scale * M u v) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (caiFuGWBinarySinglePresentation P M) degree)
      (planeInputBitEncoding P) (valueBitEncoding P) (valueBitEncoding P)
      (fun input => planarHolantTarget
        (caiFuBoundedCopyPresentation (caiFuGWBinarySinglePresentation P M) 4) input.val.val)
      (planarHolantTarget P) := by
  let table (ports : Fin 2 → Fin 2) := M (ports 0) (ports 1)
  let doubled (ports : Fin 4 → Fin 2) := actual.sourceValue ports / scale
  have relation (u v : Fin 2) : doubled ![u,u,v,v] = table ![u,v] := by
    change actual.sourceValue ![u,u,v,v] / scale = M u v
    rw [hvalue]
    field_simp
  have correction (ports : Fin 4 → Fin 2) :
      actual.sourceValue ports = scale * (fourSignature doubled).table ports := by
    change actual.sourceValue ports = scale * (actual.sourceValue ports / scale)
    field_simp
  let singleton := P.withPalette ⟨[caiFuCopySignature degree], []⟩
  let fromSource := guoWilliamsFixedBinaryToAdjoinedFiniteQuery
    singleton M ⟨0, Nat.zero_lt_succ 0⟩ degree rfl
  let double := doubledToAdjoinedQuery P degree table doubled relation label copy
  let substitute := caiFuRightSignatureStructuredFiniteQuery P (fourSignature doubled)
    actual scale nonzero correction
  exact substitute.comp (double.comp fromSource)

end

end SymPlGH.Bridge
