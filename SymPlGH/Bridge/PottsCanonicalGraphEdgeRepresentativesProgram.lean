module

public import SymPlGH.Bridge.PottsSourceOrderedAttachmentProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid undirected edge representatives

The public pairing table contains two darts per graph edge. This
machine enumerates that table physically, retains precisely the
indices smaller than their partners, and prints the retained dart
numbers in source order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsCanonicalGraphEdgeRepresentativesProgram := natBitEncoding
abbrev NL_pottsCanonicalGraphEdgeRepresentativesProgram := listBitEncoding N_pottsCanonicalGraphEdgeRepresentativesProgram
abbrev NN_pottsCanonicalGraphEdgeRepresentativesProgram := prodBitEncoding N_pottsCanonicalGraphEdgeRepresentativesProgram N_pottsCanonicalGraphEdgeRepresentativesProgram

/-- The selected smaller dart of each paired public graph edge, in
increasing dart order. The program is total on arbitrary source words. -/
noncomputable def pottsCanonicalEdgeDartsProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsCanonicalGraphEdgeRepresentativesProgram := by
  let pairing : Program _ _ pottsInputBitEncoding NL_pottsCanonicalGraphEdgeRepresentativesProgram :=
    (projectSecond NL_pottsCanonicalGraphEdgeRepresentativesProgram NL_pottsCanonicalGraphEdgeRepresentativesProgram).comp pottsBitizedSourceTablesProgram
  let indexed : Program _ _ pottsInputBitEncoding
      (listBitEncoding NN_pottsCanonicalGraphEdgeRepresentativesProgram) :=
    (enumerateFramedList N_pottsCanonicalGraphEdgeRepresentativesProgram).comp pairing
  let selected : Program _ _ pottsInputBitEncoding
      (listBitEncoding NN_pottsCanonicalGraphEdgeRepresentativesProgram) :=
    (filterFramedList lessThan).comp indexed
  exact (mapFramedList (projectFirst N_pottsCanonicalGraphEdgeRepresentativesProgram N_pottsCanonicalGraphEdgeRepresentativesProgram)).comp selected

/-- The edge darts program lists one representative dart per edge. -/
theorem pottsCanonicalEdgeDartsProgram_run
    (input : PlanarPottsInput) :
    pottsCanonicalEdgeDartsProgram.run input =
      (((List.ofFn (fun dart : Fin input.val.dartCount =>
          (input.val.pairing dart).val)).mapIdx
            fun dart partner => (dart, partner)).filter
              (fun row : ℕ × ℕ => decide (row.1 < row.2))).map Prod.fst := by
  have hless : lessThan.run =
      (fun row : ℕ × ℕ => decide (row.1 < row.2)) := by
    funext ⟨first, second⟩
    exact lessThan_run first second
  have hfirst : (projectFirst N_pottsCanonicalGraphEdgeRepresentativesProgram N_pottsCanonicalGraphEdgeRepresentativesProgram).run =
      (Prod.fst : ℕ × ℕ → ℕ) := by
    funext row
    rfl
  simp [pottsCanonicalEdgeDartsProgram,
    Potts.numericPottsTables, hless, hfirst]

/-- The printed row is the canonical finite-map smaller-dart list,
after erasing the dependent bounds on its entries. -/
theorem pottsCanonicalEdgeDartsProgram_correct
    (input : PlanarPottsInput) :
    pottsCanonicalEdgeDartsProgram.run input =
      ((List.finRange input.val.dartCount).filter
        (fun dart => decide (dart < input.val.pairing dart))).map
          Fin.val := by
  rw [pottsCanonicalEdgeDartsProgram_run]
  have hindexed :
      ((List.ofFn (fun dart : Fin input.val.dartCount =>
          (input.val.pairing dart).val)).mapIdx
            fun dart partner => (dart, partner)) =
        List.ofFn (fun dart : Fin input.val.dartCount =>
          (dart.val, (input.val.pairing dart).val)) := by
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed, List.ofFn_eq_map]
  induction List.finRange input.val.dartCount with
  | nil => rfl
  | cons dart rest ih =>
      by_cases h : dart < input.val.pairing dart
      · simp [List.filter, h, ih]
      · simp [List.filter, h, ih]

end SymPlGH.Bridge
