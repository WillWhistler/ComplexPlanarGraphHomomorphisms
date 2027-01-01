module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedNumericWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import PlanarHom.GraphComponentMachines
public import PlanarHom.LocalListRecode

/-!
# Costed two-sorted component extraction

The public block graph is written with one intrinsic shore record per
vertex. The checked component machine retains and canonicalizes those
records. Each output is a connected typed planar component, and its exact
evaluations multiply to the public block value.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Complexity.Structured

noncomputable section

/-- The marked mixed codes of the components of a plane input, with canonical domains. -/
def markedComponentCodes (input : PlaneInput) : List MixedCode :=
  (PlanarHom.GraphComponentCode.components
    input.markedMixedCode).map canonicalDomains

/-- Every marked component code is a connected typed graph. -/
theorem markedComponentCodes_promises
    (input : PlaneInput) :
    ∀ code ∈ markedComponentCodes input,
      connectedTypedGraph code := by
  intro code hcode
  obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hcode
  exact input.markedMixed_components_promises raw hraw

/-- The public two-sorted block value is the exact product of its
intrinsically shore-tagged connected component values. -/
theorem bareValue_eq_markedComponentProduct
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    bareValue P input =
      ((markedComponentCodes input).map
        (MixedCode.totalEvaluation
          (fun _ : Fin 1 =>
            P.symmetricBlockPresentation.interaction.table)
          (PlanarHom.PrescribedDomains.extendedUnaries
            (fun u : Fin 0 => Fin.elim0 u)
            (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
              (colourSide (leftColours := leftColours)
                (rightColours := rightColours))))
          (fun _ => (1 : P.field.K)))).prod := by
  rw [← markedMixedValue_eq_bareValue P input]
  simpa only [markedComponentCodes, List.map_map,
    Function.comp_def] using
      markedMixedValue_eq_componentProduct P input

/-- The public bitized word physically writes the ordered list of
connected tagged mixed codes in polynomial time. -/
def markedComponentCodesProgram :
    Program PlaneInput (List MixedCode)
      publicInputBits
      (SymPlGH.listBitEncoding
        MixedCode.encoding.toFinEncoding) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneInput
      (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit PlaneInput.public_to_markedMixed_polytime
  change FP (BitEncoding.ofLocal publicInputBits)
    MixedCode.encoding
    (PlaneInput.markedMixedCode ∘ id) at hraw
  have hcomponents : FP (BitEncoding.ofLocal publicInputBits)
      MixedCode.encoding.list
      (fun input : PlaneInput =>
        PlanarHom.GraphComponentCode.components
          input.markedMixedCode) := by
    exact hraw.comp PlanarHom.GraphComponentMachines.fp_components
  have hcanonical : FP (BitEncoding.ofLocal publicInputBits)
      MixedCode.encoding.list
      markedComponentCodes := by
    exact (hcomponents.comp
      (PlanarHom.ListMapMachines.fp_map
        MixedCode.encoding MixedCode.encoding
        canonicalDomains fp_canonicalDomains)).congr
          (by intro input; rfl)
  have hlocal := hcanonical.comp
    (PlanarHom.LocalListRecode.fp_recode MixedCode.encoding)
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      publicInputBits
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding)
      markedComponentCodes := by
    change SymPlGH.Complexity.PolytimeComputable
      publicInputBits
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding)
      (markedComponentCodes ∘ id) at hlocal
    exact hlocal
  exact Program.ofPolytime _ _ markedComponentCodes hpoly

/-- Running `markedComponentCodesProgram` on `input` returns `markedComponentCodes input`. -/
@[simp] theorem markedComponentCodesProgram_run
    (input : PlaneInput) :
    markedComponentCodesProgram.run input =
      markedComponentCodes input := rfl

end
end SymPlGH.TwoSorted
