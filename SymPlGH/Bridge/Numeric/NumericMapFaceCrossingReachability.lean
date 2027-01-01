module

public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingRowsProgram
public import SymPlGH.Bridge.Numeric.NumericDirectedReachabilityCorrect

/-!
# Reachability in the printed numeric face-crossing graph

The costed crossing-row printer includes both orientations of every
physical edge. Connectedness of the map therefore gives a directed
path between any two canonical face identifiers in the printed graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

theorem numericMapFaceCrossingRowsProgram_symmetric
    (code : MapCode) (hwell : code.WellFormed)
    (first second : ℕ)
    (hstep : NumericDirectedStep
      (numericMapFaceCrossingRowsProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing)) first second) :
    NumericDirectedStep
      (numericMapFaceCrossingRowsProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing)) second first := by
  change (first, second) ∈
    numericMapFaceCrossingRowsProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing) at hstep
  rw [numericMapFaceCrossingRowsProgram_mapCode code hwell] at hstep
  obtain ⟨dart, hpair⟩ := List.mem_ofFn.mp hstep
  have hreverse : NumericFaceCrossing code hwell
      (numericFaceAfter code hwell dart)
      (numericFaceBefore code hwell dart) :=
    numericFaceCrossing_symmetric code hwell ⟨dart, rfl, rfl⟩
  have hprinted :=
    (numericMapFaceCrossingRowsProgram_mem_iff code hwell
      (numericFaceAfter code hwell dart)
      (numericFaceBefore code hwell dart)).mpr hreverse
  have hfirst : (numericFaceBefore code hwell dart).val.val = first :=
    congrArg Prod.fst hpair
  have hsecond : (numericFaceAfter code hwell dart).val.val = second :=
    congrArg Prod.snd hpair
  change (second, first) ∈
    numericMapFaceCrossingRowsProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing)
  rw [hsecond, hfirst] at hprinted
  exact hprinted

/-- Every pair of original faces is connected in the printed numeric
crossing graph when the original map is connected. -/
theorem numericMapFaceCrossingRowsProgram_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (first second : NumericFace code) :
    Relation.ReflTransGen
      (NumericDirectedStep
        (numericMapFaceCrossingRowsProgram.run
          (numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing)))
      first.val.val second.val.val := by
  let relation := NumericDirectedStep
    (numericMapFaceCrossingRowsProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing))
  have hsymm : ∀ a b, relation a b → relation b a := by
    intro a b hstep
    exact numericMapFaceCrossingRowsProgram_symmetric
      code hwell a b hstep
  have hpath := numericFaceCrossing_connected
    code hwell hconnected first second
  induction hpath with
  | rel a b hcross =>
      exact Relation.ReflTransGen.single
        ((numericMapFaceCrossingRowsProgram_mem_iff
          code hwell a b).mpr hcross)
  | refl => exact Relation.ReflTransGen.refl
  | symm a b _ ih =>
      exact (Relation.ReflTransGen.mono
        (p := relation) (fun x y h => hsymm y x h))
        _ _ (Relation.ReflTransGen.swap _ _ ih)
  | trans a b c _ _ hab hbc =>
      exact Relation.ReflTransGen.trans hab hbc

end SymPlGH.Bridge
