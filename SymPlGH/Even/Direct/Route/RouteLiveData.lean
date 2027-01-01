module

public import SymPlGH.Even.Direct.Route.RouteLiveRoute
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteEnvParts
public import SymPlGH.Even.Direct.Route.RouteMergedReads

/-!
# The reference data of the merged oracle of the route carry labels of live letters

Lemmas 14.36 and 14.37 (Section 14).

Every reference datum of the turn slots of a typed oracle carries the label of a decorated letter read by the value of
its key (`exists_key_expandM_of_inl_mem_turnDataL`), and the decorated letters read by a value do not depend on its
members (`expandM_map`), nor on a program placed before the nodes it reads (`expandM_append_shiftRefs`). At the
route the merged table of the turn slots (`routeMerged`) reads, at a key with a rail, the letters of the stretches of
its pieces (`expandM_mergeKey_rail`): a block on the rails a letter of the node of its piece, a block off the rails a
letter of the node of a reference among the parts of the compact value (`mem_pieceReads`,
`mem_expandM_of_ref_mem_partsOf`), and at a key without a rail the letters of the compact value of the positions
with sharing, placed after the compressed program. So when the stretches of the moved pieces read live letters, the
compact values read letters with the labels of the letters of the values of the instrumented elimination of the
decorated replay, and those read live letters (`routeDecoFinalW_live`), every reference datum carries the label of a
live letter (`routeLiveData`), the hypothesis `hlive` of `routeStartFacts_live`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The decorated letters read by a value -/

section Expand

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The members of a value do not change the decorated letters it reads.** -/
theorem expandM_map {G G' : Type} (P : DecoProgram) (f : G → G') :
    ∀ σ : DecoSel R G, expandM P (σ.map f) = (expandM P σ).map fun x => (x.1, f x.2)
  | .lit _ => rfl
  | .ref j x b => by simp [DecoSel.map, expandM, List.map_map, Function.comp_def]
  | .cat x y => by simp [DecoSel.map, expandM, expandM_map P f x, expandM_map P f y]
  | .dupRef _ _ _ _ => rfl

/-- **A value placed after a program reads the decorated letters it reads in its own program.** -/
theorem expandM_append_shiftRefs {G : Type} (P E : DecoProgram) :
    ∀ σ : DecoSel R G, expandM (P ++ E.shiftRefs P.length) (σ.shiftRefs P.length) = expandM E σ
  | .lit _ => rfl
  | .ref _ _ _ => by simp only [DecoSel.shiftRefs, expandM, decoWordAt_append_shiftRefs]
  | .cat x y => by
      simp only [DecoSel.shiftRefs, expandM, expandM_append_shiftRefs P E x, expandM_append_shiftRefs P E y]
  | .dupRef _ _ _ _ => rfl

/-- **A value reading letters with labels in a set reads decorated letters with labels in the set.** -/
theorem cov_expandM_of_refsLabelled {G : Type} {P : DecoProgram} {Cov : ℕ × ℕ → Prop} :
    ∀ σ : DecoSel R G, RefsLabelled P Cov σ → ∀ x ∈ expandM P σ, Cov x.1.2.1
  | .lit _, _, x, hx => absurd hx List.not_mem_nil
  | .ref j g b, h, x, hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact h u hu
  | .cat x y, h, z, hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact cov_expandM_of_refsLabelled x h.1 z hz
      · exact cov_expandM_of_refsLabelled y h.2 z hz
  | .dupRef _ _ _ _, _, x, hx => absurd hx List.not_mem_nil

end Expand

/-! ## The merged table of the route -/

section Merged

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The decorated letters read by the merged table of the route at a key** (Lemmas 14.36 and 14.37): at a key
with a rail, letters of the nodes of its moved pieces, or, at its blocks off the rails, letters read by the compact
value of the positions with sharing; at a key without a rail, letters read by that compact value in the standalone
nodes. -/
theorem expandM_routeMerged (S : SharedPositions R) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R))) (hbase : S.words[0]? = some .one) (off : ℕ) {x : DecoLetter × ℕ}
    (hx : x ∈ expandM (compactProg S Pc)
      ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit []))) :
    (∃ w b s e y, (.inr (w, b, s, e, y) : KeyPiece R) ∈ ((moveOrigins tab origs).lookup off).getD [] ∧
      ∃ u ∈ decoWordAt (compactProg S Pc) w b, u.2.1 = x.1.2.1) ∨
    ∃ τ, S.turns.lookup off = some τ ∧ ∃ z ∈ expandM S.extra τ, z.1.2.1 = x.1.2.1 := by
  rw [routeMerged_turns] at hx
  have hm := lookup_mergeTurnsW (compactProg S Pc) S.words (fun _ => (1 : Unit)) hbase rail
    (compactTurns S Pc.length) (moveOrigins tab origs) (extendsW_refl _) (extendsW_refl _) off
  rw [lookup_map_sel] at hm
  -- the decorated letters of the stored value are those of the merged value
  have hx' : (x.1, (1 : Unit)) ∈ expandM (compactProg S Pc) (mergedOracle (compactProg S Pc)
      (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S Pc.length)
      (fun o => ((moveOrigins tab origs).lookup o).getD []) off) := by
    rw [← hm]
    revert hx
    cases (mergeTurnsW (compactProg S Pc) S.words rail (compactTurns S Pc.length) (moveOrigins tab origs)
        (mergeKeys (compactTurns S Pc.length) (moveOrigins tab origs)) S.words).1.lookup off with
    | none =>
        intro hx
        simp [expandM] at hx
    | some σ =>
        intro hx
        simp only [Option.map_some, Option.getD_some, expandM_map]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hright : ∀ z ∈ expandM (compactProg S Pc) (((compactTurns S Pc.length).lookup off).getD (.lit [])),
      ∃ τ, S.turns.lookup off = some τ ∧ ∃ z' ∈ expandM S.extra τ, z'.1.2.1 = z.1.2.1 := by
    intro z hz
    rw [lookup_compactTurns] at hz
    cases hτ : S.turns.lookup off with
    | none =>
        rw [hτ] at hz
        exact absurd hz List.not_mem_nil
    | some τ =>
        rw [hτ, Option.map_some, Option.getD_some, compactProg, expandM_append_shiftRefs] at hz
        exact ⟨τ, rfl, z, hz, rfl⟩
  simp only [mergedOracle, mergeKey] at hx'
  split_ifs at hx' with hr
  · have hv := expandM_mergeKey_rail (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail
      (((compactTurns S Pc.length).lookup off).getD (.lit [])) (((moveOrigins tab origs).lookup off).getD []) hr
    have hmem : letterValue (groupWordValue S.words fun _ => (1 : Unit)) (x.1, (1 : Unit)) ∈
        (((moveOrigins tab origs).lookup off).getD []).flatMap
          (pieceReads (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail
            (((compactTurns S Pc.length).lookup off).getD (.lit []))) := by
      rw [← hv]
      unfold mergeKey
      rw [ite_eq_left hr]
      exact List.mem_map.mpr ⟨_, hx', rfl⟩
    obtain ⟨q, hq, hqr⟩ := List.mem_flatMap.mp hmem
    rcases q with s' | ⟨w, b, s, e, y⟩
    · exact absurd hqr List.not_mem_nil
    · rcases mem_pieceReads (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail _ hqr with
        ⟨u, hu, huv⟩ | ⟨j, m, b', hj, u, hu, huv⟩
      · refine Or.inl ⟨w, b, s, e, y, hq, u, hu, ?_⟩
        have h1 := congrArg (fun v => v.1.2) huv
        simpa [letterValue, DecoLetter.erase] using h1
      · obtain ⟨τ, hτ, z', hz', hzl⟩ := hright (u, m) (mem_expandM_of_ref_mem_partsOf (compactProg S Pc) _ hj hu)
        refine Or.inr ⟨τ, hτ, z', hz', hzl.trans ?_⟩
        have h1 := congrArg (fun v => v.1.2) huv
        simpa [letterValue, DecoLetter.erase] using h1
  · right
    rw [expandM_map] at hx'
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx'
    obtain ⟨τ, hτ, z', hz', hzl⟩ := hright z hz
    refine ⟨τ, hτ, z', hz', hzl.trans ?_⟩
    have h1 := congrArg (fun v => v.1.2.1) hzx
    simpa using h1

end Merged

end SymPlGH.Record.Direct
