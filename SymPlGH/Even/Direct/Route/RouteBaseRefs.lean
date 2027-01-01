module

public import SymPlGH.Even.Direct.Route.RouteBaseOracles
public import SymPlGH.Even.Direct.Route.RouteMergedBuild
public import SymPlGH.Even.Direct.Route.RouteHandleRefs
public import SymPlGH.Even.Direct.Route.RouteOracleRefs
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteEnvTables

/-!
# The nodes read by the oracle of the base of the walks of the route

For Lemmas 14.34 and 14.37, at the typed datum of Lemma 14.24.

The merged table of an entry, its values read at the values of its group words, is the merged oracle at every key
(`lookup_mergeTurnsW`), whose values read only the nodes of the program and the nodes below the nodes of the slices of
the runs (`refsIn_mergedOracle_build`); the members do not change the nodes read, so the merged table reads only those
nodes (`refsIn_routeMerged`), and so does its split by the kinds of the keys (`refsIn_normTurns`). Hence the oracle of
the base of a walk of the route at the split merged table reads only the empty node and typed copies of those nodes
(`refsIn_routeBaseOr_merged`): the premise `hOr` of the nodes read by the terms of the word nodes, at every offset.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

section Merged

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The merged table of an entry reads only the nodes read by the merged values of the route**
(Lemmas 14.34 and 14.37), when
the stretches of the rail keys lie in the program. -/
theorem refsIn_routeMerged (cr : CutGraph.CutReads R₀) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R₀)))
    (hw : ∀ off, (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg cr.build Pc) rail) =
        true → ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ ((moveOrigins tab origs).lookup off).getD [] →
          w < Pc.length) (off : ℕ) :
    RefsIn (ReadNode cr Pc)
      (((routeMerged cr.build Pc tab rail cr.build.turns origs).1.lookup off).getD (.lit [])) := by
  have hL := lookup_mergeTurnsW (compactProg cr.build Pc) cr.build.words (G := Unit) (fun _ => 1)
    (build_words_zero cr) rail (cr.build.turns.map fun t => (t.1, t.2.shiftRefs Pc.length))
    (moveOrigins tab origs) (extendsW_refl _) (extendsW_refl _) off
  have h := refsIn_mergedOracle_build cr Pc (groupWordValue cr.build.words fun _ => (1 : Unit)) rail
    (fun o => ((moveOrigins tab origs).lookup o).getD []) off (hw off)
  have e : compactTurns cr.build Pc.length = cr.build.turns.map fun t => (t.1, t.2.shiftRefs Pc.length) := rfl
  rw [e, ← hL, lookup_map_snd] at h
  unfold routeMerged
  cases hl : List.lookup off (mergeTurnsW (compactProg cr.build Pc) cr.build.words rail
      (cr.build.turns.map fun t => (t.1, t.2.shiftRefs Pc.length)) (moveOrigins tab origs)
      (mergeKeys (cr.build.turns.map fun t => (t.1, t.2.shiftRefs Pc.length)) (moveOrigins tab origs))
      cr.build.words).1 with
  | none => trivial
  | some σ =>
      rw [hl] at h
      exact (refsIn_map_iff _ _ σ).mp h

end Merged

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
set_option hygiene false in
/-- The expansion of the route at its table side. -/
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
  (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "HRX" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)

/-- **The oracle of the base of a walk of the route at the split merged table reads only the empty node and typed
copies of the nodes read by the merged values** (Lemmas 14.34 and 14.37; the premise `hOr` of `routeTerm_refsE_td`
at every offset), when the stretches of the rail keys lie in the program. -/
theorem refsIn_routeBaseOr_merged (cr : CutGraph.CutReads (routeRd X)) (Pc : DecoProgram) (tab : List (ℕ × ℕ))
    (origs : List (ℕ × List (KeyPiece (routeRd X))))
    (hw : ∀ off, (((moveOrigins tab origs).lookup off).getD []).any
        (pieceHasRail (compactProg cr.build Pc) (routeRail X)) = true → ∀ w b s e p,
          (.inr (w, b, s, e, p) : KeyPiece (routeRd X)) ∈ ((moveOrigins tab origs).lookup off).getD [] →
            w < Pc.length)
    (len : ℕ → ℕ) (kinds : List ℕ) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (Wo : List GroupWordNode)
    (leafFlag : ℕ → Bool) (Y : List (Fin (textLabelCount (routeTDatum X)))) (off : ℕ) :
    RefsIn (fun j => j = 0 ∨ TypedNodeIn (Equiv.Perm (ClassVariant D DL DR C)) (ReadNode cr Pc) j)
      (routeBaseOr X (compactProg cr.build Pc) c
        (normTurns len kinds (routeMerged cr.build Pc tab (routeRail X) cr.build.turns origs).1) Wo leafFlag Y off) :=
  refsIn_routeOracleExt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun o => refsIn_normTurns _ len kinds _
    (fun o' => refsIn_routeMerged cr Pc tab (routeRail X) origs hw o') o) off

end Route

end SymPlGH.Record.Direct
