module

public import SymPlGH.Even.Direct.ProbeHypsMapSig
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL

/-!
# The turn coordinates of the mapped word nodes are the reader slots of their expansions with mirrors

Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of Lemma 14.24.

Over the expansion of a datum with unread rail caps (`datumExpansionAt`), the turn coordinates of a word node are the
reader slots of its expansion (`turnCoords_eq_readSlots`, the letter cups reading no slot). A word node of the datum
with mirrors is the map of a word node (`exists_mapSig_of_isWordNode`), whose expansion over the table with mirrors is
the mapped expansion (`expandVars_mirrorTable_mapSig`) with the same reader slots (`Expr.readSlots_mapSig`). So the turn
coordinates read on the mapped word nodes are the reader slots of their expansions over the table with mirrors
(`pushSig_turnCoords_eq_readSlots`); at the route these are the word coordinates of the island cores
(`RouteIslandC.routeWP_mirror_readSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Expansion

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)

/-- **The turn coordinates read on the mapped word nodes are the reader slots of the expansions over the table with
mirrors** (Lemmas 14.24, 14.34, 14.36 and 14.37). -/
theorem pushSig_turnCoords_eq_readSlots (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a)) :
    ∀ c : CExpr R.withMirrors.signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr R.withMirrors.signature u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws c =
          some (E, ps) →
          pushSig R.embedIdx (turnCoords (datumExpansionAt lo hdual rail table) (letterCupOf lo hdual) ws) c =
            readSlots E.2.2 := by
  intro c hc E ps h
  obtain ⟨c₀, rfl, hc₀⟩ := exists_mapSig_of_isWordNode R.embedIdx hc
  have h₁ := (expandVars_mirrorTable_mapSig lo hdual hd rail table ws c₀).symm.trans h
  obtain ⟨⟨E₀, ps₀⟩, h₀, hE⟩ := Option.map_eq_some_iff.mp h₁
  simp only [mapRes] at hE
  obtain ⟨rfl, rfl⟩ := hE
  rw [pushSig_mapSig R.embedIdx (embedIdx_injective R),
    turnCoords_eq_readSlots (X := datumExpansionAt lo hdual rail table) (letterCup := letterCupOf lo hdual)
      (ws := ws) (fun _ => rfl) (readSlots_letterCupOf lo hdual) c₀ hc₀ h₀]
  exact (SymPlGH.Evaluation.Odd.Record.Expr.readSlots_mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
    E₀.2.2).symm

end Expansion

namespace RouteIslandC

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e' names dimOf} {TD : EvenDatumCore K' e' (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C TD f conj s laws B M rail table TR NT states) (railT : Letter → Bool)

/-- **The word coordinates of the island cores read on the mapped word nodes are the reader slots of their expansions
over the kept table with mirrors** (Lemmas 14.24, 14.34, 14.36 and 14.37). -/
theorem routeWP_mirror_readSlots (P₀ : DecoProgram)
    (hd : ∀ a, C.lo (dualLetter a) = (C.datum f conj).withMirrors.dual (C.lo a)) :
    ∀ c : CExpr (routeSignatureM C f conj), IsWordNode c →
      ∀ {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo hd railT
          (mirrorTable (R := C.datum f conj) C.lo D.keptTable)) (eraseDecorated P₀) c = some (E, ps) →
          pushSig (C.datum f conj).embedIdx (D.routeWP railT P₀) c = readSlots E.2.2 :=
  fun c hc _ _ h => pushSig_turnCoords_eq_readSlots (R := C.datum f conj) C.lo
    (C.lo_dual_datum (f := f) (conj := conj)) railT D.keptTable (eraseDecorated P₀) hd c hc h

end RouteIslandC

end SymPlGH.Record.Direct
