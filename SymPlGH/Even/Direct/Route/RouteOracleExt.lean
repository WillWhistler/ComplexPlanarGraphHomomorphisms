module

public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOracle
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns

/-!
# The oracle of the base of the route

Lemma 14.37, at the typed datum (Section 13 and Lemma 14.37). Over
the expansion of a table of the route the typed oracle table at the left lifts and the leaf flags holds the typed
oracle at the lifts of the turn coordinates at the offsets of the word nodes of an expression
(`otAt_tdOTabMix_routeExpansion`). Extended above them by the typed terms of the table (`oracleExt`), this oracle is
held by the table at every offset (`otAt_routeOracleExt`), has no repeated reference (`noDupRef_routeOracleExt`), fits
the expression when the kinds fit at its word nodes (`oracleFits_routeOracleExt`, from `oracleFits_route`) and reads
the turn tuples of the typed oracle at every subterm (`oracleTurnsK_routeOracleExt`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## A condition true at every word node -/

section Trivial

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The true condition holds at every word node.** -/
theorem wordNodesFit_true : ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
    WordNodesFit T X ws (fun _ _ _ => True) ρ c off
  | ρ, .comp f g, off => ⟨wordNodesFit_true ρ f off, wordNodesFit_true ρ g _⟩
  | ρ, .tensor f g, off => ⟨wordNodesFit_true _ f off, wordNodesFit_true ρ g _⟩
  | _, .table _ _ _, _ => trivial
  | _, .identity _, _ => trivial
  | _, .cup _, _ => trivial
  | _, .cap _, _ => trivial
  | _, .occ _, _ => trivial
  | _, .read _, _ => trivial
  | _, .select _, _ => trivial

end Trivial

/-! ## Over the expansion of a table of the route -/

section Expansion

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature)

/-- **The oracle of the base of the route** at an expression: the typed oracle at the lifts of the turn coordinates
at the offsets of its word nodes (`tdOracleL`), the typed term of the oracle table above them (`oracleExt`). -/
def routeOracleExt : ℕ → DecoSel RT RT.Perms :=
  oracleExt TL (𝒳).letterOf hreaders₀ P
    (tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
      (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c))
    (nWord c) (turns.map fun p => (p.1, p.2.map val)) (wordLeftOffsets TL 𝒳 ws c) (wordLeafFlags isLeaf c)

/-- **The oracle of the base of the route is the typed oracle at the offsets of the word nodes.** -/
theorem routeOracleExt_of_lt {off : ℕ} (h : off < nWord c) :
    routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off =
      tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
        (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) off :=
  oracleExt_of_lt _ _ _ _ h

/-- **The oracle of the base of the route has no repeated reference**: it consists of typed terms. -/
theorem noDupRef_routeOracleExt (off : ℕ) :
    NoDupRef (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off) :=
  noDupRef_oracleExt _ _ _ (fun _ _ => noDupRef_typedSelL TL _ hreaders₀ P _ _) off

/-- **The oracle table of the route holds the oracle of the base at every offset** (Section 13 and Lemma 14.37; the
fact `hturns` of the readings of the island cores): at the offsets of the word nodes the typed oracle at the lifts of
the turn coordinates (`otAt_tdOTabMix_routeExpansion`, under its hypotheses), above them the typed terms of the table
(`otAt_tdOTabMix_mixSel`). -/
theorem otAt_routeOracleExt (stripL : ℕ → Bool) (hleaf : ∀ l, isLeaf l = true → stripL l = false)
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (htab : ∀ l u v e, table l u v = some e →
      (isLeaf l = false → ReadsInRunAt TL e) ∧ (isLeaf l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 ws c = some (E, ps))
    (hlet : WordNodesFit TL 𝒳 ws (fun _ J off => NodeLetterFit 𝒳 ws (turnCoords 𝒳 𝒸 ws) turns P J off) 1 c 0)
    (hone : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = false →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0) (off : ℕ) :
    EvenProg.otAt (tdOTabMix TL (𝒳).letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val))
        (wordLeftOffsets TL 𝒳 ws c) (wordLeafFlags isLeaf c)) off =
      (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off).tokens :=
  otAt_oracleExt (otAt_tdOTabMix_routeExpansion C f conj rail table TL isLeaf stripL hleaf hmate htab hreaders₀ ws P
    turns val c hE hlet hone) off

variable {tl : Letter → G → Letter} {loT : Letter → Fin RT.letters}

/-- **The oracle of the base of the route fits the expression** (Section 13 and Lemma 14.37; the fact
`hfitO` of the readings of the island cores): the value of every word node has as many letters as the node has turn
coordinates when the kinds fit at every word node (`oracleFits_route`), the oracle of the base being the typed oracle
at the offsets of the word nodes. -/
theorem oracleFits_routeOracleExt (D : DecoReading RT) {E : Σ u v, OExpr (C.datum f conj).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars 𝒳 ws c = some (E, ps))
    (hfit : KindsFitC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) tl loT hreaders₀ turns P 1 c 0) :
    OracleFits (turnCoords 𝒳 𝒸 ws) (decoAlg (typedDecoProgram TL (𝒳).letterOf tl P) D)
      (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c) (fun _ _ => True) c 0 :=
  oracleFits_congr c 0 (fun k _ hk => (routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws P turns val isLeaf c
      (by omega)).symm)
    (oracleFits_route TL 𝒳 ws hreaders₀ (turnCoords 𝒳 𝒸 ws) turns P D val (fun _ _ => True) c hE hfit
      (wordNodesFit_true TL 𝒳 ws 1 c 0))

end Expansion

end SymPlGH.Record.Direct
