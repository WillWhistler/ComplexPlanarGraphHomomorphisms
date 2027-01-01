module

public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Typed.TypedRouteSums

/-!
# The strands, the leaves, the turn coordinates and the lifts of the word nodes at the route

See Lemma 14.37, at the lifted letters of the route (Lemmas 13.19, 13.25 and 14.37).

At the lifted letters of the route (`routeTL`), whose dual letters permute by the inverse permutation (`routeTL_mate`):
* the letters of the two strands have the trivial permutation (`routeTL_strand`), the strands being numbered after the
  keys, and so do the rail letters (`routeTL_rail`);
* the island strips are no leaves (`routeStripL_leaf`, `routeLeaf_stripL`): a label carries one core kind;
* the turn coordinates of a table node are the reader slots of its entry (`routeTurnCoords_table`,
  `routeTurnCoords_strips`);
* every entry of the table of the route reads one run from the left lift of its output, an enlarged leaf the lifts of
  a leaf on its target word (`routeTable_lifts`), so the lifts of the turn coordinates of every word node run along the
  letters of its value from the left lift of its output (`routeNodeLifts_atRoute`), when the turn coordinates carry
  the readers of the letters of the values and the values at the leaves have references of at most one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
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

set_option quotPrecheck false in
local notation "LOD" => loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option quotPrecheck false in
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-! ## The permutation laws of the lifted letters of the route -/

/-- **A dual letter has the inverse permutation at the lifted letters of the route**, read at the datum letters
(`routeTL_mate`). -/
theorem routeTL_mate_lo (y : Letter) : (routeTL X).σ (LOD (dualLetter y)) = ((routeTL X).σ (LOD y))⁻¹ :=
  routeTL_mate X y

/-- **The letters of the strands have the trivial permutation at the lifted letters of the route**
(Lemmas 13.19 and 13.25):
the strands are numbered after the keys of the table. -/
theorem routeTL_strand (sh o : Bool) : (routeTL X).σ (LOD ((routeTable X (routeTyping X)).L.strand sh, o)) = 1 :=
  routeStrand_σ X (routeTyping X) sh o

/-- **The rail letters have the trivial permutation at the lifted letters of the route** (Lemma 13.19). -/
theorem routeTL_rail (j : Fin (routeRd X).letters) (hj : RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j) :
    (routeTL X).σ j = 1 :=
  routeLifted_σ_isRail (routeRail_tablePerm X (routeTyping X)) j hj

/-! ## The strips are no leaves -/

/-- **An island strip of the route is no leaf** (Lemma 14.37): a label carries one core kind. -/
theorem routeStripL_leaf (l : ℕ) (h : routeStripL X l = true) : LeafR l = false := by
  obtain ⟨s, hs⟩ := routeStripL_sl X l h
  simp only [leafOfCore, hs]

/-- **A leaf of the route is no island strip** (Lemma 14.37). -/
theorem routeLeaf_stripL (l : ℕ) (h : LeafR l = true) : routeStripL X l = false := by
  cases hs : routeStripL X l
  · rfl
  · rw [routeStripL_leaf X l hs] at h
    exact absurd h (by decide)

/-! ## The turn coordinates of the tables -/

/-- **The turn coordinates of a table node of the route are the reader slots of its entry** (Lemma 14.37). -/
theorem routeTurnCoords_table (ws : WordProgram) {l : ℕ} {a b : ℕ × Bool}
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws (.table l a b) = some (E, ps)) :
    turnCoords (routeEx X) (routeLetterCup X) ws (.table l a b) = readSlots E.2.2 := by
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  exact turnCoords_table_of he

/-- **The turn coordinates of every strip table of the route are the reader slots of its entry** (Lemma 14.37): the
premise `hwp` of the lifts of the strip values, at the turn coordinates of the expansion of the route. -/
theorem routeTurnCoords_strips (ws : WordProgram) :
    ∀ l a b (E : Σ u v, OExpr (routeRd X).signature u v) ps,
      CExpr.expandVars (routeEx X) ws (.table l a b) = some (E, ps) → routeStripL X l = true →
        turnCoords (routeEx X) (routeLetterCup X) ws (.table l a b) = readSlots E.2.2 :=
  fun _ _ _ _ _ hE _ => routeTurnCoords_table X ws hE

/-! ## The lifts of the word nodes -/

/-- **Every entry of the table of the route reads one run from the left lift of its output, an enlarged leaf the lifts
of a leaf on its target word**, at the lifted letters of the route (Theorem 14.1 and Lemmas 14.34 and 14.37): the
route has no chart and no plain strip entry, and the rail letters, the letters of the strands and the dual letters
have the permutation laws. -/
theorem routeTable_lifts {l : ℕ} {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)}
    (he : (routeTableSide X).table l u v = some e) :
    (LeafR l = false → ReadsInRunAt (routeTL X) e) ∧ (LeafR l = true → ∃ Z, LeafReads (routeTL X) LOD e Z) :=
  routeSideTable_lifts (routeCouponsAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTL X) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (routeTL_rail X) (fun sh => routeTL_strand X sh true)
    (fun sh => routeTL_strand X sh false) (routeTL_mate_lo X) he

/-- **The lifts of the turn coordinates of every word node of an expression of the route run along the letters of its
value from the left lift of its output** (Lemmas 13.25 and 14.37; `RouteNodeLifts`), the leaves reading the lifts of
a leaf: at the lifted letters of the route and the turn coordinates of its expansion, when the expression expands, the
turn coordinates carry the readers of the letters of the values (`NodeLetterFit`) and the values at the leaves have
references of at most one letter. -/
theorem routeNodeLifts_atRoute (ws : WordProgram) (P : DecoProgram) (Tm : List (ℕ × DecoSel (routeRd X) ℕ))
    (val : ℕ → (routeTDatum X).Perms) (c : CExpr (routeRd X).signature) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (off : ℕ) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws c = some (E, ps))
    (hlet : WordNodesFit (routeTL X) (routeEx X) ws
      (fun _ J off => NodeLetterFit (routeEx X) ws (turnCoords (routeEx X) (routeLetterCup X) ws) Tm P J off) ρ c off)
    (hone : WordNodesFit (routeTL X) (routeEx X) ws (fun _ J off => leafFlagOf LeafR J = true →
      RefsOneLetter P ((Tm.lookup off).getD (.lit []))) ρ c off) :
    WordNodesFit (routeTL X) (routeEx X) ws
      (RouteNodeLifts (routeTL X) (routeEx X) ws (turnCoords (routeEx X) (routeLetterCup X) ws) P Tm val LeafR) ρ c
      off := by
  have hcapP : ∀ w, wordPerm (routeTL X).σ ((WordNode.dualWord w ++ w).map (routeEx X).letterOf) = 1 := fun w => by
    rw [List.map_append, wordPerm_append,
      wordPerm_dualWord (T := routeTL X) (lo := (routeEx X).letterOf) (routeTL_mate X) w, mul_inv_cancel]
  exact wordNodesFit_routeNodeLifts (routeTL X) (routeEx X) ws P Tm val LeafR (routeLetterCup X) (routeLetterCap X)
    (routeRail X) (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a)
    (fun a => readSlots_letterCapOf _ _ a) hcapP (fun l u v e he => routeTable_lifts X he) c ρ off hE hlet hone

end Route

end SymPlGH.Record.Direct
