module

public import SymPlGH.Even.Direct.Elim.ElimEntryDeco
public import SymPlGH.Even.Direct.Elim.ElimEntryNodesEval
public import SymPlGH.Even.Direct.Elim.Notation

/-!
# The initial nodes of a decorated replay with their entries at their sorts

Lemmas 13.27 and 14.37, on the nodes of the elimination of Lemmas 14.34, 14.36 and 14.37.

The carried positions of a node are written over the members of its runs read off its recipe or its coupon
(`nodePortsOf`), its runs read off the decorations (`nodePortsDeco`). When the two have the same values, a coupon node
of a decorated replay, an occurrence of empty input on the word of its row, has its entries at their sorts
(`entSortsL_decoCoupon`), and so has an owner node whose carried positions are at their sorts at the frames read from
its base (`entSortsL_decoOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **A member of a list of runs read through a map** is the map of the member. -/
theorem getD_getD_map {α β : Type} (g : α → β) (ll : List (List α)) (k i : ℕ) (d : α) :
    ((ll.map (List.map g)).getD k []).getD i (g d) = g ((ll.getD k []).getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ll[k]? with
  | none => rfl
  | some ms =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      cases ms[i]? with
      | none => rfl
      | some m => rfl

/-- Mapping a list of lists keeps the length of every entry. -/
theorem length_getD_map {α β : Type} (g : α → β) (ll : List (List α)) (k : ℕ) :
    ((ll.map (List.map g)).getD k []).length = (ll.getD k []).length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ll[k]? <;> simp

section DecoNodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (rdF : MacroState → ℕ × Bool → List Bool)

open scoped Notation.NW

set_option hygiene false in
local notation "MO" => nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
  (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
  (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)

variable {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H} {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H}

/-- **The runs of a node read off its recipe and off its decorations**, of the same values, have the same lengths and,
their frames placed after `b`, the same values at every reading. -/
theorem runs_eval_shift {M D : List (List AccTerm)}
    (hval : ∀ leaf fr : ℕ → H, M.map (List.map (AccTerm.eval leaf fr)) = D.map (List.map (AccTerm.eval leaf fr)))
    (b : ℕ) (leaf ν : ℕ → H) :
    (∀ k, ((M.map (List.map (AccTerm.shiftFrame b))).getD k []).length =
      ((D.map (List.map (AccTerm.shiftFrame b))).getD k []).length) ∧
    ∀ k i, (((M.map (List.map (AccTerm.shiftFrame b))).getD k []).getD i .one).eval leaf ν =
      (((D.map (List.map (AccTerm.shiftFrame b))).getD k []).getD i .one).eval leaf ν := by
  have h := hval leaf (fun j => ν (j + b))
  refine ⟨fun k => ?_, fun k i => ?_⟩
  · rw [length_getD_map, length_getD_map, ← length_getD_map (AccTerm.eval leaf (fun j => ν (j + b))) M,
      h, length_getD_map]
  · rw [show (AccTerm.one : AccTerm) = AccTerm.shiftFrame b .one from rfl, getD_getD_map, getD_getD_map,
      AccTerm.eval_shiftFrame, AccTerm.eval_shiftFrame, ← getD_getD_map (AccTerm.eval leaf (fun j => ν (j + b))) M,
      ← getD_getD_map (AccTerm.eval leaf (fun j => ν (j + b))) D, h]

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))

include hsortR in
/-- **A coupon node of a decorated replay has its entries at their sorts** (Lemmas 13.27, 14.34 and 14.37), its frames
placed after `b`: not of list one, an occurrence of empty input on the word of its row, its runs read off the coupon of
the values of its runs read off the decorations, its runs typed at `ρ`, its entries reading variables of the node. -/
theorem entSortsL_decoCoupon (p : MacroState)
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st tw (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hsegs : ∀ q, portSegsW (Dd.segsOf p) q = segPairs (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q))
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l) (h1 : NT.listOne l = false) (k : Fin R₀.signature.coupons)
    (hk : NT.occNode l (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2) = some k)
    (hin : R₀.signature.input k = [])
    (hout : R₀.signature.output k = rowWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2)
    (hnd : v.2.Nodup)
    (hpieces : ∀ s ∈ startPieces Dd.progOf Dd.addrOf p,
      readPort (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s ∈ v.2 →
      ReadCut X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (readLetterOf X Dd.progOf Dd.addrOf p)
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s)
    (hlensP : List.Forall₂ (fun q ms => ms.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) v.2 (MO p v))
    (hval : ∀ leaf fr : ℕ → H, (MO p v).map (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map (List.map (AccTerm.eval leaf fr)))
    (b : ℕ) {ν : ℕ → H} {ρ : H}
    (hT : PortsTypedL T X (compressWords Dd.progOf Dd.addrOf p) st tw (compressDeco Dd.progOf Dd.addrOf p)
      (Dd.segsOf p) (Dd.addrOf p) ν ρ (v.2, substW (AccTerm.shiftFrame b) (NW p v)))
    (hv : ∀ e ∈ (substW (AccTerm.shiftFrame b) (NW p v)).2.2.2,
      e.2.2 < nVars (substW (AccTerm.shiftFrame b) (NW p v)).1 ∧
        e.1.VarsBelow (nVars (substW (AccTerm.shiftFrame b) (NW p v)).1)) :
    EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p) ν ρ
      (v.2, substW (AccTerm.shiftFrame b) (NW p v)) := by
  have hexpr : nodeExprC NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p)
      (decoCapOf NT Dd p) v = occExpr k := by
    obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    simp [nodeExprC, nodeExpr, h1, hk]
  obtain ⟨hlenE, hevE⟩ := runs_eval_shift hval b
    (leafTwAt T X (compressWords Dd.progOf Dd.addrOf p) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ) ν
  refine entSortsL_coupon_of_eval hsortR hone (Dd.segsAt p) hseg hsegs (readLetterOf X Dd.progOf Dd.addrOf p)
    (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.progOf p).length empty hnd hlensP
    (startPieces Dd.progOf Dd.addrOf p) hpieces k hin hout (AccTerm.shiftFrame b) ?_ hlenE (fun k i _ => hevE k i)
    ?_ hT hv
  · simp only [substW, nodeW, nodeExprReadsC, hexpr]
    rfl
  · obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    simp only [substW, nodeW, nodeCarriedOf, hexpr, List.map_append]

include hsortR in
/-- **An owner node of a decorated replay has its entries at their sorts** (Lemmas 13.27, 14.34, 14.36 and 14.37), its
frames placed after `b`: the carried positions of its recipe at their sorts at the frames read from `b`, its runs read
off the recipe of the values of its runs read off the decorations, its runs typed at `ρ`, its entries reading variables
of the node. -/
theorem entSortsL_decoOwner (p : MacroState)
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st tw (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hsegs : ∀ q, portSegsW (Dd.segsOf p) q = segPairs (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q))
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (v : MacroVertex) (r : Recipe) (hr : v.1 = .inr r) (hnd : v.2.Nodup)
    (hpieces : ∀ s ∈ startPieces Dd.progOf Dd.addrOf p,
      readPort (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s ∈ v.2 →
      ReadCut X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (readLetterOf X Dd.progOf Dd.addrOf p)
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s)
    (hlensP : List.Forall₂ (fun q ms => ms.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) v.2 (MO p v))
    (hval : ∀ leaf fr : ℕ → H, (MO p v).map (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map (List.map (AccTerm.eval leaf fr)))
    (b : ℕ) {ν : ℕ → H} {ρ : H}
    (hE : ∀ e ∈ passCarried NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (compressDeco Dd.progOf Dd.addrOf p) r 0 0 [],
      EntSortAt T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p)
        (fun j => ν (j + b)) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ e)
    (hT : PortsTypedL T X (compressWords Dd.progOf Dd.addrOf p) st tw (compressDeco Dd.progOf Dd.addrOf p)
      (Dd.segsOf p) (Dd.addrOf p) ν ρ (v.2, substW (AccTerm.shiftFrame b) (NW p v)))
    (hv : ∀ e ∈ (substW (AccTerm.shiftFrame b) (NW p v)).2.2.2,
      e.2.2 < nVars (substW (AccTerm.shiftFrame b) (NW p v)).1 ∧
        e.1.VarsBelow (nVars (substW (AccTerm.shiftFrame b) (NW p v)).1)) :
    EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p) ν ρ
      (v.2, substW (AccTerm.shiftFrame b) (NW p v)) := by
  obtain ⟨hlenE, hevE⟩ := runs_eval_shift hval b
    (leafTwAt T X (compressWords Dd.progOf Dd.addrOf p) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ) ν
  refine entSortsL_owner_of_eval hsortR hone (Dd.segsAt p) hseg hsegs (readLetterOf X Dd.progOf Dd.addrOf p)
    (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.progOf p).length empty hnd hlensP
    (startPieces Dd.progOf Dd.addrOf p) hpieces
    (nodeExprC NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) (decoCapOf NT Dd p) v)
    _ (AccTerm.shiftFrame b) (ν' := fun j => ν (j + b)) ?_ hlenE (fun k i _ => hevE k i) ?_
    (fun m => AccTerm.eval_shiftFrame _ _ b m) hE hT hv
  · simp only [substW, nodeW, nodeExprReadsC]
    rfl
  · obtain ⟨kind, row⟩ := v
    simp only at hr
    subst hr
    simp only [substW, nodeW, nodeCarriedOf, List.map_append]

end DecoNodes

end SymPlGH.Record.Direct
