module

public import SymPlGH.Even.Direct.Elim.ElimEntryOwnerReturns
public import SymPlGH.Even.Direct.Elim.ElimEntryDecoNodes
public import SymPlGH.Even.Direct.Elim.ElimEntryVars
public import SymPlGH.Even.Direct.TD.TDLeafBridges
public import SymPlGH.Even.Direct.Elim.Notation

/-!
# The owner nodes of a decorated replay with their entries at their sorts

Lemmas 13.27 and 14.37, on the owners of the elimination of Lemmas 14.34, 14.36 and 14.37.

An owner node of a decorated replay, read at a right lift `ρ` with its frames placed after `b`, reads the variables of
its recipe at the lifts of the recipe, its reads coming after them (`varLifts_withReads_lt`). Its carried positions
are at the sorts of their variables when the sides of the atoms of its recipe are typed at every value of the typed
datum whose twists are the members read at the twists of the occurrences of the node and the frames after `b`
(`entSortAt_decoOwner`). With the variables of its entries on the node (`vars_decoOwner`), the node has its entries at
their sorts (`entSortsL_decoOwner_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section DecoOwner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (rdF : MacroState → ℕ × Bool → List Bool)
  {H : Type} [Group H] [Fintype H] {T : LiftedLetters RT R₀.letters H}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {κ : ℕ → H} {st : ℕ × ℕ → H × Fin R₀.letters}

open scoped Notation.NW

/-- **The carried positions of an owner node of a decorated replay are at the sorts of their
variables** (Lemmas 13.27, 14.34, 14.36 and 14.37), its frames placed after `b`, read at the right
lift `ρ`: its recipe typed by segments from the
empty word, the positions but the returns those at the lifts (`hR`), and the sides of its atoms typed at every value of
the typed datum whose twists are the members read at the twists of the occurrences of the node and
the frames from `b`. -/
theorem entSortAt_decoOwner (p : MacroState) (v : MacroVertex) (r : Recipe) (hr : v.1 = .inr r) (b : ℕ)
    {ν : ℕ → H} {ρ : H} (pl : H → ℕ × Bool → H)
    {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail' : Letter → Bool}
    {carries : Fin R₀.signature.coupons → Bool}
    {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
    (hws : ∀ a, ((compressDeco Dd.progOf Dd.addrOf p).word a).map Prod.fst =
      (compressWords Dd.progOf Dd.addrOf p).word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hpl : ∀ (ρ : H) (a : ℕ), pl ρ (a, false) =
      leftLift T.σ (((compressWords Dd.progOf Dd.addrOf p).word a).map X.letterOf) ρ)
    (hpt : ∀ (ρ : H) (a : ℕ), pl ρ (a, true) = ρ)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ (x : Letter) (c : H),
      RT.letterSort (T.lo (T.σ (X.letterOf x) * c) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo c (X.letterOf x)))
    (hsl : ∀ l : List (ℕ × Bool × Bool × ℕ), segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (segPairs l) =
      ((segDecoWord (compressDeco Dd.progOf Dd.addrOf p) l).map Prod.fst).map X.letterOf)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st (fun h => (pv h).right) (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))
    (hW : WordsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (compressDeco Dd.progOf Dd.addrOf p) X carries r)
    (hA : AtomsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) tabV rail' TableOK r 0 0 [])
    (hsrc : r.segSrc (Dd.segsAt p) (Dd.raOf p) = [])
    (hS : ∀ ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      (∀ m, (ev m).right = m.eval (leafTwAt T X (compressWords Dd.progOf Dd.addrOf p)
        (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ) (fun j => ν (j + b))) →
      SidesTypedLL T X.letterOf tl loT hτ pv D₀ untyped hcount (compressDeco Dd.progOf Dd.addrOf p) κ st NT
        (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (outPC T X (compressWords Dd.progOf Dd.addrOf p)) pl ev ρ r 0 0 [])
    (hR : (passCarriedLL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount (compressDeco Dd.progOf Dd.addrOf p) κ)
        (compressDeco Dd.progOf Dd.addrOf p) (outPC T X (compressWords Dd.progOf Dd.addrOf p)) pl ρ r 0 0 []).map
          Prod.fst =
      passCarriedR NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (compressDeco Dd.progOf Dd.addrOf p) r 0 0 []) :
    ∀ e ∈ passCarried NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (compressDeco Dd.progOf Dd.addrOf p) r 0 0 [],
      EntSortAt T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p)
        (fun j => ν (j + b)) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ e := by
  let lf : ℕ → H := leafTwAt T X (compressWords Dd.progOf Dd.addrOf p) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ
  let leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H := fun i => ⟨1, lf i⟩
  let fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H := fun j => ⟨1, ν (j + b)⟩
  have hev : ∀ m : AccTerm, (AccTerm.eval leaf fr m).right = m.eval lf (fun j => ν (j + b)) :=
    fun m => right_eval_twists T hτ (fun _ => rfl) (fun _ => rfl) m
  have hc : ∀ i < nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r),
      (varLifts T X (compressWords Dd.progOf Dd.addrOf p) (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ)[i]? =
        (varLifts T X (compressWords Dd.progOf Dd.addrOf p)
          (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r) ρ)[i]? := by
    intro i hi
    obtain ⟨kind, row⟩ := v
    simp only at hr
    subst hr
    exact varLifts_withReads_lt (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p))
      (Dd.progOf p).length (Dd.addrOf p) row (startPieces Dd.progOf Dd.addrOf p)
      (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r) ρ hi
  have hR' : ∀ e ∈ passCarriedR NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (compressDeco Dd.progOf Dd.addrOf p) r 0 0 [],
      ∃ q ∈ passCarriedLL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount (compressDeco Dd.progOf Dd.addrOf p) κ)
        (compressDeco Dd.progOf Dd.addrOf p) (outPC T X (compressWords Dd.progOf Dd.addrOf p)) pl ρ r 0 0 [],
        q.1 = e := by
    intro e he
    rw [← hR] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  exact entSortAt_passCarried (hws := hws) (hrl := hrl) (hpl := hpl) (hpt := hpt) (hmate := hmate)
    (hdual := hdual) (hsl := hsl) (hsortR := hsortR) (hone := hone) NT (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
    _ _ pl tabV rail' carries TableOK (AccTerm.eval leaf fr) r 0 [] hW hA (by rw [hsrc]; rfl)
    (hS _ hev) hc hev hR'

/-- **An owner node of a decorated replay has its entries at their sorts** (Lemmas 13.27, 14.34, 14.36 and 14.37), its
frames placed after `b`, read at the right lift `ρ`: as `entSortsL_decoOwner`, its carried positions at their sorts by
`entSortAt_decoOwner` and on the variables of the node by `vars_decoOwner`. -/
theorem entSortsL_decoOwner_typed (p : MacroState) (v : MacroVertex) (r : Recipe) (hr : v.1 = .inr r) (b : ℕ)
    {ν : ℕ → H} {ρ : H} (pl : H → ℕ × Bool → H)
    {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail' : Letter → Bool}
    {carries : Fin R₀.signature.coupons → Bool}
    {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
    (hws : ∀ a, ((compressDeco Dd.progOf Dd.addrOf p).word a).map Prod.fst =
      (compressWords Dd.progOf Dd.addrOf p).word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hpl : ∀ (ρ : H) (a : ℕ), pl ρ (a, false) =
      leftLift T.σ (((compressWords Dd.progOf Dd.addrOf p).word a).map X.letterOf) ρ)
    (hpt : ∀ (ρ : H) (a : ℕ), pl ρ (a, true) = ρ)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ (x : Letter) (c : H),
      RT.letterSort (T.lo (T.σ (X.letterOf x) * c) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo c (X.letterOf x)))
    (hsl : ∀ l : List (ℕ × Bool × Bool × ℕ), segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (segPairs l) =
      ((segDecoWord (compressDeco Dd.progOf Dd.addrOf p) l).map Prod.fst).map X.letterOf)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st (fun h => (pv h).right) (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))
    (hW : WordsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (compressDeco Dd.progOf Dd.addrOf p) X carries r)
    (hA : AtomsOK NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) tabV rail' TableOK r 0 0 [])
    (hsrc : r.segSrc (Dd.segsAt p) (Dd.raOf p) = [])
    (hS : ∀ ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      (∀ m, (ev m).right = m.eval (leafTwAt T X (compressWords Dd.progOf Dd.addrOf p)
        (substW (AccTerm.shiftFrame b) (NW p v)).1 ρ) (fun j => ν (j + b))) →
      SidesTypedLL T X.letterOf tl loT hτ pv D₀ untyped hcount (compressDeco Dd.progOf Dd.addrOf p) κ st NT
        (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (outPC T X (compressWords Dd.progOf Dd.addrOf p)) pl ev ρ r 0 0 [])
    (hR : (passCarriedLL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount (compressDeco Dd.progOf Dd.addrOf p) κ)
        (compressDeco Dd.progOf Dd.addrOf p) (outPC T X (compressWords Dd.progOf Dd.addrOf p)) pl ρ r 0 0 []).map
          Prod.fst =
      passCarriedR NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (compressDeco Dd.progOf Dd.addrOf p) r 0 0 [])
    (hmem : ∀ s, (Dd.memOf p v s).VarsBelow
      (nVars (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) r)))
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hsegs : ∀ q, portSegsW (Dd.segsOf p) q = segPairs (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q))
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = []) (hnd : v.2.Nodup)
    (hpieces : ∀ s ∈ startPieces Dd.progOf Dd.addrOf p,
      readPort (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s ∈ v.2 →
      ReadCut X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (readLetterOf X Dd.progOf Dd.addrOf p)
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s)
    (hlensP : List.Forall₂ (fun q ms => ms.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) v.2
      (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v))
    (hval : ∀ leaf fr : ℕ → H, (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v).map
          (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map (List.map (AccTerm.eval leaf fr)))
    {tw : ℕ → H}
    (hT : PortsTypedL T X (compressWords Dd.progOf Dd.addrOf p) st tw (compressDeco Dd.progOf Dd.addrOf p)
      (Dd.segsOf p) (Dd.addrOf p) ν ρ (v.2, substW (AccTerm.shiftFrame b) (NW p v)))
    (hone' : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter),
      decoWordAt (compressDeco Dd.progOf Dd.addrOf p) j b = [t'] →
      TypesPort T X.letterOf st tw (compressDeco Dd.progOf Dd.addrOf p) (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1))) :
    EntSortsL T X (compressWords Dd.progOf Dd.addrOf p) st (compressDeco Dd.progOf Dd.addrOf p) ν ρ
      (v.2, substW (AccTerm.shiftFrame b) (NW p v)) :=
  entSortsL_decoOwner X NT Tb Dd hpos transportLabel coreOf rail rdF hsortR p hone' hseg hsegs empty v r hr hnd
    hpieces hlensP hval b
    (entSortAt_decoOwner X NT Tb Dd hpos transportLabel coreOf rail rdF p v r hr b pl hws hrl hpl hpt hmate hdual
      hsl hsortR hone hW hA hsrc hS hR) hT
    (vars_decoOwner X NT Tb Dd hpos transportLabel coreOf rail rdF p hws v r hr hW hA hsrc hmem b)

end DecoOwner

end SymPlGH.Record.Direct
