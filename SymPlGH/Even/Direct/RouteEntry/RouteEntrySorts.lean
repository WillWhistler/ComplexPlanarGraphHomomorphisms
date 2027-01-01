module

public import SymPlGH.Even.Direct.Elim.ElimEntryDecoAll
public import SymPlGH.Even.Direct.Route.RouteElimNodes
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryVars
public import SymPlGH.Even.Direct.Route.Notation
public import SymPlGH.Even.Direct.RouteEntry.Notation

/-!
# The carried entries of the compiled state of the route at their sorts

Section 14, Lemmas 14.34, 14.36 and 14.37.

At the respelled state of a terminal state of the route, in the decorated replay of the route, the start readers of
the labels of the compiled state at the lift one, every node in order for the typing at the twists of the frames
(`elimInv_routeNodes`) and every initial node with its entries at their sorts at the lift of the elimination of its row:
every entry of the compiled state whose word is one letter carries the sort of the start reader of the label of its
letter to the sort of the typed letter of its variable at its offset, its member read at the leaves of the occurrences
of the compiled state at the lift one and the frames at their twists (`entSorts_routeNodes`, the entries at their sorts
at the route).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open Classical in
/-- **The entries at their sorts at the route** (Lemmas 14.34, 14.36 and 14.37): at the respelled state of a
terminal state of the route, in the decorated replay of the route, the start readers of the labels of the compiled
state at the lift one (its labels distinct), every owner node in order, and every initial node with its entries at
their sorts at the lift of the elimination of its row: every entry of the compiled state whose word is one letter is
at the sort of its variable at its offset, its member read at the leaves of the occurrences of the compiled state at
the lift one and the frames at their twists. -/
theorem entSorts_routeNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hlab : (((routeDecoFinal X hpos p).2.1).map Prod.fst).Nodup)
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
        (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin (routeRd X).letters) (v : H),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (routeDecoProg X p) j b = [t'] →
      TypesPort TL (routeEx X).letterOf
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
        tw (routeDecoProg X p) (j, b) u →
        RT.letterSort (TL.lo ((routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
          (routeDecoFinal X hpos p).2 a₀ t'.2.1).1 * u⁻¹) (routeStart TL (routeEx X) (routeDecoWords X p)
            (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀ t'.2.1).2) =
          RT.letterSort (TL.lo 1 ((routeEx X).letterOf t'.1)))
    (hV : ∀ v ∈ (respellState p).1.2.2, ∀ b : ℕ,
      (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v)) ∈
        routeDecoNodes X hpos p →
      EntSortsL TL (routeEx X) (routeDecoWords X p)
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
        (routeDecoProg X p) (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p v.2)
        (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v))) :
    ∀ e ∈ (routeDecoFinal X hpos p).1.2.2.2, ∀ (a : Fin (routeRd X).letters) (l : H),
      (CExpr.liftOffsets TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1)[e.2.2]? =
          some (some a, l) →
        ∀ t' : DecoLetter, decoWordAt (routeDecoProg X p) e.2.1.1 e.2.1.2.2 = [t'] →
          RT.letterSort (TL.lo ((routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
              (routeDecoFinal X hpos p).2 a₀ t'.2.1).1 *
            (e.1.eval (leafTwAt TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 1)
              (routeDecoTwist X TL hpos p))⁻¹)
            (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
              (routeDecoFinal X hpos p).2 a₀ t'.2.1).2) =
            RT.letterSort (TL.lo l a) :=
  entSorts_decoVertices (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL wp _ tw (respellState p)
    (respellState_terminal (routeTable X (routeTyping X)) p hT hprobes)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage hmate (routeDeco_segLetters X p)
    (derivedDeco_empty _ _ _) hsortR hone
    (elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp _ tw hmate hdual
      (routeDecoNodes_portsNodup X hT hprobes hpos) hslots hown)
    (routeDecoNodes_portsNodup X hT hprobes hpos)
    (readsAt_routeStart TL (routeEx X) (routeDecoWords X p) _ _ a₀ hlab) hV

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲_𝒫_etc Notation.𝓜𝓞

/-- **A coupon node of the route has its entries at their sorts** (Lemmas 14.34 and 14.37), its frames placed after
`b`, read at `ρ`: an occurrence of empty input on the word of its row (`routeDeco_couponNodes`), its runs read off
the coupon of the values of its runs read off the decorations at the typing flags, and its runs typed at `ρ`. -/
theorem entSortsL_routeCoupon {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin (routeRd X).letters) (v : H),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt 𝒫 j b = [t'] →
      TypesPort TL (routeEx X).letterOf st tw 𝒫 (j, b) u →
        RT.letterSort (TL.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (TL.lo 1 ((routeEx X).letterOf t'.1)))
    {v : MacroVertex} (hv : v ∈ 𝔭.1.2.2) (l : ℕ) (hl : v.1 = .inl l) (hnd : v.2.Nodup)
    (hval : ∀ leaf fr : ℕ → H, (𝓜𝓞 v).map (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p) 𝔭 v).map (List.map (AccTerm.eval leaf fr)))
    (b : ℕ) {ν : ℕ → H} {ρ : H}
    (hTy : PortsTypedL TL (routeEx X) 𝒲 st tw 𝒫 ((𝔇).segsOf 𝔭) ((𝔇).addrOf 𝔭) ν ρ
      (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v))) :
    EntSortsL TL (routeEx X) 𝒲 st 𝒫 ν ρ (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)) := by
  obtain ⟨h1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  have hlens : List.Forall₂ (fun q ms => ms.length = (portSegsAt ((𝔇).segsAt 𝔭) ((𝔇).addrOf 𝔭) q).length) v.2
      (𝓜𝓞 v) := by
    obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    exact forall₂_couponMembers _ _ _ row
  exact entSortsL_decoCoupon (routeEx X) 𝓷𝓽 (routeTable X (routeTyping X)) 𝔇 hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoFlags X p) hsortR 𝔭 hone (routeDeco_segLetters X p) (fun q => portSegsW_segPairs _ _ q)
    (derivedDeco_empty _ _ _) v l hl h1 k hk hin hout hnd (fun s hs _ => routeDeco_readCuts X hT hprobes s hs) hlens
    hval b hTy
    (vars_decoCoupon (routeEx X) 𝓷𝓽 (routeTable X (routeTyping X)) 𝔇 hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeDecoFlags X p) 𝔭 (routeDeco_segLetters X p) (fun q => portSegsW_segPairs _ _ q) v l hl h1 k hk hout b)

/-- **An owner node of the route has its entries at their sorts** (Lemmas 14.34, 14.36 and 14.37), its frames placed
after `b`, read at `ρ`: as `entSortsL_decoOwner_typed` in the decorated replay of the route, its decorations reading
only the variables of its recipe (`varsBelow_routeDeco_memOf`). -/
theorem entSortsL_routeOwner {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H] {TL : LiftedLetters RT (routeRd X).letters H}
    {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ}
    {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading (routeRd X)}
    {untyped : Fin RT.letters → Fin (routeRd X).letters}
    {hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a}
    {κ : ℕ → H} {st : ℕ × ℕ → H × Fin (routeRd X).letters} (tw : ℕ → H)
    {v : MacroVertex} (r : Recipe) (hr : v.1 = .inr r) (b : ℕ) {ν : ℕ → H} {ρ : H} (pl : H → ℕ × Bool → H)
    {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm)} {rail' : Letter → Bool}
    {carries : Fin (routeRd X).signature.coupons → Bool}
    {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop}
    (hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a)
    (hrl : ∀ a, (𝓷𝓽).readLetter a = (routeEx X).letterOf a)
    (hpl : ∀ (ρ : H) (a : ℕ), pl ρ (a, false) = leftLift TL.σ (((𝒲).word a).map (routeEx X).letterOf) ρ)
    (hpt : ∀ (ρ : H) (a : ℕ), pl ρ (a, true) = ρ)
    (hmate : ∀ x, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ (x : Letter) (c : H),
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x) * c) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo c ((routeEx X).letterOf x)))
    (hsl : ∀ l : List (ℕ × Bool × Bool × ℕ), segsLetters (routeEx X).letterOf 𝒫 (segPairs l) =
      ((segDecoWord 𝒫 l).map Prod.fst).map (routeEx X).letterOf)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin (routeRd X).letters) (v : H),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt 𝒫 j b = [t'] →
      TypesPort TL (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 (j, b) u →
        RT.letterSort (TL.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (TL.lo 1 ((routeEx X).letterOf t'.1)))
    (hW : WordsOK 𝓷𝓽 𝒲 ((𝔇).raOf 𝔭) ((𝔇).cutsAt 𝔭) ((𝔇).segsAt 𝔭) 𝒫 (routeEx X) carries r)
    (hA : AtomsOK 𝓷𝓽 𝒲 ((𝔇).raOf 𝔭) ((𝔇).cutsAt 𝔭) ((𝔇).segsAt 𝔭) (𝒸𝓌 v) (𝒸𝓋 v) tabV rail' TableOK r 0 0 [])
    (hsrc : r.segSrc ((𝔇).segsAt 𝔭) ((𝔇).raOf 𝔭) = [])
    (hS : ∀ ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      (∀ m, (ev m).right = m.eval (leafTwAt TL (routeEx X) 𝒲
        (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)).1 ρ) (fun j => ν (j + b))) →
      SidesTypedLL TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 ((𝔇).raOf 𝔭) ((𝔇).cutsAt 𝔭)
        ((𝔇).segsAt 𝔭) (𝒸𝓌 v) (𝒸𝓋 v) (outPC TL (routeEx X) 𝒲) pl ev ρ r 0 0 [])
    (hR : (passCarriedLL 𝓷𝓽 𝒲 ((𝔇).raOf 𝔭) ((𝔇).cutsAt 𝔭) ((𝔇).segsAt 𝔭) (𝒸𝓌 v) (𝒸𝓋 v)
        (rdTD TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ) 𝒫 (outPC TL (routeEx X) 𝒲) pl ρ r 0 0
        []).map Prod.fst = passCarriedR 𝓷𝓽 𝒲 ((𝔇).raOf 𝔭) ((𝔇).cutsAt 𝔭) ((𝔇).segsAt 𝔭) (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 r 0 0 [])
    (hnd : v.2.Nodup)
    (hlensP : List.Forall₂ (fun q ms => ms.length = (portSegsAt ((𝔇).segsAt 𝔭) ((𝔇).addrOf 𝔭) q).length) v.2 (𝓜𝓞 v))
    (hval : ∀ leaf fr : ℕ → H, (𝓜𝓞 v).map (List.map (AccTerm.eval leaf fr)) =
      (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p) 𝔭 v).map (List.map (AccTerm.eval leaf fr)))
    (hTy : PortsTypedL TL (routeEx X) 𝒲 st tw 𝒫 ((𝔇).segsOf 𝔭) ((𝔇).addrOf 𝔭) ν ρ
      (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)))
    (hone' : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt 𝒫 j b = [t'] →
      TypesPort TL (routeEx X).letterOf st tw 𝒫 (j, b) u →
        RT.letterSort (TL.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) =
          RT.letterSort (TL.lo 1 ((routeEx X).letterOf t'.1))) :
    EntSortsL TL (routeEx X) 𝒲 st 𝒫 ν ρ (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)) :=
  entSortsL_decoOwner_typed (routeEx X) 𝓷𝓽 (routeTable X (routeTyping X)) 𝔇 hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoFlags X p) 𝔭 v r hr b pl hws hrl hpl hpt hmate hdual hsl hsortR hone hW hA hsrc hS hR
    (varsBelow_routeDeco_memOf X p v hr) (routeDeco_segLetters X p) (fun q => portSegsW_segPairs _ _ q)
    (derivedDeco_empty _ _ _) hnd (fun s hs _ => routeDeco_readCuts X hT hprobes s hs) hlensP hval hTy hone'


open Classical in
/-- **The entries at their sorts at the route, its coupon nodes discharged** (Lemmas 14.34, 14.36 and 14.37): as
`entSorts_routeNodes`, every coupon node having its runs read off the coupon of the values of its runs read off the
decorations (`entSortsL_routeCoupon`), and every owner node, placed after the frames of the vertices before it, its
runs typed at the lift of the elimination of its row, having its entries at their sorts there
(`entSortsL_routeOwner`). -/
theorem entSorts_routeNodes_of {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hlab : (((routeDecoFinal X hpos p).2.1).map Prod.fst).Nodup)
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
        (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin (routeRd X).letters) (v : H),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b))
    (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt (routeDecoProg X p) j b = [t'] →
      TypesPort TL (routeEx X).letterOf
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
        tw (routeDecoProg X p) (j, b) u →
        RT.letterSort (TL.lo ((routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
          (routeDecoFinal X hpos p).2 a₀ t'.2.1).1 * u⁻¹) (routeStart TL (routeEx X) (routeDecoWords X p)
            (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀ t'.2.1).2) =
          RT.letterSort (TL.lo 1 ((routeEx X).letterOf t'.1)))
    (hcoup : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → ∀ leaf fr : ℕ → H,
      (𝓜𝓞 v).map (List.map (AccTerm.eval leaf fr)) =
        (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p) 𝔭 v).map
          (List.map (AccTerm.eval leaf fr)))
    (hownE : ∀ b : ℕ, ∀ v ∈ (respellState p).1.2.2,
      NodeBase (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p)) 𝔭 v b → v.2.Nodup →
      ∀ r, v.1 = .inr r →
      PortsTypedL TL (routeEx X) 𝒲
          (routeStart TL (routeEx X) 𝒲 (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw 𝒫
          ((𝔇).segsOf 𝔭) ((𝔇).addrOf 𝔭) (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v)) →
        EntSortsL TL (routeEx X) 𝒲
          (routeStart TL (routeEx X) 𝒲 (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) 𝒫
          (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p v.2)
          (v.2, substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v))) :
    ∀ e ∈ (routeDecoFinal X hpos p).1.2.2.2, ∀ (a : Fin (routeRd X).letters) (l : H),
      (CExpr.liftOffsets TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1)[e.2.2]? =
          some (some a, l) →
        ∀ t' : DecoLetter, decoWordAt (routeDecoProg X p) e.2.1.1 e.2.1.2.2 = [t'] →
          RT.letterSort (TL.lo ((routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
              (routeDecoFinal X hpos p).2 a₀ t'.2.1).1 *
            (e.1.eval (leafTwAt TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 1)
              (routeDecoTwist X TL hpos p))⁻¹)
            (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
              (routeDecoFinal X hpos p).2 a₀ t'.2.1).2) =
            RT.letterSort (TL.lo l a) := by
  have hpn := routeDecoNodes_portsNodup X hT hprobes hpos
  have hPT := (portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp tw a₀ hmate hdual hslots hlab
    hown).1
  refine entSorts_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp tw a₀ hmate hdual hslots hlab hown hsortR
    hone fun v _ b hmem => ?_
  obtain ⟨i, hi, e⟩ := mem_nodesFromM_idx (routeEx X) 𝓷𝓽 (routeTable X (routeTyping X)) (𝔇).progOf (𝔇).addrOf
    (𝔇).raOf (decoCapOf 𝓷𝓽 𝔇) (nodePortsDeco (𝔇).addrOf (𝔇).segsAt (𝔇).memOf (routeDecoFlags X p)) _ _
    (routeDecoNodeMarks X p) 𝔭 0 _ _ hmem
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e3, -⟩ := Prod.mk.inj e2
  rw [e3, e1]
  rw [e] at hmem
  have hw : (𝔭).1.2.2[i] ∈ (𝔭).1.2.2 := List.getElem_mem hi
  have hTy := hPT _ hmem
  have hnd := (List.nodup_flatMap.mp hpn).1 _ hmem
  cases hk : ((𝔭).1.2.2[i]).1 with
  | inl l =>
      exact entSortsL_routeCoupon X hT hprobes typed hpos TL _ tw hsortR hone hw l hk hnd (hcoup _ hw l hk) _ hTy
  | inr r => exact hownE _ _ hw (nodeBase_idx _ 𝔭 i hi) hnd r hk hTy

end Route

end SymPlGH.Record.Direct
