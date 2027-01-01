module

public import SymPlGH.Even.Direct.Cut.CutStartTyping
public import SymPlGH.Even.Direct.Cut.CutInputRoute

/-!
# The solutions of the cut graph put the read letters of the inputs at their used lifts

Lemmas 14.22, 14.23 and 14.36 (one start of a strand is chosen and its slot transported), read on sorts
at the typed datum (Lemmas 14.24 and 14.37).

At a terminal state every solution of the cut graph at the twists of the occurrences of the compiled expression at the
lift one puts the letter of every read item of the source word of a transport at the lift the merged input reads its
place at (`inputPuts_terminal`, the hypothesis `hputs` of `mergedInputsTyped`): the solution carries the letters of
the program (`letters_pathSol`), every end is typed at its lift (`endPuts_terminal_starts`, the starting ends typed at
their start readers), and the lift of the place of a read item is the lift of its end moved by the inverse of the
item term (`inputLifts_route`); `inputPuts_of_ends` combines them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Puts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
  {RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

set_option quotPrecheck false in
local notation "WS" => compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p

include carries tableSrc stripL chartL in
/-- **Every solution of the cut graph puts the read letters of the inputs at their used lifts**
(Lemmas 14.22, 14.23 and 14.36; Lemmas 14.24 and 14.37; the hypothesis `hputs` of `mergedInputsTyped`): at a terminal
state, at the twists `leafH` of the occurrences of the compiled expression at the lift one, the lifts of the inputs the
input lifts of the compiled expression, when the runs of the coupon nodes at their starting ends are typed from the
lifts of their ports under the unit, the starting ends of the owners off the rails are typed in their recipes by the
unit, and the start readers of the labels of the letters on the rails read the sorts of the letters at every lift. -/
theorem inputPuts_terminal [Fintype H]
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T DT hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT DT rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((DT).segsAt p ((DT).raOf p a)).length = (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT DT rail listOne tsrc p ss) (hrd : ReadsList NT DT p rd)
    (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (WS).word ((DT).progOf p).length = [])
    (hout : ∀ v < p.1.2.2.length, OutOK X WS ((DT).addrOf p) (vertexAt p v).2
      (exprNodeW R (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p (vertexAt p v))))
    (hsrc : ∀ v r, (vertexAt p v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
      ∀ j < (p.1.1.word c.2.1).length, rail (Expr.letterOf p.1.1 (c.2.1, j)) = false)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hrailSort : ∀ (m u : H) (y : Letter), rail y = true →
      RT.letterSort (TL.lo u (X.letterOf y)) = RT.letterSort (TL.lo m (X.letterOf y)) ∧
        RT.letterSort (TL.lo u (X.letterOf (dualLetter y))) = RT.letterSort (TL.lo m (X.letterOf y)))
    (hS : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      OwnerWalkShape TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) ((DT).prog p) ((DT).segsAt p) ((DT).addrOf p)
        ((DT).segsAt p) p.1.1 listOne tsrc rail r (vertexAt p v).2)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X WS ((DT).addrOf p) (vertexAt p v).2 (vertexExpr X NT T DT p v))
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt WS (portAt ((DT).addrOf p) (portOf p v k))).length = portLen p (portOf p v k))
    (st : ℕ × ℕ → H × Fin R.letters) (tw : ℕ → H)
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DT).prog p) j b, rail u.1 = true → ∀ m w : H,
      RT.letterSort (TL.lo w (st u.2.1).2) = RT.letterSort (TL.lo m (X.letterOf u.1)))
    (hcoup : ∀ v < p.1.2.2.length, (∃ l, (vertexAt p v).1 = .inl l) → ∀ k < (vertexAt p v).2.length,
      ∀ i < portLen p (portOf p v k), CutStart NT DT rail listOne tsrc p (.term v k i) →
        SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
          (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1)
    (hown : ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b))
    {G : Type} [Group G] (pv : ℕ → G) (origI : ℕ → List (KeyPiece R))
    (horigI : ∀ off, origI off = (((finalKt X NT T DT hpos transportLabel coreOf rail p).2.2.1.lookup off).map
      (inputPieces NT DT transportLabel p)).getD [])
    (ls : ℕ → List H)
    (hlsW : ∀ off, ls off = (inLiftsC (inPC TL X WS) (outPC TL X WS) 1
      (finalKt X NT T DT hpos transportLabel coreOf rail p).1).getD off [])
    (q : Fin RT.letters → Bool) (leafH : ℕ → H)
    (hleafH : leafH = leafTwAt TL X WS (finalKt X NT T DT hpos transportLabel coreOf rail p).1 1) :
    ∀ off σ, (inputsOf X NT T DT hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ v : CEnd → CutValG H, PathSol X NT T DT hpos transportLabel coreOf rail listOne tsrc p leafH v →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T DT hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
        q (TL.lo ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build ((DT).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel
          coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p)) pv rail (compactInputs (cutReadsOf X NT T DT hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p).length) origI off) (ls off)).getD k 1)
          (X.letterOf (if d then dualLetter (v e).1 else (v e).1))) = false →
        PutsAtLift TL X.letterOf st (if d then dualLetter (v e).1 else (v e).1) (v e).2.1
          (g.eval leafH (fun _ => 1) * (v e).2.2)
          ((usedLifts TL X.letterOf (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf rail listOne tsrc p
            TP ss rd).build ((DT).prog p)) (mergedOracle (compactProg (cutReadsOf X NT T DT hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).build ((DT).prog p)) pv rail (compactInputs (cutReadsOf X NT T DT hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((DT).prog p).length) origI off) (ls off)).getD
            k 1) := by
  subst hleafH
  refine inputPuts_of_ends hC hsortR q _ _
    (cutLift X NT DT p TL (vertexLift X NT T DT hpos transportLabel coreOf rail p TL)
      (couponLift X NT T DT hpos transportLabel coreOf rail p TL))
    (fun v hv => letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
      hB (fun e he => (hC.starts e he).imp fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩) hv)
    (fun v hv off σ _ k e d g hk => endPuts_terminal_starts hB hC hT hP empty hsortR hlo hdual hsd hmate hrailSort hS
      hok hlenW st tw hrailSt hcoup hown v hv e
        (hC.reads.1 off e d g (List.mem_append_right _ (List.mem_of_getElem? hk))))
    (inputLifts_route X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p TL hB hC hE
      hF hRl hpr hseg TP hss hrd hT hP empty hout hsrc pv origI horigI ls hlsW
      (couponLift X NT T DT hpos transportLabel coreOf rail p TL) q _)

end Puts

end CutGraph

end SymPlGH.Record.Direct
