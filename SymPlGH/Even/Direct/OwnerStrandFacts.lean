module

public import SymPlGH.Even.Direct.OwnerPassages
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.Route.RouteNodesL

/-!
# A route owner read through its reads has its strands in order at the lifts

Lemma 14.34 (the turn-slot clause), Lemma 14.34, read in the labelled frame of Lemma 14.24.

A route owner typed by segments from the empty word to the segments of its ports reads no input, carries the letters of
its row and is typed by letters (`letters_recipeC_cuts`); its turn slots are joined to its outputs or to the text
(`ownerTurnsJoinedL`); the two old letters of every passage through it are joined in its strand graph
(`ownerPass_joined`), also with its reads. With tables satisfying their links at every lift, the owner has its strands
in order at the lifts (`nodeStrandFactsL_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section OwnerFacts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type}
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R₀.signature) (addr : ℕ → ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) {d : ℕ}
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (listOne : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (lab : ℕ → List LabelSeg)
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (p : MacroState)
  (expr : MacroVertex → CExpr R₀.signature)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **A route owner read through its reads has its strands in order at the lifts** (Lemma 14.34):
the owner of the vertex `v` with the recipe `r` at the word program of the state, typed by segments from the empty word
to the segments of its ports, the turn slots of its coupons on their output letters off the rails or read by the text,
its cups and read caps on words off the rails, the strands from the free inputs of its tables other than the current
arguments of transports reaching an end of its target or an end read by a variable, the cuts
of its circles cuts of its caps at distinct letters, its target off the rails, its tables satisfying their links at
every lift, and its expression with reads the reads of the compiled recipe. -/
theorem nodeStrandFactsL_owner {r : Recipe} {v : MacroVertex} (hvr : v.1 = .inr r)
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK p.1.1
      listOne transportLabel coreOf chartL lab r)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hrib : ∀ q ∈ v.2, segDecoWord P (segs (addr q.1)) = P.word (addr q.1))
    (htgt : (r.segTgt segs ra).map segKey = (v.2.flatMap (portSegsAt segs addr)).map segKey)
    (hDead : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (p.1.1.word c.2.1).length,
      Expr.joinPartner p.1.1 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) = none →
      rail (Expr.letterOf p.1.1 (c.2.1, j)) = false → ¬ (c.1 = transportLabel ∧ j + 1 = (p.1.1.word c.2.1).length) →
      ∃ g, Expr.joinPartner p.1.1 listOne (letterSrcAt transportLabel coreOf) r g = none ∧
        Expr.EndLinked p.1.1 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) g ∧
        (g ∈ Expr.tgtEnds p.1.1 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail p.1.1 transportLabel c' g.1 g.2))
    (hcutAll : ∀ y ∈ Expr.circleCutsOf p.1.1 listOne (letterSrcAt transportLabel coreOf) rail r,
      ∃ c ∈ cutsAt y.1, c.1 = y.2)
    (hcnd : ∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup)
    (hTT : ∀ c ∈ recipeTriples r, TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps p.1.1
      (fun x => x ∈ Expr.positions p.1.1 r ∧ rail (Expr.letterOf p.1.1 x) = false) c)
    (hcup : ∀ w ∈ Expr.cupAddrs r, ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false)
    (hcap : ∀ w ∈ Expr.capAddrs r, nTurns X ws letterCup (.cap (ra w, false)) = 0 ∨
      (nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length ∧
        ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false))
    (hoffT : ∀ (k : ℕ) (x : ℕ × ℕ) (b : Bool), (Expr.tgtPos p.1.1 r)[k]? = some (x, b) →
      rail (Expr.letterOf p.1.1 x) = false)
    (hports : nTurns X ws letterCup (recipeC NT ws ra cutsAt r) = 0 ∨ v.2 ≠ [])
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps (recipeC NT ws ra cutsAt r))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ v.2 → ReadCut X ws addr letter endOf st)
    (hexpr : expr v = withReads letter endOf e0 addr v.2 pieces (recipeC NT ws ra cutsAt r)) :
    NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne
      (letterSrcAt transportLabel coreOf) p expr (recipeC NT ws ra cutsAt r) v := by
  obtain ⟨hlin, hlout, htyp⟩ := letters_recipeC_cuts NT ws ra cutsAt segs P X carries hws hrl r F.words
  have hin : inLen ws (recipeC NT ws ra cutsAt r) = 0 := by
    rw [← length_inLettersC X ws, hlin, F.src]
    rfl
  have hout : outLettersC X ws (recipeC NT ws ra cutsAt r) = (rowWord ws addr v.2).map X.letterOf := by
    rw [hlout, segDecoWord_congr_key P htgt, segDecoWord_ports X P ws segs addr hws v.2 hrib]
  have hn : (Expr.tgtPos p.1.1 r).length = (rowWord ws addr v.2).length := by
    rw [← F.outLetters, hout, List.length_map]
  have hTJ := ownerTurnsJoinedL NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK
    p.1.1 listOne transportLabel coreOf chartL lab hws F hDead hcutAll hcnd hTT hcup hcap
  rw [hn] at hTJ
  have hL := withReads_links X ws letterCup carries tabOrig tabSteps letter endOf e0 addr v.2 he0 pieces
    (recipeC NT ws ra cutsAt r) hpieces hout
  refine ⟨⟨hin, hout, htyp, hTJ, hports⟩, htabs, fun x y _ _ hpa => ?_⟩
  rcases hpa with ⟨recipe, hrec, j, j', hj, hj', hconn⟩ | ⟨yIn, yOut, k, hv, -, -, -⟩
  · rw [hvr] at hrec
    obtain rfl := Sum.inr.inj hrec
    have hjl : j < (v.2.flatMap (portPlaces p)).length := (List.getElem?_eq_some_iff.mp hj).1
    have hjl' : j' < (v.2.flatMap (portPlaces p)).length := (List.getElem?_eq_some_iff.mp hj').1
    have hpl : ∀ {i z}, (v.2.flatMap (portPlaces p))[i]? = some z → placeAt p v i = z := fun h => by
      simp only [placeAt, List.getD_eq_getElem?_getD, h, Option.getD_some]
    refine ⟨j, j', hjl, hjl', hpl hj, hpl hj', Or.inl ?_⟩
    rw [hexpr]
    refine hL.2.1 _ _ (ownerPass_joined NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail
      TableOK p.1.1 listOne transportLabel coreOf chartL lab hws F hconn fun x' hx' => ?_)
    obtain ⟨⟨x'', b⟩, hxb, he⟩ := Option.map_eq_some_iff.mp hx'
    simp only [↓reduceIte] at hxb he
    subst he
    exact hoffT j x'' b hxb
  · exfalso
    rcases hv with ⟨s, legIn, legOut, rfl⟩ | ⟨g, -, -, rfl⟩
    · simp [stripNode] at hvr
    · simp [hostPassNode] at hvr

end OwnerFacts

/-! ## The coupon nodes -/

section CouponFacts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type}
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) {d : ℕ}
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature)

/-- **A coupon node read through its reads has its strands in order at the lifts** (Lemma 14.34): an occurrence of
empty input on the words of its row has no table, and its reads relate the two letters of every passage. -/
theorem nodeStrandFactsL_coupon (v : MacroVertex) (k : Fin R₀.signature.coupons)
    (hin : R₀.signature.input k = []) (hout : R₀.signature.output k = (rowWord ws addr v.2).map X.letterOf)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ v.2 → ReadCut X ws addr letter endOf st)
    (hlenv : ∀ q ∈ v.2, (macroWord p.1 q.1).length = (portWordAt ws (portAt addr q)).length)
    (hexpr : expr v = withReads letter endOf e0 addr v.2 pieces (occExpr k)) :
    NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne tsrc p expr (occExpr k) v :=
  ⟨nodeStrandShape_occExpr X ws addr letterCup carries tabOrig tabSteps v k hin hout,
    by simp [LiftedLetters.TablesOKL, occExpr],
    passesJoined_occExpr X ws addr letterCup carries tabOrig tabSteps Tab listOne tsrc p expr letter endOf e0 he0
      pieces v hpieces hlenv k hexpr hout⟩

end CouponFacts

end SymPlGH.Record.Direct
