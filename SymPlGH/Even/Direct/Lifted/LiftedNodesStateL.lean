module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlowsRoute
public import SymPlGH.Even.Direct.Lifted.LiftedCutReads
public import SymPlGH.Even.Direct.Lifted.LiftedRetOracle
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerStateF
public import SymPlGH.Even.Direct.Lifted.LiftedCouponState
public import SymPlGH.Even.Direct.Replay.ReplayOracleFinal
public import SymPlGH.Even.Direct.NodeTurnsState

/-!
# The nodes of a state in order at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

An owner whose recipe flows off the pairs `free` of its read caps (`RecipeFlowsFL`), whose read layers read their
letters, and at whose cut pairs one slot is the slot of a cut read by a carried variable and the oracle holds at the
other the position of a carried letter at that variable, is in order at its right lift (`stateOKL_ownerCuts`). With the
coupon nodes in order at their lifts (`stateOK_couponL`), every node of a state is in order at the lift given to its row
(`nodes_stateOKL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## An owner at a right lift -/

section OwnerCuts

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl plA : H → ℕ × Bool → mr.Lift) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift) (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carriesR : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)

/-- **An owner is in order at a right lift** (Lemmas 14.34 and 14.37, at the lifts): its recipe, typed by
segments from the empty word, flows off the pairs `free` of its read caps at every admissible value, reading of its
variables and value of its frames at which its carried positions hold, its target read under its members being its row
(the address ports of the recipe read at the lifts `plA`, the ports of the row at `pl`) and its read layers reading
their letters there; its carried positions read the slots of their variables, and at every cut pair one slot is the
slot of a cut read by a carried variable and the oracle holds at the other the position of a carried letter at that
variable. -/
theorem stateOKL_ownerCuts (hact1 : ∀ t, act t 1 = 1) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (r : SymPlGH.Record.Direct.Expr) (mss : List (List AccTerm))
    (free : List ℕ) (ρ : H)
    (hW : WordsOK NT ws ra cutsAt segsAt P X carriesR r)
    (hA : AtomsOK NT ws ra cutsAt segsAt cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segsAt ra = [])
    (runs : List.Forall₂ (fun q ms => ms.length = (segsAt (addr q.1)).length) row mss)
    (hout : outP (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) = rowPermL outP addr row)
    (fits : ∀ (ρ : H) (leaf fr : ℕ → mr.M),
      Adm ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
        (nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
          passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
            readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
              (recipeC NT ws ra cutsAt r)))
        (TurnLettersL T inProgram outP X ws letterCup) ρ
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) 0)
    (hun : ∀ a ∈ sideLetters X ws (tgtPorts ra r), sm a = false)
    (hO0 : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (k : ℕ), wordCount (recipeC NT ws ra cutsAt r) ≤ k →
      nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
          passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
            readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
              (recipeC NT ws ra cutsAt r)) k = [])
    (hrec : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)),
      Adm ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) leaf fr →
      Rd ρ leaf (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) y →
      (∀ e ∈ passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
          readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (recipeC NT ws ra cutsAt r),
        Cr ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) y e.2.1 e.2.2
          (e.1.eval leaf fr)) →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
          segsAt cw cv mr P plA (AccTerm.eval leaf fr) y
          (nodeOL mr outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
            passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
            passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
              readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
                (recipeC NT ws ra cutsAt r))) ρ r 0 0 0 [] ∧
        nVars (recipeC NT ws ra cutsAt r) ≤ y.length ∧
        sideLetters X ws (srcPorts ra r) = [] ∧
        sideDenL mr P outP plA segsAt ρ (srcPorts ra r) [] (AccTerm.eval leaf fr) = [] ∧
        sideDenL mr P outP plA segsAt ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segsAt cw cv r 0 0 [])
            (AccTerm.eval leaf fr) =
          rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr) ∧
        ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
          (∀ st ∈ pieces, readPort endOf st ∈ row →
            (Y st).length =
              nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
            ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
              (Y st) (sideLetters X ws (tgtPorts ra r))
              (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr))) ∧
          y = y.take (nVars (recipeC NT ws ra cutsAt r)) ++
            (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y)
    (hslots : CarriedSlotsL P mr cl Cr) (PC : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ))
    (hcut : CutPairs X ws letterCup carries free (fun s s' => ∃ p ∈ PC, p.2 = s ∧
      p.1 ∈ passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
        readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (recipeC NT ws ra cutsAt r) ∧
      CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free
        (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
          passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
          passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
            readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
              (recipeC NT ws ra cutsAt r)) s' p.1)
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r)) 0)
    (hret : ∀ p ∈ PC, RetOracleL hr outP P mr Adm wv cl
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
        passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
          readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
            (recipeC NT ws ra cutsAt r)) p.2 p.1) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      (fun e => segPairs (segsAt (addr e))) addr Rd Cr ρ row
      (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt r), mss,
        passTurns NT ws ra cutsAt segsAt cw cv tabV rail r 0 0 [],
        passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
          readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces
            (recipeC NT ws ra cutsAt r)) := by
  have hl0 : ([] : List AccTerm).length = (r.segSrc segsAt ra).length := by rw [hsrc]; rfl
  have hF := stateOK_ownerFL (ρ := ρ) T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr
    Adm wv pl addr Rd Cr sm NT ra cutsAt segsAt cw cv tabV rail carriesR TableOK free
    (passCarried NT ws ra cutsAt segsAt cw cv P r 0 0 [] ++
      readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (recipeC NT ws ra cutsAt r))
    hws letter endOf e0 row pieces r mss hW hA hl0 runs hout fits (sideLetters X ws (tgtPorts ra r)) hun hO0
    (fun ρ' leaf fr y hAd hRd hCr => by
      obtain ⟨hR, hylen, hu0, hA0, hside, Y, hY, hyR⟩ := hrec ρ' leaf fr y hAd hRd hCr
      have hfit := oracleFitsL_of_withReads outP (turnCoords X letterCup ws) (SelAlg.explicit RT) _ _ letter endOf
        e0 addr row ρ' pieces _ (fits ρ' leaf fr hAd)
      exact flowAtFL_owner T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
        segsAt cw cv mr P plA (AccTerm.eval leaf fr) y _ free hact1 letter endOf e0 addr row pieces r ρ'
        (sideLetters X ws (tgtPorts ra r)) _ Y hylen hR hu0 hA0 rfl hside
        (by rw [length_oracleTurns_of_fitsL outP ρ' _ 0 hfit]; exact (length_wordCoords _ _).symm) hY hyR)
  exact elimStateOKL_of_FL_cuts T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv
    pl _ addr Rd Cr cl free hF (fun _ h => h) hslots
    (cutPairs_cutsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free P mr Adm Rd hr wv cl
      _ PC hcut hret)

end OwnerCuts

/-! ## The nodes of a state -/

section Nodes

variable {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm) (rdOf : MacroState → ℕ × Bool → List Bool)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool))
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (mr : MemberReading R₀ RT) (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (pl plA : H → ℕ × Bool → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift) (sm : Fin R₀.letters → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (freeOf : MacroVertex → List ℕ) (PCOf : MacroVertex → List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ))
  (p : MacroState) (lam : List (ℕ × Bool) → H)

local notation "𝒲" => compressWords progOf addrOf p
local notation "𝒫" => compressDeco progOf addrOf p
local notation "𝓁" => readLetterOf X progOf addrOf p
local notation "𝑒" => readEnd (compressDeco progOf addrOf p)
local notation "𝑠" => startPieces progOf addrOf p
local notation "𝒩" v => nodeW X NT TR progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf)
  (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf)
  (nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf tabVOf rail)
  (nodeCarriedOf X NT TR progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf) p v

include X in
/-- The decorated word of the segments of the ports of a row has the length of the word of the row. -/
theorem length_segDecoWord_row (P : DecoProgram) (ws : WordProgram) (sg : ℕ → List (ℕ × Bool × Bool × ℕ))
    (addr : ℕ → ℕ) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (row : List (ℕ × Bool))
    (hrib : ∀ q ∈ row, segDecoWord P (sg (addr q.1)) = P.word (addr q.1)) :
    (segDecoWord P (row.flatMap (portSegsAt sg addr))).length = (rowWord ws addr row).length := by
  have h := congrArg List.length (segDecoWord_ports X P ws sg addr hws row hrib)
  simpa using h

/-- **A node of a state is in order at the lift of its row** (Lemmas 14.34 and 14.37,
at the lifts; as `nodes_stateOK`): a coupon node an occurrence of empty input on its port
word carrying no positions whose output layer and read layers read the row at every right lift, an owner typed by
segments from the empty word to its ports whose recipe flows off the pairs of its read caps with its cut pairs read,
the ports reading the stored words of their ribbons and the reads single letters of their ports. -/
theorem node_stateOKL {v : MacroVertex} (hact1 : ∀ t, act t 1 = 1)
    (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X 𝒲 c))
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hw0 : ∀ ρ J, wv ρ J (.lit []) = [])
    (hsegsOf : ∀ e, segsOf p e = segPairs (segsAt p (addrOf p e)))
    (he0 : portWordAt 𝒲 ((progOf p).length, false) = []) (hslots : CarriedSlotsL 𝒫 mr cl Cr)
    (hribbons : ∀ q ∈ v.2, segDecoWord 𝒫 (segsAt p (addrOf p q.1)) = DecoProgram.word 𝒫 (addrOf p q.1))
    (hpieces : ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 → ReadCut X 𝒲 (addrOf p) 𝓁 𝑒 st)
    (hcoupon : ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      ∃ k, NT.occNode l (rowWord 𝒲 (addrOf p) v.2) = some k ∧ R₀.signature.input k = [] ∧
        R₀.signature.output k = (rowWord 𝒲 (addrOf p) v.2).map X.letterOf ∧ carries k = false ∧
        (∀ ρ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
          (couponOutL ρ k g τ).length = (R₀.signature.output k).length) ∧
        (∀ a ∈ R₀.signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)),
          Adm ρ (withReads 𝓁 𝑒 (progOf p).length (addrOf p) v.2 𝑠 (occExpr k)) leaf fr →
          Rd ρ leaf (withReads 𝓁 𝑒 (progOf p).length (addrOf p) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (segsAt p) (addrOf p)))
                (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (segsAt p) (addrOf p)) 𝒲 𝓁 𝑒 (progOf p).length (addrOf p) v.2
                (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2) 𝑠 (occExpr k),
            Cr ρ (withReads 𝓁 𝑒 (progOf p).length (addrOf p) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := R₀.signature.output k) yo
              (rowDenL mr 𝒫 outP (addrOf p) pl (fun e => segPairs (segsAt p (addrOf p e))) ρ v.2
                (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := R₀.signature) (progOf p).length (addrOf p) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := R₀.signature) (progOf p).length (addrOf p) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (R₀.signature.output k)
                (rowDenL mr 𝒫 outP (addrOf p) pl (fun e => segPairs (segsAt p (addrOf p e))) ρ v.2
                  (couponMembers (segsAt p) (addrOf p) (rdOf p) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ recipe, v.1 = .inr recipe →
      WordsOK NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) 𝒫 X carries recipe ∧
      AtomsOK NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v) (tabVOf p v) rail TableOK recipe 0 0 [] ∧
      recipe.segSrc (segsAt p) (raOf p) = [] ∧
      (recipe.segTgt (segsAt p) (raOf p)).map segKey = (v.2.flatMap (portSegsAt (segsAt p) (addrOf p))).map segKey)
    (hownerS : ∀ recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → mr.M), Adm ρ (𝒩 v).1 leaf fr →
        OracleFitsL outP (turnCoords X letterCup 𝒲) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (𝒩 v))
          (TurnLettersL T inProgram outP X 𝒲 letterCup) ρ (𝒩 v).1 0) ∧
      (∀ a ∈ sideLetters X 𝒲 (tgtPorts (raOf p) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → mr.M) (k : ℕ), wordCount (recipeC NT 𝒲 (raOf p) (cutsAtOf p) recipe) ≤ k →
        nodeOL mr outP wv ρ leaf fr (𝒩 v) k = []) ∧
      (∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ (𝒩 v).1 leaf fr → Rd ρ leaf (𝒩 v).1 y →
        (∀ e ∈ (𝒩 v).2.2.2, Cr ρ (𝒩 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL T hreaders code hr act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF sm (freeOf v) NT
            (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v) mr 𝒫 plA (AccTerm.eval leaf fr) y
            (nodeOL mr outP wv ρ leaf fr (𝒩 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC NT 𝒲 (raOf p) (cutsAtOf p) recipe) ≤ y.length ∧
          sideLetters X 𝒲 (srcPorts (raOf p) recipe) = [] ∧
          sideDenL mr 𝒫 outP plA (segsAt p) ρ (srcPorts (raOf p) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL mr 𝒫 outP plA (segsAt p) ρ (tgtPorts (raOf p) recipe)
              (memOut NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) (cwOf p v) (cvOf p v) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL mr 𝒫 outP (addrOf p) pl (fun e => segPairs (segsAt p (addrOf p e))) ρ v.2 (𝒩 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := R₀.signature) (progOf p).length (addrOf p) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := R₀.signature) (progOf p).length (addrOf p) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters X 𝒲 (tgtPorts (raOf p) recipe))
                (rowDenL mr 𝒫 outP (addrOf p) pl (fun e => segPairs (segsAt p (addrOf p e))) ρ v.2 (𝒩 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC NT 𝒲 (raOf p) (cutsAtOf p) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y) ∧
      CutPairs X 𝒲 letterCup carries (freeOf v) (fun s s' => ∃ q ∈ PCOf v, q.2 = s ∧ q.1 ∈ (𝒩 v).2.2.2 ∧
        CutReadL T hreaders code act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF mr Adm Rd (freeOf v) (𝒩 v) s'
          q.1) (𝒩 v).1 0 ∧
      ∀ q ∈ PCOf v, RetOracleL hr outP 𝒫 mr Adm wv cl (𝒩 v) q.2 q.1) :
      inLen 𝒲 (nodeExprReadsC X NT TR progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p v) = 0 ∧
      ElimStateOKL T hreaders code hr act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF 𝒫 mr Adm wv pl
        (segsOf p) (addrOf p) Rd Cr (lam v.2) v.2 (𝒩 v) := by
  have hsegs : segsOf p = fun e => segPairs (segsAt p (addrOf p e)) := funext hsegsOf
  rw [hsegs]
  have hws : ∀ a, (DecoProgram.word 𝒫 a).map Prod.fst = WordProgram.word 𝒲 a := fun a => word_eraseDecorated _ a
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      obtain ⟨hl1, k, hk, hin, hout, hnc, hcl, hun, hflow⟩ := hcoupon l rfl
      have hc : nodeExprC NT TR p.1.1 𝒲 (addrOf p) (raOf p) (cutCapsOf NT progOf addrOf raOf cutsAtOf p)
          (.inl l, row) = occExpr k := by
        simp [nodeExprC, nodeExpr, hl1, hk]
      have hx : nodeExprReadsC X NT TR progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p (.inl l, row) =
          withReads 𝓁 𝑒 (progOf p).length (addrOf p) row 𝑠 (occExpr k) := by
        rw [nodeExprReadsC, hc]
        rfl
      have hruns := forall₂_couponMembers (segsAt p) (addrOf p) (rdOf p) row
      have hruns' : List.Forall₂ (fun q ms => ms.length = (segsAt p (addrOf p q.1)).length) row
          (couponMembers (segsAt p) (addrOf p) (rdOf p) row) :=
        hruns.imp fun _ _ h => by rw [h, length_portSegsAt]
      refine ⟨?_, ?_⟩
      · show inLen 𝒲 (nodeExprReadsC X NT TR progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p
          (.inl l, row)) = 0
        rw [hx, inLen_withReads]
        simp [occExpr, inLen, hin]
      · have hvars : ∀ e ∈ carriedAt 𝒫 1 (row.flatMap (portSegsAt (segsAt p) (addrOf p)))
            (couponMembers (segsAt p) (addrOf p) (rdOf p) row).flatten,
            e.2.2 < nVars (occExpr (S := R₀.signature) k) := by
          intro e he
          have h1 := (carriedAt_vars 𝒫 1 _ _ e he).2
          have hlen : (row.flatMap (portSegsAt (segsAt p) (addrOf p))).length =
              (couponMembers (segsAt p) (addrOf p) (rdOf p) row).flatten.length :=
            length_flatMap_of_forall₂ _ hruns
          rw [length_letterRefs_segDecoWord 𝒫 _ _ hlen,
            length_segDecoWord_row X 𝒫 𝒲 (segsAt p) (addrOf p) hws row hribbons] at h1
          have nv : nVars (occExpr (S := R₀.signature) k) =
              (R₀.signature.input k).length + (1 + (R₀.signature.output k).length) := by
            simp [occExpr, nVars, CExpr.varKinds]
            omega
          rw [nv, hin, hout, List.length_map]
          simp only [List.length_nil]
          omega
        show ElimStateOKL T hreaders code hr act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF 𝒫 mr Adm wv pl
          (fun e => segPairs (segsAt p (addrOf p e))) (addrOf p) Rd Cr (lam row) row
          (nodeExprReadsC X NT TR progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p (.inl l, row),
            nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p (.inl l, row),
            nodeTurnsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf tabVOf rail p (.inl l, row),
            nodeCarriedOf X NT TR progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p (.inl l, row))
        rw [hx]
        simp only [nodePortsOf, nodeTurnsOf, nodeCarriedOf]
        rw [hc]
        exact stateOK_couponL (ρ := lam row) T hreaders code hr act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF
          𝒫 mr Adm wv pl (addrOf p) Rd Cr sm houtP hact1 hw0 k hin hnc hcl hun (segsAt p) 𝓁 𝑒 (progOf p).length he0
          row 𝑠 hpieces hout _ _ hruns' hvars hflow
  | inr recipe =>
      obtain ⟨hW, hA, hsrc, htgt⟩ := howner recipe rfl
      obtain ⟨fits, hun, hO0, hrec, hcut, hret⟩ := hownerS recipe rfl
      have hl0 : ([] : List AccTerm).length = (recipe.segSrc (segsAt p) (raOf p)).length := by rw [hsrc]; rfl
      have hmemLen : (memOut NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) (cwOf p (.inr recipe, row))
          (cvOf p (.inr recipe, row)) recipe 0 0 []).length =
            (row.flatMap (portSegsAt (segsAt p) (addrOf p))).length := by
        rw [length_memOut NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) _ _ _ rail 𝒫 X carries _ recipe 0 0 [] hW hA hl0,
          length_eq_of_key htgt]
      have hmem := forall₂_enterFrames (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 row _
        (forall₂_splitRuns (portSegsAt (segsAt p) (addrOf p)) row _ hmemLen)
      have hruns : List.Forall₂ (fun q ms => ms.length = (segsAt p (addrOf p q.1)).length) row
          (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p (.inr recipe, row)) :=
        hmem.imp fun _ _ h => by rw [h, length_portSegsAt]
      refine ⟨?_, ?_⟩
      · show inLen 𝒲 (withReads 𝓁 𝑒 (progOf p).length (addrOf p) row 𝑠
          (recipeC NT 𝒲 (raOf p) (cutsAtOf p) recipe)) = 0
        rw [inLen_withReads, inLen_recipeC NT 𝒲 (raOf p) (cutsAtOf p) (segsAt p) 𝒫 X carries hws recipe hW, hsrc]
        rfl
      · exact stateOKL_ownerCuts T hreaders code hr act inProgram outP X 𝒲 letterCup couponOutL carries tabC tabF 𝒫 mr Adm
          wv pl plA (addrOf p) Rd Cr cl sm NT (raOf p) (cutsAtOf p) (segsAt p) (cwOf p (.inr recipe, row))
          (cvOf p (.inr recipe, row)) (tabVOf p (.inr recipe, row)) rail carries TableOK hact1 hws 𝓁 𝑒
          (progOf p).length row 𝑠 recipe _ (freeOf (.inr recipe, row)) (lam row) hW hA hsrc hruns
          (outProgram_ownerL T.σ outP X 𝒲 (addrOf p) houtP NT (raOf p) (cutsAtOf p) (segsAt p) 𝒫 letterCup carries hws hrl
            recipe hW 𝓁 𝑒 (progOf p).length row he0 𝑠 hpieces htgt hribbons)
          fits hun hO0 hrec hslots (PCOf (.inr recipe, row)) hcut hret

end Nodes

end SymPlGH.Record.Direct
