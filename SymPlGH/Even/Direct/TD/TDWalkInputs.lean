module

public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurnsOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle
public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle
public import SymPlGH.Evaluation.Odd.Record.LiftedFlowInputs

/-!
# The walk at the typed datum and the flow of the typed expression

Lemmas 14.23, 14.34, 14.36 and 14.37, read in the labelled frame of Lemma 14.24. The walk at the
lifts runs on the untyped expression; at a node with an untwisted expansion it computes, on the
typed letters of its input, the output selection at the lifts of a consistent labelling (`outOL_spec_on`). The typed
node of the expression at the right lift (`typedCExpr`) expands to the typed image of the expansion, and the output
selection of the typed image at the typed labels is the typed word of the output selection at the lifts
(`LiftedLetters.outSel_typedImage`). So the typed output of the walk at a node is the flow of carried positions of the
typed node (`outOL_eq_flowC`): the walk at the lifts carries the positions of the typed expression. A move at a lift
moves the typed word of the input (`den_move_typed`).

The walk itself runs on the relifting algebra (`liftSelRelift`; Lemmas 14.24 and 14.34): there every read cap
and every
transport read as a block is reached at its oracle word (`flowIL_inputs`), the typed letters of its input coming from
the move at the left lift of its input word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

variable (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

/-! ## A move at a lift -/

/-! ## The typed output of the walk at a node -/

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) {lawsT : RT.Laws} {B : H → Matrix RT.Reg RT.Reg L.K}
  {lo₀ : Letter → Fin R₀.letters} {hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))}
  {lo' : Letter → Fin RT.letters} {hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a)} {rail' : Letter → Bool}
  {table' : ℕ → (u v : Word) → Option (OExpr RT.signature (u.map lo') (v.map lo'))} {tl : Letter → H → Letter}
  (ws : WordProgram) {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (inProgram outP : CExpr R₀.signature → H)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)

/-! ## The inputs of the read caps and transports -/

/-- **The inputs of the read caps and the transports are their oracle words** (the condition `InputCT` of the word
handle at the typed datum, at every word node, on the input moved by the label at the left lift of its input). -/
def InputW (Or Ir : ℕ → DecoSel RT RT.Perms) (trLabel : ℕ) (c : CExpr R₀.signature) (_y : List (Fin d)) (off : ℕ)
    (ρ : H) (h : RT.Perms) (_t : H) (σ : (AR).Sel) : Prop :=
  IsWordNode c → InputCT (R₀ := R₀) PT DT trLabel Or Ir c off 1 ((AR).move h (permLift (inProgram c) ρ) σ).1

/-! ## The shapes of the typed nodes -/

/-! ## The typed caps and tops -/

/-! ## The inputs along the walk -/

end Walk

/-! ## The inputs along the walk at the lifts -/

section WalkL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts R₀.readerCount hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

variable (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel R₀.readerCount un hun
        (DecoSel.den PT DT (retypeRef T R₀.readerCount hreaders un hun act PT DT lo P l σ)) =
      untypeSel R₀.readerCount un hun (DecoSel.den PT DT σ))

local notation "AR" => liftSelRelift T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD

omit [Fintype H] in
include hreaders hunlo in
/-- **Two typed selected words with the typed letters of one word from one lift are equal when their untyped selected
words are.** -/
theorem eq_of_untypeSel_eq {s s' : SelWord RT} {w : List (Fin R₀.letters)} {l : H} (hs : s.letters = T.word w l)
    (hs' : s'.letters = T.word w l) (h : untypeSel R₀.readerCount un hun s = untypeSel R₀.readerCount un hun s') :
    s = s' := by
  rw [← selWord_untypeSel T R₀.readerCount hreaders un hun hunlo s w l hs, h,
    selWord_untypeSel T R₀.readerCount hreaders un hun hunlo s' w l hs']

/-- The slots read off the turn tuple of a typed selected word are the positions of its untyped selected word. -/
theorem slotPos_selTurns {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (s : SelWord RT) (k : ℕ) :
    LiftedLetters.slotPos (selTurns hr s) k = TSel.pos (untypeSel R₀.readerCount un hun s) k := by
  simp only [LiftedLetters.slotPos, selTurns, TSel.pos, untypeSel, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, Option.map_map]
  rcases s[k]? with _ | x <;> rfl

/-- **Two untyped selected words with the same letters and the same positions on those letters are equal.** -/
theorem tsel_eq_of_agree : ∀ (u : List (Fin R₀.letters)) (σ τ : TSel R₀.readerCount), TSel.letters σ = u →
    TSel.letters τ = u → R₀.Agree u σ.pos τ.pos → σ = τ
  | [], σ, τ, h, h', _ => by
      rw [List.map_eq_nil_iff.mp h, List.map_eq_nil_iff.mp h']
  | _ :: _, [], _, h, _, _ => absurd h (List.cons_ne_nil _ _).symm
  | _ :: _, _ :: _, [], _, h', _ => absurd h' (List.cons_ne_nil _ _).symm
  | a :: u, ⟨b, i⟩ :: σ, ⟨b', i'⟩ :: τ, h, h', hA => by
      obtain ⟨rfl, h1⟩ := List.cons.inj h
      obtain ⟨hb, h2⟩ := List.cons.inj h'
      subst hb
      have h0 : i.val = i'.val := hA 0 (by simp)
      have hr : σ = τ := tsel_eq_of_agree u σ τ h1 h2 fun k hk => by
        have := hA (k + 1) (by simp only [List.length_cons]; omega)
        simpa [TSel.pos] using this
      rw [hr, Fin.ext h0]

variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- The coordinates fixed at the word nodes depend only on the coordinates of the word nodes. -/
theorem wordCoords_congr_wp {wp wp' : CExpr R₀.signature → List ℕ} (h : ∀ c, IsWordNode c → wp c = wp' c) :
    ∀ c : CExpr R₀.signature, wordCoords ws X wp c = wordCoords ws X wp' c
  | .comp f g => by simp only [wordCoords, wordCoords_congr_wp h f, wordCoords_congr_wp h g]
  | .tensor f g => by simp only [wordCoords, wordCoords_congr_wp h f, wordCoords_congr_wp h g]
  | .table l s t => h (.table l s t) trivial
  | .identity q => h (.identity q) trivial
  | .cup q => h (.cup q) trivial
  | .cap q => h (.cap q) trivial
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

variable {lawsT : RT.Laws} {B : H → Matrix RT.Reg RT.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (hrL : ∀ a, R₀.readerCount a ≤ d)
  (inProgram outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The walk at the lifts carries the positions at the lifts** (Lemmas 14.24, 14.34 and 14.37): at
a node with a consistent labelling at a right lift reading the tuple and the turn tuple of the oracle, on an input with
the letters at the lifts of the input word on which `OI` holds, the output of the walk is the flow of carried positions
at the lifts (`LiftedLetters.flowCL`). No twist is asked. -/
theorem den_outOL_eq_flowCL {wp : CExpr R₀.signature → List ℕ} {Or : ℕ → (decoAlg PT DT).Sel}
    {Q : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop}
    {HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    (SL : LiftedSelLaws T.σ act (T.moveSel R₀.readerCount hreaders)
      (RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount)
      (T.outSelL R₀.readerCount hreaders couponOutL))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
          Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (OI : CExpr R₀.signature → List (Fin d) → ℕ → H → (AR).Sel → Prop)
    (hOIc : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AR).Sel),
      OI (.comp f g) y off ρ σ → OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AR).Sel),
      OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((AR).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((AR).take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ ((AR).drop (inLen ws f) σ))
    (hout : ∀ c : CExpr R₀.signature, IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr (decoAlg PT DT) Or c off) →
        ∀ (σ : (AR).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))), (AR).den σ = tu →
          tu.map Sigma.fst = E.1 → OI c y off ρ σ →
          (AR).den (HoutL c y off ρ σ) = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu)
    (couponLetters : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (tableFlow : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H)
      (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
      tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords X letterCup ws c) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr (decoAlg PT DT) Or c off) →
        ∀ σ : (AR).Sel, ((AR).den σ).map Sigma.fst = E.1 → OI c y off ρ σ →
          (AR).den (outOL code act inProgram outP ws (AR) HoutL c y off ρ σ) =
            T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y
              (oracleTurns hr (decoAlg PT DT) Or c off) ((AR).den σ) := by
  intro c E ps hE ρ ℓ y off hc hy hfit hw σ hu hOI
  have hspec := outOL_spec_on code act inProgram outP ws (AR) HoutL hr hrL SL hinP houtP htop hwb OI hOIc hOIt hout c hE
    ρ ℓ y off hc hy hfit hw σ _ rfl hu hOI
  have hw' : Agrees code hrL E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c)
      (oracleTurns hr (decoAlg PT DT) Or c off) := by
    rw [← wordCoords_congr_wp X ws hwp c]
    exact hw
  rw [hspec, LiftedLetters.flowCL_spec couponLetters
    (fun c _ _ hc' ρ' ℓ' y' hcons' hy' => topCL_spec code act inProgram outP ws hrL SL hinP houtP htop c hc' ρ' ℓ' y' hcons'
      hy') tableFlow hcupX hinP houtP c hE ρ ℓ y _ hc hy hw' _ hu]

/-- **A compatible read cap is reached at its oracle word at the lifts** (Lemmas 14.23, 14.24 and 14.34): at
a read cap reading slots, an input whose carried positions at the lifts are compatible with the strands, with the
typed letters of the input word from its left lift, as are the typed letters of the oracle value, is the oracle value.
-/
theorem eq_oracle_of_compatL_cap {Or : ℕ → (decoAlg PT DT).Sel} {carries : Fin R₀.signature.coupons → Bool}
    (q : ℕ × Bool) (ρ : H) (y : List (Fin d)) (off : ℕ) (σ : (AR).Sel) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws (.cap q) = some (E, ps))
    (hE1 : E.1 = (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
    (hT : turnCoords X letterCup ws (.cap q) ≠ [])
    (hcomp : LiftedLetters.StrandCompatibleCL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (.cap q) y
      (oracleTurns hr (decoAlg PT DT) Or (.cap q : CExpr R₀.signature) off) ((AR).den σ))
    (hs : SelWord.letters (DecoSel.den PT DT (Or off)) = T.word E.1 (leftLift T.σ E.1 ρ))
    (hσ : SelWord.letters (DecoSel.den PT DT σ.1) = T.word E.1 (leftLift T.σ E.1 ρ)) :
    DecoSel.den PT DT σ.1 = DecoSel.den PT DT (Or off) := by
  have _ := hE
  refine eq_of_untypeSel_eq T hreaders un hun hunlo hσ hs ?_
  change LiftedLetters.StrandCompatibleCL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (.cap q) y
      (selTurns hr (DecoSel.den PT DT (Or off))) ((AR).den σ) at hcomp
  simp only [LiftedLetters.StrandCompatibleCL, hT, ↓reduceIte] at hcomp
  split at hcomp
  next tw htw =>
    have hlu : ((AR).den σ).map Sigma.fst = E.1 := by
      rw [show ((AR).den σ).map Sigma.fst = (SelWord.letters (DecoSel.den PT DT σ.1)).map un from
        letters_untypeSel R₀.readerCount un hun _, hσ, map_un_word T un hunlo]
    have hlo : (untypeSel R₀.readerCount un hun (DecoSel.den PT DT (Or off))).map Sigma.fst = E.1 := by
      exact (letters_untypeSel R₀.readerCount un hun _).trans (by rw [hs, map_un_word T un hunlo])
    refine tsel_eq_of_agree E.1 _ _ hlu hlo fun k hk => ?_
    rw [← hE1] at hcomp
    have hk' : k < ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length := by
      rw [← hE1]
      exact hk
    change TSel.pos ((AR).den σ) k = TSel.pos (untypeSel R₀.readerCount un hun (DecoSel.den PT DT (Or off))) k
    rw [hcomp.1 k hk, pos_of_readsSel _ _ tw htw k hk', slotPos_selTurns un hun hr]
  next => exact hcomp.elim

variable {T hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws code hr hrL inProgram outP letterCup couponOutL tabC tabF}

/-- **The walk at the lifts reaches the read caps and the transports at their oracle words**
(Lemmas 14.23 and 14.34 at the typed datum of Lemma 14.24): under the laws of the walk, at a node with a consistent
labelling at a right lift reading the tuple and the turn tuple of the oracle, a frame where the condition of the walk
holds, and an input whose carried positions at the lifts, moved by the label of the frame at the left lift of the
input, are compatible with the strands (`LiftedLetters.StrandCompatibleCL`) and are the decorated input words at the
transports
(`FlowInputsL`), every read cap and every transport the walk reads as a block is reached at its oracle word
(`InputW`); nothing is asked along the outputs of the island cores. At the blocks a cap closes the empty word or reads
slots (`hcapR`), and the oracle values of the caps and the decorated input words of the transports have the typed
letters of the input words from their left lifts (`hcapL`, `hIr`). No twist is asked of the expression: the walk runs
on the relifting algebra, where an input with the letters at the lifts of the input word of a node, moved at the left
lift of that word, has its typed letters (`typedIn_move_relift`, with `hrtL`), and the first factor of a tensor product
is moved at the twist of the second (Lemmas 14.24 and 14.34). -/
theorem flowIL_inputs {wp : CExpr R₀.signature → List ℕ} {Or : ℕ → (decoAlg PT DT).Sel}
    {Q : CExpr R₀.signature → (decoAlg PT DT).Sel → Prop}
    {HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {carries : Fin R₀.signature.coupons → Bool} {isIslandC : CExpr R₀.signature → Bool}
    {Qt Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop} (trLabel : ℕ) (Ir : ℕ → DecoSel RT RT.Perms)
    (W : TDWalkLaws T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T R₀.readerCount hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel R₀.readerCount un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (SL : LiftedSelLaws T.σ act (T.moveSel R₀.readerCount hreaders)
      (RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount)
      (T.outSelL R₀.readerCount hreaders couponOutL))
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
          Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (OI : CExpr R₀.signature → List (Fin d) → ℕ → H → (AR).Sel → Prop)
    (hOIc : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AR).Sel),
      OI (.comp f g) y off ρ σ → OI f (y.take (nVars f)) off ρ σ ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ σ))
    (hOIt : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AR).Sel),
      OI (.tensor f g) y off ρ σ →
      OI f (y.take (nVars f)) off (permLift (outP g) ρ)
          ((AR).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            ((AR).take (inLen ws f) σ)) ∧
        OI g (y.drop (nVars f)) (off + nWord f) ρ ((AR).drop (inLen ws f) σ))
    (hout : ∀ c : CExpr R₀.signature, IsLeafC c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr (decoAlg PT DT) Or c off) →
        ∀ (σ : (AR).Sel) (tu : List (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))), (AR).den σ = tu →
          tu.map Sigma.fst = E.1 → OI c y off ρ σ →
          (AR).den (HoutL c y off ρ σ) = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu)
    (couponLetters : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (tableFlow : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H)
      (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
      tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ (q : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.cap q) = some (E, ps) →
        E.1 = (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords X letterCup ws c)
    (hact : ∀ g, act 1 g = g)
    (hOIw : ∀ (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (AR).Sel),
      TDWalkC T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo
        c y off ρ h s σ → OI c y off ρ ((AR).move h (permLift (inProgram c) ρ) σ))
    (hcapL : ∀ (q : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Qb (.cap q) y off ρ →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws (.cap q) = some (E, ps) →
        SelWord.letters (DecoSel.den PT DT (Or off)) = T.word E.1 (leftLift T.σ E.1 ρ))
    (hcapR : ∀ (q : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Qb (.cap q) y off ρ →
      turnCoords X letterCup ws (.cap q) ≠ [] ∨ portWordAt ws q = [])
    (hIr : ∀ (l : ℕ) (s t : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H), Qb (.table l s t) y off ρ → l = trLabel →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        SelWord.letters (DecoSel.den PT DT (Ir off)) = T.word E.1 (leftLift T.σ E.1 ρ)) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
        RT.LiftConsistentNode lawsT T.dim T.σ (T.passage lawsT) mat B act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp (decoAlg PT DT) Or Q c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr (decoAlg PT DT) Or c off) →
        ∀ (h : RT.Perms) (s : H) (σ : (AR).Sel),
          TDWalkC T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb
            Qo c y off ρ h s σ →
          LiftedLetters.StrandCompatibleCL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
            c y
            (oracleTurns hr (decoAlg PT DT) Or c off) ((AR).den ((AR).move h (permLift (inProgram c) ρ) σ)) →
          LiftedLetters.FlowInputsL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
            (fun k => untypeSel R₀.readerCount un hun (DecoSel.den PT DT (Ir k))) ρ c y
            (oracleTurns hr (decoAlg PT DT) Or c off) off ((AR).den ((AR).move h (permLift (inProgram c) ρ) σ)) →
          EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel)
            (fun _ _ _ _ _ => True) T.σ c y off ρ h s σ
  | .occ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => trivial
  | .read _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => trivial
  | .select _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => trivial
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => trivial
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => trivial
  | .table l s₀ t₀, E, _, hE, ρ, _, y, off, _, _, _, _, h, _, σ, hJ, _, hinp => by
      intro _ hl
      obtain ⟨-, hQb, hLI⟩ := hJ
      have hTm : SelWord.letters (DecoSel.den PT DT ((AR).move h (permLift (inProgram (.table l s₀ t₀)) ρ) σ).1) =
          T.word E.1 (leftLift T.σ E.1 ρ) :=
        typedIn_move_relift T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram hrtL W.inP_eq
          h ρ hLI hE
      have key : (AR).den ((AR).move h (permLift (inProgram (.table l s₀ t₀)) ρ) σ) =
          untypeSel R₀.readerCount un hun (DecoSel.den PT DT (Ir off)) := hinp hl
      show DecoSel.den PT DT ((AR).move h (permLift (inProgram (.table l s₀ t₀)) ρ) σ).1 =
        SelWord.move 1⁻¹ (DecoSel.den PT DT (Ir off))
      rw [inv_one, SelWord.move_one]
      exact eq_of_untypeSel_eq T hreaders un hun hunlo hTm (hIr l s₀ t₀ y off ρ hQb hl hE) key
  | .cap q, E, _, hE, ρ, _, y, off, _, _, _, _, h, _, σ, hJ, hcomp, _ => by
      intro _
      obtain ⟨-, hQb, hLI⟩ := hJ
      have hTm : SelWord.letters (DecoSel.den PT DT ((AR).move h (permLift (inProgram (.cap q)) ρ) σ).1) =
          T.word E.1 (leftLift T.σ E.1 ρ) :=
        typedIn_move_relift T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram hrtL W.inP_eq
          h ρ hLI hE
      have hs := hcapL q y off ρ hQb hE
      show DecoSel.den PT DT ((AR).move h (permLift (inProgram (.cap q)) ρ) σ).1 =
        SelWord.move 1⁻¹ (DecoSel.den PT DT (Or off))
      rw [inv_one, SelWord.move_one]
      rcases hcapR q y off ρ hQb with hT | hnil
      · exact eq_oracle_of_compatL_cap T hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws code hr inProgram outP
          letterCup couponOutL tabC tabF q ρ y off _ hE (hcapX q hE) hT hcomp hs hTm
      · have hE1 : E.1 = [] := by rw [hcapX q hE, hnil]; rfl
        rw [hE1] at hs hTm
        rw [List.map_eq_nil_iff.mp hTm, List.map_eq_nil_iff.mp hs]
  | .comp f g, _, _, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, h, s, σ, hJ, hcomp, hinp => by
      show (if isIslandC (.comp f g) then
          EvenProg.FlowOutL code act inProgram outP ws (AR) HoutL (fun _ _ _ _ _ => True) (.comp f g) y off ρ
            ((AR).move h (permLift (inProgram (.comp f g)) ρ) σ)
        else if occReadNode carries f g then
          InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel (.comp f g) y
            off ρ h s σ
        else EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel)
            (fun _ _ _ _ _ => True) T.σ f (y.take (nVars f)) off ρ h s σ ∧
          EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel)
            (fun _ _ _ _ _ => True) T.σ g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ
              ((AR).move h (permLift (inProgram f) ρ) σ)))
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [ite_eq_left rfl]
          exact EvenProg.flowOutL_of code act inProgram outP ws (AR) HoutL (fun _ _ _ _ _ => True)
            (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
            (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) _ _ _ _ _ trivial
      | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases ho : occReadNode carries f g with
          | true =>
              rw [ite_eq_left rfl]
              exact fun _ => trivial
          | false =>
              rw [ite_eq_right Bool.false_ne_true]
              have hJfg := tdWalkC_comp (code := code) W hi ho hJ (1 : RT.Perms) (1 : H)
              by_cases hleg : occReadLeg carries f g = true
              · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
                have hlet := (tdWalkC_tensor W hJfg.2 (1 : RT.Perms) (1 : H)).1
                refine ⟨fun _ => trivial, ?_⟩
                show _ ∧ _ ∧ _
                exact ⟨hlet, fun _ => trivial, fun _ => trivial⟩
              · have hleg' : occReadLeg carries f g = false := by simpa using hleg
                obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
                obtain ⟨hcf, hcg, -⟩ := SL.cons_comp ρ e e' ℓ hc
                obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec _ ws f hf).2 hy
                have hw' := hw
                simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
                obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
                have nf : nVars f = pf.length := CExpr.length_varKinds _ ws f hf
                have nt : nTurns X ws letterCup f = turnLen wp f := by
                  show (wordCoords ws X (turnCoords X letterCup ws) f).length = _
                  rw [← wordCoords_congr_wp X ws hwp f, length_wordCoords]
                have hta := oracleTurns_arms hr f off hfit.1 (oracleTurns hr (decoAlg PT DT) Or g (off + nWord f))
                have hinc : permLift (inProgram (.comp f g)) ρ = permLift (inProgram f) ρ := by
                  rw [W.inP_eq _ hE, W.inP_eq f hf]
                rw [hinc] at hcomp hinp
                have hcomp' := hcomp
                simp only [LiftedLetters.StrandCompatibleCL, ho, hleg', Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  oracleTurns] at hcomp'
                rw [nt, hta.1, hta.2] at hcomp'
                have hinp' := hinp
                simp only [LiftedLetters.FlowInputsL, ho, Bool.false_eq_true, ↓reduceIte, oracleTurns] at hinp'
                rw [nt, hta.1, hta.2] at hinp'
                rw [nf]
                rw [nf] at hJfg hcomp' hinp'
                obtain ⟨hJf, hJg⟩ := hJfg
                have hlf : ((AR).den ((AR).move h (permLift (inProgram f) ρ) σ)).map Sigma.fst = u := by
                  rw [map_den_move]
                  exact hJf.2.2 hf
                have hK2 := den_outOL_eq_flowCL T hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws code hr hrL
                  inProgram outP letterCup couponOutL tabF SL W.inP_eq W.outP_eq htop hwb OI hOIc hOIt hout couponLetters
                  tableFlow hcupX hwp f hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf _ hlf (hOIw f _ off ρ h s σ hJf)
                have hm1 : ∀ τ : (AR).Sel, (AR).den ((AR).move 1 (permLift (inProgram g) ρ) τ) = (AR).den τ := fun τ => by
                  rw [(AR).den_move, LiftedLetters.moveSel_one]
                refine ⟨flowIL_inputs trLabel Ir W hrtL SL htop hwb OI hOIc hOIt hout couponLetters tableFlow hcupX
                  hcapX hwp hact hOIw hcapL hcapR hIr f hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf h s σ hJf hcomp'.1 hinp'.1,
                  ?_⟩
                refine flowIL_inputs trLabel Ir W hrtL SL htop hwb OI hOIc hOIt hout couponLetters tableFlow hcupX
                  hcapX hwp hact hOIw hcapL hcapR hIr g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg 1 1 _ hJg ?_ ?_
                · rw [hm1, hK2]
                  exact hcomp'.2
                · rw [hm1, hK2]
                  exact hinp'.2
  | .tensor f g, _, _, hE, ρ, ℓ, y, off, hc, hy, hfit, hw, h, s, σ, hJ, hcomp, hinp => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, rfl⟩ := expandVars_tensor_inv hE
      obtain ⟨hcf, hcg, -⟩ := SL.cons_tensor ρ e e' ℓ hc
      obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec _ ws f hf).2 hy
      have hw' := hw
      simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
      obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
      have nf : nVars f = pf.length := CExpr.length_varKinds _ ws f hf
      have hlen : inLen ws f = u.length := (inLen_spec _ ws f hf).symm
      have nt : nTurns X ws letterCup f = turnLen wp f := by
        show (wordCoords ws X (turnCoords X letterCup ws) f).length = _
        rw [← wordCoords_congr_wp X ws hwp f, length_wordCoords]
      have hpg : permLift (outP g) ρ = leftLift T.σ v' ρ := by rw [W.outP_eq g hg]; rfl
      have hlt : (permLift (inProgram f) (permLift (outP g) ρ))⁻¹ * permLift (inProgram (.tensor f g)) ρ =
          permTwist (inProgram g) (outP g) ρ := by
        rw [W.inP_eq _ hE, W.inP_eq f hf, W.inP_eq g hg]
        simp only [permTwist, permLift, wordPerm_append]
        group
      have hσu : ((AR).den σ).map Sigma.fst = u ++ u' := hJ.2.2 hE
      have hlg : wordPerm T.σ (TSel.letters (((AR).den σ).take (inLen ws f))) * permLift (inProgram (.tensor f g)) ρ =
          permLift (inProgram g) ρ := by
        have e₀ : TSel.letters (((AR).den σ).take (inLen ws f)) = u := by
          rw [TSel.letters_take, hlen]
          show (((AR).den σ).map Sigma.fst).take u.length = u
          rw [hσu, List.take_left' rfl]
        rw [e₀, W.inP_eq _ hE, W.inP_eq g hg]
        exact wordPerm_mul_leftLift_append T.σ u u' ρ
      have hta := oracleTurns_arms hr f off hfit.1 (oracleTurns hr (decoAlg PT DT) Or g (off + nWord f))
      have hcomp' := hcomp
      simp only [LiftedLetters.StrandCompatibleCL, oracleTurns] at hcomp'
      rw [nt, hta.1, hta.2] at hcomp'
      have hinp' := hinp
      simp only [LiftedLetters.FlowInputsL, oracleTurns] at hinp'
      rw [nt, hta.1, hta.2] at hinp'
      have e₁ : (AR).den ((AR).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ *
              act (permTwist (inProgram g) (outP g) ρ) h)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((AR).take (inLen ws f) σ)) =
          T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ))
            (((AR).den ((AR).move h (permLift (inProgram (.tensor f g)) ρ) σ)).take (inLen ws f)) := by
        rw [(AR).den_move, (AR).den_take, (AR).den_move, ← LiftedLetters.moveSel_take,
          LiftedLetters.moveSel_moveSel T R₀.readerCount hreaders hS _ _ _ _ _ _ hlt]
      have e₂ : (AR).den ((AR).move h (permLift (inProgram g) ρ) ((AR).drop (inLen ws f) σ)) =
          ((AR).den ((AR).move h (permLift (inProgram (.tensor f g)) ρ) σ)).drop (inLen ws f) := by
        rw [(AR).den_move, (AR).den_drop, (AR).den_move, LiftedLetters.moveSel_drop, hlg]
      have hJt := tdWalkC_tensor W hJ
        (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
        (permTwist (inProgram g) (outP g) ρ * s)
      show wordPerm T.σ ((((AR).den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
        EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel)
            (fun _ _ _ _ _ => True) T.σ f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) ((AR).take (inLen ws f) σ) ∧
          EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (InputW T R₀.readerCount hreaders un hun act PT DT hunlo hS hcons lo P hrtD inProgram Or Ir trLabel)
            (fun _ _ _ _ _ => True) T.σ g (y.drop (nVars f)) (off + nWord f) ρ h s ((AR).drop (inLen ws f) σ)
      refine ⟨hJt.1, ?_, ?_⟩
      · rw [nf] at hJt e₁ ⊢
        rw [nf] at hcomp' hinp'
        rw [hpg] at hJt e₁ hcomp' hinp' ⊢
        refine flowIL_inputs trLabel Ir W hrtL SL htop hwb OI hOIc hOIt hout couponLetters tableFlow hcupX hcapX hwp
          hact hOIw hcapL hcapR hIr f hf _ ℓ.2.1 _ off hcf hyf hfit.1 hwf _ _ _ ?_ ?_ ?_
        · exact hJt.2.1
        · rw [e₁]; exact hcomp'.1
        · rw [e₁]; exact hinp'.1
      · rw [nf] at hJt ⊢
        rw [nf] at hcomp' hinp'
        refine flowIL_inputs trLabel Ir W hrtL SL htop hwb OI hOIc hOIt hout couponLetters tableFlow hcupX hcapX hwp
          hact hOIw hcapL hcapR hIr g hg ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg h s _ hJt.2.2 ?_ ?_
        · rw [e₂]; exact hcomp'.2
        · rw [e₂]; exact hinp'.2

end WalkL

end SymPlGH.Record.Direct
