module

public import SymPlGH.Even.Direct.TD.TDKfOutputs
public import SymPlGH.Even.Direct.TD.TDGateLegs
public import SymPlGH.Even.Direct.TD.TDStripMid
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripVal

/-!
# The strip outputs of the island cores as a program

Lemma 14.37 (for every node of the decorated word the effect on a normalised
incoming direction is stored, memoised by node), at the lifts of the letters (Lemmas 14.34 and 14.37: the strips
read by reference, with no expansion into letters of the long words, the strip update
cached by decorated address).

The output of a strip entry of an island core on its oracle value, the pair `x y` of the two runs of the strip node,
each followed by the empty word as the table split by the kinds of the word nodes gives them (`stripOutT`), is
`x (mid y)`: the two halves by their tokens and the part of the output between them as one literal. On the first slots
of the typed leg that part is the first slots of the typed leg at the lift after the strip word
(`RouteIslandC.mid_typedStrip_firstSlotSel`): the untyped input typed again at that lift
(`selWord_untypeSel_firstSlotSel`). At any selected word of the typed leg that part is the typed leg at the lift after
the strip word with the slots of the input, its right rail opened again at its first slot when the word is not empty
(`stripMid`, `RouteIslandC.mid_typedStrip` under the gate law `GateMid`). The lift after the strip word is the
permutation of the first run, which the annotation of its token carries (`tokPermA`, `TabReads`), times the right
lift, and the word is empty when the first run is. So the program of the strips (`stripOP`) reads the six oracle tokens
of the two halves, the permutation and the length of the first run, the right lift and the untyped input, changes the
slots and types the input at the lift after the word by a finite table on inputs of bounded length (`midTabProgram`), and
annotates the nine tokens (`stripOP_run_pair`). At a strip entry of the island cores of the route this is the output
of the typed image of the entry kept on the oracle value (`RouteIslandC.stripOP_run` on first slots,
`RouteIslandC.stripOP_run_sel` at every selected input). The strip labels are a finite table over the labels of the
core list (`stripLP`, `stripLP_run`, `routeStripLP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensOf_getD)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  NoDupRef SubAt litTok refTok catTok listsUpTo mem_listsUpTo table_run_of_not_mem)

/-! ## The strip labels -/

section Labels

/-- **The strip labels as a program**: a fixed finite table over a list of labels. -/
def stripLP (labs : List ℕ) (stripL : ℕ → Bool) : Program ℕ Bool NB BB :=
  fixedFiniteValueTableProgram NB BB labs stripL false

/-- **The program of the strip labels reads the strip labels** when every strip label is listed. -/
theorem stripLP_run (labs : List ℕ) (stripL : ℕ → Bool) (h : ∀ l, stripL l = true → l ∈ labs) (l : ℕ) :
    (stripLP labs stripL).run l = stripL l := by
  by_cases hl : l ∈ labs
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hl
  · rw [stripLP, table_run_of_not_mem _ _ _ _ _ _ hl]
    cases h' : stripL l with
    | false => rfl
    | true => exact absurd (h l h') hl

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- **The strip labels of the route as a program** (`hstripLP` at the route): the table of the strip labels of the core
kinds over the labels of the core list. -/
def routeStripLP : Program ℕ Bool NB BB :=
  stripLP ((coreList T lab).map Prod.fst) (coreStripL (routeCoreOf T lab))

/-- Running the program `routeStripLP T lab` on `l` returns `coreStripL (routeCoreOf T lab) l`. -/
theorem routeStripLP_run (l : ℕ) : (routeStripLP T lab).run l = coreStripL (routeCoreOf T lab) l := by
  refine stripLP_run _ _ (fun l' hl' => ?_) l
  unfold coreStripL at hl'
  split at hl'
  · rename_i k hk
    exact List.mem_map.mpr ⟨(l', .sl k), coreKindAt_mem hk, rfl⟩
  · exact absurd hl' Bool.false_ne_true

end Labels

/-! ## First slots typed again -/

section Retype

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (hpos : ∀ a, 0 < RT.readerCount a)

end Retype

/-! ## The program of the strips -/

section Program

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (KI : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- The keys of the table of the middles: the untyped inputs of at most `KI` letters at every lift, with the test of a
nonempty strip word. -/
def midKeys : List ((TSel readers × H) × Bool) :=
  (listsUpTo (Finset.univ : Finset (Σ a : Fin R₀.letters, Fin (readers a))).toList KI).flatMap fun s =>
    (Finset.univ : Finset H).toList.flatMap fun l => [((s, l), false), ((s, l), true)]

/-- **The table of the middles of the strips**: an untyped input, its right rail opened again after a nonempty strip
word (`railReset`), typed from a lift. -/
def midTabProgram : Program ((TSel readers × H) × Bool) (SelWord RT)
    (prodBitEncoding (prodBitEncoding (listBitEncoding (EvenProg.slotLBits R₀.letters readers)) (liftBits H)) BB)
    EvenProg.swBits :=
  fixedFiniteValueTableProgram _ _ (midKeys readers KI)
    (fun x => T.selWord readers hreaders (if x.2 then railReset readers x.1.1 else x.1.1) x.1.2) []

omit [DecidableEq H] in
/-- Under `hs`, running the program `midTabProgram T readers hreaders KI` on `((s, l), b)` returns
`T.selWord readers hreaders (if b then railReset readers s else s) l`. -/
theorem midTabProgram_run [DecidableEq H] (s : TSel readers) (hs : s.length ≤ KI) (l : H) (b : Bool) :
    (midTabProgram T readers hreaders KI).run ((s, l), b) =
      T.selWord readers hreaders (if b then railReset readers s else s) l := by
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  simp only [midKeys, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨s, mem_listsUpTo _ KI s hs (fun x _ => Finset.mem_toList.mpr (Finset.mem_univ x)), l,
    Finset.mem_toList.mpr (Finset.mem_univ l), ?_⟩
  cases b <;> simp

/-- **The output of a strip on its strip value**: the literal `mid` between the two halves of the value. -/
def stripValMid (k j : ℕ) (g : RT.Perms) (bb : Bool) (j' : ℕ) (g' : RT.Perms) (bb' : Bool) (mid : SelWord RT) :
    DecoSel RT RT.Perms :=
  if k = 0 then .cat (.lit []) (.cat (.lit mid) (.cat (.ref j g bb) (.cat (.ref j' g' bb') (.lit []))))
  else .cat (.cat (.ref j g bb) (.lit [])) (.cat (.lit mid) (.cat (.ref j' g' bb') (.lit [])))

/-- **The output of a strip entry of an island core on its oracle value, as a program** (Lemmas 14.34 and 14.37):
on a strip value (`stripVal`), the tokens of its first half, the input typed at the lift after the
first token as one literal, the tokens of its second half and two concatenation tokens, annotated at the table of the
environment; the first token is a nonempty run exactly when the node is not empty. -/
def stripOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  let ot := wOrTP Tb LB Gl R₀ d
  let tx : Program (EL × FRL) (Tok RT) FBL (EvenProg.tokBits RT) := EvenProg.getDP (constant _ NB 0) ot (litTok [])
  let tk : ℕ → Program (EL × FRL) (Tok RT) FBL (EvenProg.tokBits RT) := fun i =>
    EvenProg.getDP (constant _ NB i) ot (litTok [])
  let perm : Program (EL × FRL) H FBL (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((annTokProgram T un).comp (tx.fanout (wTabProgram Tb LB Gl R₀ d))))
  let lam : Program (EL × FRL) H FBL (liftBits H) := mulHProgram.comp (perm.fanout (wRhoProgram Tb LB Gl R₀ d))
  let sIn : Program (EL × FRL) (TSel readers) FBL (listBitEncoding (EvenProg.slotLBits R₀.letters readers)) :=
    (tdDenLP Tb LB Gl R₀ d readers un hun (EvenProg.slotLBits R₀.letters readers) KI).comp
      ((projectFirst _ _).fanout (wXsProgram Tb LB Gl R₀ d))
  let lens : Program (EL × FRL) (List ℕ) FBL LNB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
      ((projectFirst _ _).comp ((EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp (projectFirst _ _))))))
  let nz : Program (EL × FRL) Bool FBL BB :=
    ifProgram (EvenProg.isNatProgram (EvenProg.tokLenP.comp (lens.fanout tx)) 0) (constant _ BB false) (constant _ BB true)
  let mid : Program (EL × FRL) (SelWord RT) FBL EvenProg.swBits :=
    (midTabProgram T readers hreaders KI).comp ((sIn.fanout lam).fanout nz)
  let midTok : Program (EL × FRL) (Tok RT) FBL (EvenProg.tokBits RT) :=
    EvenProg.mkTok (constant _ NB 0) mid (constant _ NB 0) (constant _ EvenProg.permsBits default) (constant _ BB false)
  let catT : Program (EL × FRL) (Tok RT) FBL (EvenProg.tokBits RT) := constant _ (EvenProg.tokBits RT) catTok
  let outN : Program (EL × FRL) (List (Tok RT)) FBL (EvenProg.termBits RT) :=
    EvenProg.consP tx (EvenProg.consP (tk 1) (EvenProg.consP (tk 2) (EvenProg.consP midTok (EvenProg.consP (tk 3)
      (EvenProg.consP (tk 4) (EvenProg.consP (tk 5) (EvenProg.consP catT (EvenProg.singleProgram catT))))))))
  let outE : Program (EL × FRL) (List (Tok RT)) FBL (EvenProg.termBits RT) :=
    EvenProg.consP tx (EvenProg.consP midTok (EvenProg.consP (tk 1) (EvenProg.consP (tk 2) (EvenProg.consP (tk 3)
      (EvenProg.consP (tk 4) (EvenProg.consP (tk 5) (EvenProg.consP catT (EvenProg.singleProgram catT))))))))
  wAnnProgram Tb LB Gl R₀ d T un (ifProgram nz outN outE)

/-- **The program of the strips on a strip value** outputs the annotated tokens of the value with the input, its right
rail opened again when the node is not empty (`stripMid`), typed at the lift after the first run, between its halves
(Lemmas 14.34 and 14.37): when the base carries the oracle tokens, the context and the slot data,
and the input is short. -/
theorem stripOP_run_pair {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (Or : ℕ → DecoSel RT RT.Perms) (e : EL) (hctx : e.2.2.1.1.1 = (PT, lens, vals))
    (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (t p yv off : ℕ) (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) {j j' : ℕ} {g g' : RT.Perms}
    {bb bb' : Bool} (hOr : Or off = stripVal (PT.len j) j g bb j' g' bb')
    (st : LiftSt H RT.Perms) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (hIlen : (DecoSel.den PT DT σ).length ≤ KI) :
    (stripOP Tb LB Gl d T readers hreaders un hun KI).run (e, (t, p, yv, off, st, encTyped T un e.2.1.2 σ)) =
      encTyped T un e.2.1.2 (stripValMid (PT.len j) j g bb j' g' bb' (T.selWord readers hreaders
        (stripMid readers (PT.len j) (untypeSel readers un hun (DecoSel.den PT DT σ)))
          ((if PT.len j = 0 then 1 else tokPermA T un e.2.1.2 (refTok j g bb)) * st.1))) := by
  have htl : EvenProg.tokLen lens (refTok j g bb) = PT.len j := by
    rw [show lens = lensOf PT from hfits.1]
    show (if (1 : ℕ) = 0 then ([] : SelWord RT).length else if (1 : ℕ) = 1 then (lensOf PT).getD j 0
      else if (1 : ℕ) = 3 then 2 * (lensOf PT).getD j 0 else 0) = _
    simp only [Nat.one_ne_zero, ↓reduceIte]
    exact lensOf_getD PT j
  have htl0 : EvenProg.tokLen lens (litTok ([] : SelWord RT)) = 0 := rfl
  have hin := tdDenLP_run Tb LB Gl R₀ d T readers un hun hks PT DT lens vals e hctx hfits hsl e.2.1.2 σ hσ KI hIlen
    (EvenProg.slotLBits R₀.letters readers)
  have hlen : (untypeSel readers un hun (DecoSel.den PT DT σ)).length ≤ KI := by
    simp only [untypeSel, List.length_map]
    exact hIlen
  by_cases h0 : PT.len j = 0
  · have htoks : EvenProg.otAt e.2.2.2.2.1 off =
        [litTok [], refTok j g bb, refTok j' g' bb', litTok [], catTok, catTok, catTok] := by
      rw [hturns, hOr]
      simp only [stripVal, h0, ↓reduceIte]
      rfl
    simp only [stripOP, wAnnProgram_run, EvenProg.consP_run, EvenProg.singleProgram_run, EvenProg.getDP_run, constant_run,
      wOrTP_run, htoks, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, annTokProgram_run, wTabProgram,
      EvenProg.elTabProgram_run, mulHProgram_run, wRhoProgram_run, EvenProg.mkTok_run, wXsProgram_run, hin,
      midTabProgram_run T readers hreaders KI _ hlen, ifProgram_run, EvenProg.isNatProgram_run, EvenProg.tokLenP_run,
      EvenProg.elBaseProgram_run, hctx, List.getD_cons_zero, htl0]
    simp only [stripValMid, stripMid, h0, decide_true, ↓reduceIte]
    rfl
  · have htoks : EvenProg.otAt e.2.2.2.2.1 off =
        [refTok j g bb, litTok [], catTok, refTok j' g' bb', litTok [], catTok, catTok] := by
      rw [hturns, hOr]
      simp only [stripVal, h0, ↓reduceIte]
      rfl
    simp only [stripOP, wAnnProgram_run, EvenProg.consP_run, EvenProg.singleProgram_run, EvenProg.getDP_run, constant_run,
      wOrTP_run, htoks, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, annTokProgram_run, wTabProgram,
      EvenProg.elTabProgram_run, mulHProgram_run, wRhoProgram_run, EvenProg.mkTok_run, wXsProgram_run, hin,
      midTabProgram_run T readers hreaders KI _ hlen, ifProgram_run, EvenProg.isNatProgram_run, EvenProg.tokLenP_run,
      EvenProg.elBaseProgram_run, hctx, List.getD_cons_zero, htl]
    simp only [stripValMid, stripMid, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

variable {T un}
variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)

omit [Fintype H] [DecidableEq H] in
/-- **At a hit of the typed image the output of an entry kept on a pair of runs is the pair around its middle**: the
literal between the runs is the part of the output selected word between them. -/
theorem kfOutST_pair {PT : DecoProgram} {DT : DecoReading RT} {l : ℕ} {u v : Word}
    {e₀ : OExpr R₀.signature (u.map lo₀) (v.map lo₀)} (he₀ : table₀ l u v = some e₀) (hU : Expr.Untwisted T.σ e₀)
    (ρ : H) {d' : ℕ} {τ : List (Fin d')}
    {ℓ : Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e₀ hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) τ = some ℓ) (x y : DecoSel RT RT.Perms)
    (σ σo : DecoSel RT RT.Perms) (hσo : σo = .cat x y) (mid : SelWord RT)
    (hmid : ((outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ (DecoSel.den PT DT σ)).drop
      (DecoSel.len PT x)).take ((outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ
        (DecoSel.den PT DT σ)).length - DecoSel.len PT x - DecoSel.len PT y) = mid) :
    kfOutST laws T PT DT I lo₀ table₀ couponOut l u v ρ τ σo σ = .cat x (.cat (.lit mid) y) := by
  subst hσo
  unfold kfOutST
  rw [he₀]
  dsimp only
  simp only [hU, ↓reduceDIte, hℓ, stripOutT]
  exact congrArg (fun z => DecoSel.cat x (DecoSel.cat (DecoSel.lit z) y)) hmid

/-- **The program of the strips computes the output of a strip entry kept on its oracle value**
(Lemmas 14.34 and 14.37): at a frame whose oracle value is the strip value of two runs of `m` letters and at which the
typed image of the entry has labels at the slots, when the part of the output of the typed image between the two runs
is the input, its right rail opened again after a nonempty run (`stripMid`), typed at the lift after the first run. -/
theorem stripOP_run_strip {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (Or : ℕ → DecoSel RT RT.Perms) (e : EL) (hctx : e.2.2.1.1.1 = (PT, lens, vals))
    (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (t p yv off : ℕ) (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) {j j' : ℕ} {g g' : RT.Perms}
    {bb bb' : Bool} (hOr : Or off = stripVal (PT.len j) j g bb j' g' bb')
    (st : LiftSt H RT.Perms) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (hIlen : (DecoSel.den PT DT σ).length ≤ KI) {l : ℕ} {u v : Word}
    {e₀ : OExpr R₀.signature (u.map lo₀) (v.map lo₀)} (he₀ : table₀ l u v = some e₀) (hU : Expr.Untwisted T.σ e₀)
    {d' : ℕ} {τ : List (Fin d')} {ℓ : Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I st.1 e₀ hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I st.1 e₀ hU) τ = some ℓ) {m k : ℕ}
    (hj : PT.len j = m) (hj' : PT.len j' = m) (hperm0 : m = 0 → tokPermA T un e.2.1.2 (refTok j g bb) = 1)
    (hlen : (outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).length = m + (k + m))
    (hmid : ((outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).drop m).take k =
      T.selWord readers hreaders (stripMid readers m (untypeSel readers un hun (DecoSel.den PT DT σ)))
        (tokPermA T un e.2.1.2 (refTok j g bb) * st.1)) :
    (stripOP Tb LB Gl d T readers hreaders un hun KI).run (e, (t, p, yv, off, st, encTyped T un e.2.1.2 σ)) =
      encTyped T un e.2.1.2 (kfOutST laws T PT DT I lo₀ table₀ couponOut l u v st.1 τ (Or off) σ) := by
  rw [stripOP_run_pair Tb LB Gl d T readers hreaders un hun KI Or e hctx hfits hsl hks t p yv off hturns hOr st σ hσ
    hIlen]
  by_cases hm : m = 0
  · have h0 : PT.len j = 0 := hj.trans hm
    have h0' : PT.len j' = 0 := hj'.trans hm
    have hOr' : Or off = .cat (.lit []) (.cat (.ref j g bb) (.cat (.ref j' g' bb') (.lit []))) := by
      rw [hOr]
      simp only [stripVal, h0, ↓reduceIte]
    rw [kfOutST_pair I lo₀ table₀ couponOut he₀ hU st.1 hℓ _ _ σ (Or off) hOr'
      (T.selWord readers hreaders (stripMid readers (PT.len j) (untypeSel readers un hun (DecoSel.den PT DT σ)))
        (1 * st.1)) (by
      show ((outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).drop 0).take
        ((outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).length - 0 -
          (PT.len j + (PT.len j' + 0))) = _
      rw [h0, h0', hlen, hm, show 0 + (k + 0) - 0 - (0 + (0 + 0)) = k by omega]
      rw [hm] at hmid
      rw [hmid, hperm0 hm])]
    simp only [stripValMid, h0, ↓reduceIte]
  · have h0 : PT.len j ≠ 0 := fun h => hm (hj.symm.trans h)
    have hOr' : Or off = .cat (.cat (.ref j g bb) (.lit [])) (.cat (.ref j' g' bb') (.lit [])) := by
      rw [hOr]
      simp only [stripVal, h0, ↓reduceIte]
    rw [kfOutST_pair I lo₀ table₀ couponOut he₀ hU st.1 hℓ _ _ σ (Or off) hOr'
      (T.selWord readers hreaders (stripMid readers (PT.len j) (untypeSel readers un hun (DecoSel.den PT DT σ)))
        (tokPermA T un e.2.1.2 (refTok j g bb) * st.1)) (by
      show ((outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).drop (PT.len j)).take
        ((outSel couponOut (LiftedLetters.typedImage I st.1 e₀ hU) ℓ (DecoSel.den PT DT σ)).length - PT.len j -
          PT.len j') = _
      rw [hj, hj', hlen, show m + (k + m) - m - m = k by omega]
      exact hmid)]
    simp only [stripValMid, h0, ↓reduceIte]

end Program

/-! ## The strips of the island cores of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  {Mt : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < Mt.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (Tb : EvenTables Mt hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)) (hB1 : B 1 = 1)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
  (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj))
  (hco : ∀ k g, couponOut k g (firstSlotSel (TD.datum f conj) hpos ((TD.datum f conj).signature.input k)) =
    firstSlotSel (TD.datum f conj) hpos ((TD.datum f conj).signature.output k))
  (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a) (KI : ℕ)

include couponLetters hunlo in
/-- **The program of the strips computes the output of a strip entry of an island core of the route kept on its
oracle value at every selected input** (Lemmas 14.34 and 14.37; the hypothesis `hstripO` of
`tabOPK_tabO`): as `stripOP_run`, at a frame whose input is any selected word of the typed leg, under the gate law of
the strips (`GateMid`: the left rail and the leg port pass the letters, the right rail is opened again by its cup). -/
theorem stripOP_run_sel (hgm : D.GateMid I couponOut readers hreaders un hun) (hKI : D.K ≤ KI)
    (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) {PT : DecoProgram}
    {DT : DecoReading (TD.datum f conj)} {lens : List ℕ} {vals : List (TD.datum f conj).Perms} {Ks : ℕ}
    (Or : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) (en : WEnvL Tb Gl (C.datum f conj) (Equiv.Perm V) d)
    (hctx : en.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, en.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (htab : TabReads (routeLifted TD f conj s) un PT DT en.2.1.2) {ws : WordProgram} {l : ℕ} {a b : ℕ × Bool}
    (hl : D.stripL l = true)
    {e₀ : OExpr (C.datum f conj).signature ((portWordAt ws a).map C.lo) ((portWordAt ws b).map C.lo)}
    (he₀ : table l (portWordAt ws a) (portWordAt ws b) = some e₀) (hU : Expr.Untwisted (routeLifted TD f conj s).σ e₀)
    {W : List (Fin (C.datum f conj).letters)} (hW : D.stripOf l (portWordAt ws a) (portWordAt ws b) = some W)
    (t p yv off : ℕ) (hturns : EvenProg.otAt en.2.2.2.2.1 off = (Or off).tokens) {j j' : ℕ}
    {g g' : (TD.datum f conj).Perms} {bb bb' : Bool}
    (hOr : Or off = stripVal W.length j g bb j' g' bb')
    (hj : PT.len j = W.length) (hj' : PT.len j' = W.length) (ρ t' : Equiv.Perm V)
    (hOrL : SelWord.letters (DecoSel.den PT DT (Or off)) = ((routeLifted TD f conj s).word W ρ).map D.tdFar ++
      (((routeLifted TD f conj s).word W ρ).map D.tdDual).reverse)
    {ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I ρ e₀ hU)}
    (hℓ : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
      some ℓ)
    (σ : DecoSel (TD.datum f conj) (TD.datum f conj).Perms) (hσ : NoDupRef σ)
    (hin : SelWord.letters (DecoSel.den PT DT σ) =
      (routeLifted TD f conj s).word ((portWordAt ws a).map C.lo) ρ) :
    (stripOP (R₀ := C.datum f conj) Tb LB Gl d (routeLifted TD f conj s) readers hreaders un hun KI).run
        (en, (t, p, yv, off, (ρ, 1, t'), encTyped (routeLifted TD f conj s) un en.2.1.2 σ)) =
      encTyped (routeLifted TD f conj s) un en.2.1.2 (kfOutST (R₀ := C.datum f conj) laws (routeLifted TD f conj s) PT
        DT I C.lo table couponOut l (portWordAt ws a) (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off)))
        (Or off) σ) := by
  have hc := (slotLabels_spec hℓ).1
  have hmid := D.mid_typedStrip hgm couponLetters hunlo hl he₀ hU hW ρ ℓ hc (DecoSel.den PT DT σ) hin
  obtain ⟨W₀, hWg, hst, hleg, hv₀, -⟩ := D.strip l (portWordAt ws a) (portWordAt ws b) e₀ hl he₀
  obtain rfl : W = W₀ := (Option.some.inj (hst.symm.trans hW)).symm
  have hlQ : (DecoSel.den PT DT σ).length ≤ KI := by
    have h := congrArg List.length hin
    simp only [SelWord.letters, List.length_map] at h
    rw [h, LiftedLetters.length_word]
    exact le_trans (D.K_leg _ hleg) hKI
  have hlet : SelWord.letters (outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ (DecoSel.den PT DT σ)) =
      (routeLifted TD f conj s).word ((portWordAt ws b).map C.lo)
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws b).map C.lo) ρ) :=
    letters_outSel couponLetters _ ℓ _ (hin.trans (congrArg _ (D.gateLaws.leftLift_leg hleg ρ).symm))
  have hvs : ((portWordAt ws b).map C.lo).length = W.length + (((portWordAt ws a).map C.lo).length + W.length) := by
    refine (congrArg List.length hv₀).symm.trans ?_
    rw [innerPort_fixed _ (fun a' => D.gateLaws.fix a' ((portWordAt ws a).map C.lo) hleg) W]
    simp only [List.length_append, List.length_map, List.length_reverse]
    exact congrArg (fun n => W.length + (n + W.length)) (List.length_map _)
  have hlen : (outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ (DecoSel.den PT DT σ)).length =
      W.length + (((portWordAt ws a).map C.lo).length + W.length) := by
    rw [← List.length_map Sigma.fst]
    exact ((congrArg List.length hlet).trans (LiftedLetters.length_word _ _ _)).trans hvs
  have hx : SelWord.letters (DecoSel.den PT DT (.ref j g bb)) = (routeLifted TD f conj s).word W ρ := by
    have hlx' : (DecoSel.den PT DT (.ref j g bb)).length = W.length := by
      rw [← DecoSel.len_eq PT DT]
      exact hj
    have hW' : (((routeLifted TD f conj s).word W ρ).map D.tdFar).length = W.length := by
      rw [List.length_map]
      exact LiftedLetters.length_word _ _ _
    by_cases hW0 : W.length = 0
    · obtain rfl : W = [] := List.length_eq_zero_iff.mp hW0
      rw [hW0] at hlx'
      rw [List.length_eq_zero_iff.mp hlx']
      rfl
    have hOr' : Or off = .cat (.cat (.ref j g bb) (.lit [])) (.cat (.ref j' g' bb') (.lit [])) := by
      rw [hOr]
      simp only [stripVal, hW0, ↓reduceIte]
    have h := congrArg (List.take W.length) hOrL
    rw [hOr', DecoSel.den_cat, DecoSel.den_cat, show DecoSel.den PT DT (.lit ([] : SelWord (TD.datum f conj))) = []
      from rfl, List.append_nil, SelWord.letters, List.map_append,
      List.take_left' (by rw [List.length_map, hlx']), List.take_left' hW'] at h
    exact h.trans (D.gateLaws.map_farOf_word W hWg ρ)
  have hperm : tokPermA (routeLifted TD f conj s) un en.2.1.2 (refTok j g bb) =
      wordPerm (routeLifted TD f conj s).σ W := by
    refine (htab j g bb).trans ?_
    unfold selPerm
    rw [hx]
    exact congrArg _ (map_un_word _ un hunlo W ρ)
  have hmid' : ((outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ (DecoSel.den PT DT σ)).drop W.length).take
      ((portWordAt ws a).map C.lo).length = (routeLifted TD f conj s).selWord readers hreaders
        (stripMid readers W.length (untypeSel readers un hun (DecoSel.den PT DT σ)))
          (tokPermA (routeLifted TD f conj s) un en.2.1.2 (refTok j g bb) * ρ) := by
    rw [hperm]
    exact hmid
  exact stripOP_run_strip (R₀ := C.datum f conj) (T := routeLifted TD f conj s) (un := un) Tb LB Gl d readers
    hreaders hun KI I C.lo table couponOut Or en hctx hfits hsl hks t p yv off hturns (hOr.trans (by rw [hj]))
    (ρ, 1, t') σ hσ hlQ he₀ hU
    hℓ hj hj' (fun h0 => hperm.trans
      ((congrArg (wordPerm (routeLifted TD f conj s).σ) (List.length_eq_zero_iff.mp h0)).trans rfl)) hlen hmid'

end RouteIslandC

end Route

end SymPlGH.Record.Direct
