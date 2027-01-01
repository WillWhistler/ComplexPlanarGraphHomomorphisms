module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramLocal

/-!
# The tokens of an event of a detached tree as a program (Section 14.10)

`evTokPs` computes the tokens of an event at its counter (`PlusCatalogue.evToks`): an equality tensor of three legs, a
listed readout with its absorbed crossings, the front and the back of a crossing, the join of two further legs, fixed
tokens; the pieces at the legs of the local tensors by a program of the legs. `asmEvsP` assembles the tokens of a list
of events on a stack of segments (`asmEvsP_run`, `PlusCatalogue.asmEvs`): every step grows the stack by at most the
size of its entry, so it is a program on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run)

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The tokens of a local tensor of the catalogue** with the pieces of the legs. -/
theorem tokens_occAt (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i j : ℕ)
    (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    (Cat.occAt ws leg i j k u v).map CExpr.tokens =
      (k.map Fin.val).map fun kk => wrapOccT (fun o a => (leg i j o a).tokens) (Cat.emptyAddr ws) kk u v := by
  cases k <;> simp [PlusCatalogue.occAt, tokens_wrapOcc]

variable {Cat} (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits)
  (iP : Program Y ℕ eY NB) (sP : Program Y Bool eY BB)
  (legT : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) TB)

section Lift

variable {Z : Type} {eZ : BitEncoding Z} (lift : Program Z Y eZ eY)

/-- The pieces at the legs of the local tensor `j` of the node, read in a context `Z` of `Y`. -/
def legAtP (jZ : Program Z ℕ eZ NB) : Program ((ℕ × Letter) × Z) (List CToken)
    (prodBitEncoding (prodBitEncoding NB PB) eZ) TB :=
  legT.comp (((iP.comp (lift.comp (projectSecond _ eZ))).fanout ((jZ.comp (projectSecond _ eZ)).fanout
    (entProgram _))).fanout (lift.comp (projectSecond _ eZ)))

@[simp] theorem legAtP_run (jZ : Program Z ℕ eZ NB) (o : ℕ) (a : Letter) (z : Z) :
    (legAtP iP legT lift jZ).run ((o, a), z) = legT.run ((iP.run (lift.run z), (jZ.run z, (o, a))), lift.run z) := by
  simp [legAtP]

end Lift

/-- A Boolean choice of two fixed values. -/
def boolC {Z : Type} {eZ : BitEncoding Z} {A : Type} {eA : BitEncoding A} (b : Program Z Bool eZ BB) (t f : A) :
    Program Z A eZ eA :=
  ifProgram b (constant eZ eA t) (constant eZ eA f)

@[simp] theorem boolC_run {Z : Type} {eZ : BitEncoding Z} {A : Type} {eA : BitEncoding A}
    (b : Program Z Bool eZ BB) (t f : A) (z : Z) :
    (boolC (eA := eA) b t f).run z = if b.run z then t else f := by
  unfold boolC; rw [ifProgram_run]; simp [constant_run]

/-! ## The tokens of one event -/

/-- The context of an event: its counter, the event, and the node. -/
abbrev EvZ (Y : Type) := (ℕ × Ev) × Y

section EvTok


/-- The lift of the node to the context of an event. -/
abbrev evLift : Program (EvZ Y) Y (prodBitEncoding (prodBitEncoding NB evBits) eY) eY := projectSecond _ eY

/-- The counter of an event. -/
abbrev evCnt : Program (EvZ Y) ℕ (prodBitEncoding (prodBitEncoding NB evBits) eY) NB :=
  (projectFirst NB evBits).comp (projectFirst _ eY)

/-- The fields of the event. -/
abbrev evFld : Program (EvZ Y) (ℕ × List CToken × ℕ × ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB evBits) eY)
    evFieldsBits :=
  (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp ((projectSecond NB evBits).comp (projectFirst _ eY))

@[simp] theorem evFld_run (c : ℕ) (e : Ev) (y : Y) : (evFld (eY := eY)).run ((c, e), y) = e.fields := rfl

/-- The numbers of the fields of the event. -/
abbrev evN1 : Program (EvZ Y) ℕ (prodBitEncoding (prodBitEncoding NB evBits) eY) NB :=
  (projectFirst NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp (evFld (eY := eY))))
abbrev evN2 : Program (EvZ Y) ℕ (prodBitEncoding (prodBitEncoding NB evBits) eY) NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp
    (evFld (eY := eY)))))
abbrev evN3 : Program (EvZ Y) ℕ (prodBitEncoding (prodBitEncoding NB evBits) eY) NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp
    (evFld (eY := eY)))))

end EvTok

section EvTokS


/-- The flattened address of a computed node, in the context of an event. -/
abbrev zfa {W : Type} {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits) (q : Program W ℕ eW NB) :
    Program W ℕ eW NB := flatAddrP CP wsW q

/-- The front of an absorbed crossing by the node `x`. -/
def rdPreP {W : Type} {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits) (x : Program W ℕ eW NB)
    (s : Bool) : Program W (List CToken) eW TB :=
  appP (consP (tokOn 3 (colourPortP CP wsW s false)) (consP (tokOn 4 (portP (zfa CP wsW x) true))
      (singleProgram (tokC tensTok))))
    (appP (crossRightTP CP wsW s false (singleProgram (portP (zfa CP wsW x) true)))
      (consP (tokOn 3 (portP (zfa CP wsW x) false)) (consP (tokC tensTok)
        (singleProgram (tokOn 3 (portP (zfa CP wsW x) true))))))

@[simp] theorem rdPreP_run {W : Type} {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits)
    (x : Program W ℕ eW NB) (s : Bool) (w : W) :
    (rdPreP CP wsW x s).run w = Cat.rdPre (wsW.run w) s (x.run w) := by
  simp [rdPreP, PlusCatalogue.rdPre, tokens_crossRight]

/-- The back of an absorbed crossing by the node `x`. -/
def rdPostP {W : Type} {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits) (x : Program W ℕ eW NB) :
    Program W (List CToken) eW TB :=
  consP (tokOn 3 (portP (zfa CP wsW x) false)) (constant _ TB [tensTok, tensTok, compTok, compTok])

@[simp] theorem rdPostP_run {W : Type} {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits)
    (x : Program W ℕ eW NB) (w : W) : (rdPostP CP wsW x).run w = rdPost Cat (wsW.run w) (x.run w) := by
  simp [rdPostP, rdPost, constant_run]

variable (s : Bool)

/-- The listed readout `k` of the side `s` at the counter of the event. -/
def rdBaseP : Program (EvZ Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB :=
  occAtTP CP (ws.comp evLift) (legAtP iP legT evLift evCnt) (CP.readout.comp ((constant _ BB s).fanout evN1))
    (constant _ WB [Cat.colourLetter s false]) (CP.wl.comp (CP.readoutWire.comp ((constant _ BB s).fanout evN1)))

/-- **The tokens of an event** of the side `s`. -/
def evTokPs : Program (EvZ Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB :=
  let zws := ws.comp (evLift (eY := eY))
  let tag := (projectFirst NB _).comp (evFld (eY := eY))
  ifProgram (isNatProgram tag 0) ((optionSome TB).comp ((projectFirst TB _).comp ((projectSecond NB _).comp evFld))) <|
  ifProgram (isNatProgram tag 1) (occAtTP CP zws (legAtP iP legT evLift evCnt)
      (constant _ _ ((Cat.eqDup s).map Fin.val)) (constant _ WB [Cat.colourLetter s false])
      (constant _ WB [Cat.colourLetter s false, Cat.colourLetter s false])) <|
  ifProgram (isNatProgram tag 2) (obindProgram (readoutChainP zws evN3 evN2) []
      (obindProgram (inProgram (rdBaseP CP ws iP legT s)) []
        ((optionSome TB).comp (appP (appP (flatMapWithProgram (inProgram (entProgram LNB)) (rdPreP CP (inProgram (inProgram (inProgram zws))) (entProgram NB) s))
          (entProgram TB)) (flatMapWithProgram (revProgram (inProgram (entProgram LNB))) (rdPostP CP (inProgram (inProgram (inProgram zws))) (entProgram NB))))))) <|
  ifProgram (isNatProgram tag 3) ((optionSome TB).comp (ifProgram (isNatProgram evN2 1)
      (appP (consP (tokOn 3 (colourPortP CP zws s false)) (consP (tokOn 4 (portP (zfa CP zws evN1) false))
          (singleProgram (tokC tensTok))))
        (appP (crossRightTP CP zws s false (singleProgram (portP (zfa CP zws evN1) false)))
          (consP (tokOn 3 (portP (zfa CP zws evN1) true)) (consP (tokC tensTok)
            (singleProgram (tokOn 3 (portP (zfa CP zws evN1) false)))))))
      (appP (consP (tokOn 3 (colourPortP CP zws s false)) (consP (tokOn 4 (portP (zfa CP zws evN1) true))
          (singleProgram (tokC tensTok))))
        (appP (crossRightTP CP zws s false (singleProgram (portP (zfa CP zws evN1) true)))
          (consP (tokOn 3 (portP (zfa CP zws evN1) false)) (consP (tokC tensTok)
            (singleProgram (tokOn 3 (portP (zfa CP zws evN1) true))))))))) <|
  ifProgram (isNatProgram tag 4) ((optionSome TB).comp (consP (tokOn 3 ((zfa CP zws evN1).fanout (isNatProgram evN2 1)))
      (constant _ TB [tensTok, tensTok, compTok, compTok]))) <|
  ifProgram (isNatProgram tag 7) (constant _ OTB (some [tensTok, compTok])) <|
  constant _ OTB none

end EvTokS

/-- **The tokens of an event**, at every counter, when the program refers backwards and `legT` prints the pieces at
the legs. -/
theorem evTokPs_run (s : Bool) (legOf : Y → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (y : Y) (hleg : ∀ i j o a, legT.run ((i, (j, (o, a))), y) = (legOf y i j o a).tokens)
    (hb : Backward (ws.run y)) (c : ℕ) (e : Ev) :
    (evTokPs CP ws iP legT s).run ((c, e), y) = Cat.evToks (ws.run y) (legOf y) (iP.run y) s c e := by
  cases e with
  | lit ts => simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks]
  | dup => simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, tokens_occAt, hleg, constant_run]
  | rd k p d =>
      have hch := readoutChainP_run (ws.comp (evLift (eY := eY))) evN3 evN2 ((c, Ev.rd k p d), y) hb
      simp only [evN3, evN2, Program.comp_run, evFld_run, projectFirst_run, projectSecond_run, Ev.fields,
        evLift] at hch
      simp only [PlusCatalogue.evToks, tokens_readoutMap, PlusCatalogue.rdBase, tokens_occSelAt]
      simp [evTokPs, ifProgram_run, Ev.fields, hch, rdBaseP, hleg, constant_run,
        CP.readout_run, CP.wl_run, CP.readoutWire_run]
      cases readoutChain (ws.run y) d p <;> simp
      cases (Cat.readout s k) <;> simp
  | xpre p inv =>
      cases inv <;>
        simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, PlusCatalogue.xPreT, tokens_crossLeft,
          tokens_crossRight, constant_run]
  | xpost p inv =>
      cases inv <;> simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, xPostT, constant_run]
  | empty => simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, constant_run]
  | corner => simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, constant_run]
  | swap => simp [evTokPs, ifProgram_run, Ev.fields, PlusCatalogue.evToks, constant_run]

/-! ## The items of the events -/

/-- The fields of an event read from the event. -/
abbrev evFldE : Program Ev (ℕ × List CToken × ℕ × ℕ × ℕ) evBits evFieldsBits :=
  (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp (Program.identity evBits)

@[simp] theorem evFldE_run (e : Ev) : evFldE.run e = e.fields := rfl

/-- The items of an event, as a program. -/
def evItemsP : Program Ev (List Item) evBits ItemsB :=
  let tag := (projectFirst NB _).comp evFldE
  let n1 := (projectFirst NB _).comp ((projectSecond TB _).comp ((projectSecond NB _).comp evFldE))
  let n2 := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp
    ((projectSecond NB _).comp evFldE)))
  ifProgram (isNatProgram tag 2) (singleProgram (nodeItemP n2 false)) <|
  ifProgram (isNatProgram tag 3) (ifProgram (isNatProgram n2 1) (singleProgram (nodeItemP n1 false)) (singleProgram (nodeItemP n1 true))) <|
  ifProgram (isNatProgram tag 4) (ifProgram (isNatProgram n2 1) (singleProgram (nodeItemP n1 true)) (singleProgram (nodeItemP n1 false))) <|
  constant _ ItemsB []

@[simp] theorem evItemsP_run (e : Ev) : evItemsP.run e = evItems e := by
  cases e with
  | xpre p inv => cases inv <;> simp [evItemsP, ifProgram_run, Ev.fields, evItems]
  | xpost p inv => cases inv <;> simp [evItemsP, ifProgram_run, Ev.fields, evItems]
  | _ => simp [evItemsP, ifProgram_run, Ev.fields, evItems, constant_run]

/-- Whether an event is a corner leaf, as a program. -/
def evIsCornerP : Program Ev Bool evBits BB := isNatProgram ((projectFirst NB _).comp evFldE) 6

@[simp] theorem evIsCornerP_run (e : Ev) : evIsCornerP.run e = e.isCorner := by
  cases e <;> simp [evIsCornerP, Ev.fields, Ev.isCorner]

/-- **The items of a list of events**, as a program. -/
def itemsOfEvsP {W : Type} {eW : BitEncoding W} (evs : Program W (List Ev) eW evsB) :
    Program W (Option (List Item)) eW (optionBitEncoding ItemsB) :=
  ifProgram (anyBoolFramedListProgram.comp ((mapFramedList evIsCornerP).comp evs))
    (constant _ _ none) ((optionSome _).comp ((flattenFramedList _).comp ((mapFramedList evItemsP).comp evs)))

theorem foldl_or_false (l : List Bool) : l.foldl (fun a v => a || v) false = l.any id := by
  have key : ∀ (b : Bool) (l : List Bool), l.foldl (fun a v => a || v) b = (b || l.any id) := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons x l ih => simp [ih, Bool.or_assoc]
  simp [key]

@[simp] theorem itemsOfEvsP_run {W : Type} {eW : BitEncoding W} (evs : Program W (List Ev) eW evsB) (w : W) :
    (itemsOfEvsP evs).run w = itemsOfEvs (evs.run w) := by
  have hc : evIsCornerP.run = Ev.isCorner := funext evIsCornerP_run
  have hi : evItemsP.run = evItems := funext evItemsP_run
  unfold itemsOfEvsP itemsOfEvs
  rw [ifProgram_run]
  simp only [Program.comp_run, anyBoolFramedListProgram_run, mapFramedList_run, foldl_or_false, hc, hi,
    List.any_map, Function.comp_def, id_eq]
  split_ifs <;> simp [constant_run, List.flatMap]


/-! ## The assembly of the tokens on a stack of segments -/

/-- A stack of segments of tokens. -/
abbrev SgB : BitEncoding (List (List CToken)) := listBitEncoding TB

theorem sz_SgB (l : List (List CToken)) : SgB.size l = (listBitEncoding (listBitEncoding ctokenBits)).size l := rfl
theorem sz_TB (l : List CToken) : TB.size l = (listBitEncoding ctokenBits).size l := rfl

/-- **One token on a stack of segments**, as a program. -/
def asmTokP : Program (List (List CToken) × CToken) (List (List CToken)) (prodBitEncoding SgB ctokenBits) SgB :=
  let st := projectFirst SgB ctokenBits
  let x := projectSecond SgB ctokenBits
  let tag : Program (List (List CToken) × CToken) ℕ (prodBitEncoding SgB ctokenBits) NB :=
    (projectFirst natBitEncoding _).comp x
  let join := consP (appP (appP (getDP (natProgram 1) st []) (getDP (natProgram 0) st [])) (singleProgram x)) (dropP (natProgram 2) st)
  ifProgram (isNatProgram tag 8) join <| ifProgram (isNatProgram tag 9) join <|
    ifProgram (isNatProgram tag 7) (consP (appP (getDP (natProgram 0) st []) (singleProgram x)) (dropP (natProgram 1) st)) (consP (singleProgram x) st)

@[simp] theorem asmTokP_run (σ : List (List CToken)) (x : CToken) : asmTokP.run (σ, x) = asmTok σ x := by
  obtain ⟨t, n, a, b⟩ := x
  unfold asmTok
  by_cases h8 : t = 8
  · subst h8; simp [asmTokP, ifProgram_run, natProgram_run]
  · by_cases h9 : t = 9
    · subst h9; simp [asmTokP, ifProgram_run, natProgram_run]
    · by_cases h7 : t = 7
      · subst h7; simp [asmTokP, ifProgram_run, natProgram_run]
      · simp [asmTokP, ifProgram_run, natProgram_run, h7, h8, h9]

theorem asmTok_size (σ : List (List CToken)) (x : CToken) :
    SgB.size (asmTok σ x) ≤ SgB.size σ + 4 * ctokenBits.size x + 20 := by
  unfold asmTok
  rcases σ with _ | ⟨a, _ | ⟨b, r⟩⟩
  · have h1 := lsize_nil ctokenBits
    have h2 := lsize_singleton ctokenBits x
    split_ifs <;> simp only [List.getD_nil, List.getD_cons_zero, List.drop_nil, List.nil_append, sz_SgB, sz_TB,
      listBitEncoding_size_cons', lsize_nil] at * <;> omega
  · have h2 := lsize_snoc ctokenBits a x
    have h3 := lsize_singleton ctokenBits x
    have h4 := lsize_nil ctokenBits
    split_ifs <;> simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ, List.drop_nil,
      List.drop_succ_cons, List.drop_zero, List.nil_append, sz_SgB, sz_TB, listBitEncoding_size_cons', lsize_nil] at * <;>
      omega
  · have h1 := lsize_append_le ctokenBits b a
    have h2 := lsize_snoc ctokenBits (b ++ a) x
    have h2' := lsize_snoc ctokenBits a x
    have h3 := lsize_singleton ctokenBits x
    split_ifs <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, sz_SgB, sz_TB,
      listBitEncoding_size_cons', List.append_assoc] at * <;> omega

/-- The two segments on top of a stack exchanged, as a program. -/
def swapTopP {X : Type} {eX : BitEncoding X} (st : Program X (List (List CToken)) eX SgB) :
    Program X (List (List CToken)) eX SgB :=
  consP (getDP (natProgram 1) st []) (consP (getDP (natProgram 0) st []) (dropP (natProgram 2) st))

@[simp] theorem swapTopP_run {X : Type} {eX : BitEncoding X} (st : Program X (List (List CToken)) eX SgB) (x : X) :
    (swapTopP st).run x = swapTop (st.run x) := by
  simp [swapTopP, swapTop, natProgram_run]

theorem swapTop_size (σ : List (List CToken)) : SgB.size (swapTop σ) ≤ SgB.size σ + 12 := by
  have h := lsize_nil ctokenBits
  rcases σ with _ | ⟨a, _ | ⟨b, r⟩⟩ <;>
    simp only [swapTop, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ, List.drop_nil, List.drop_succ_cons,
      List.drop_zero, sz_SgB, listBitEncoding_size_cons', lsize_nil] at * <;> omega

/-- **The tokens of one event on a stack of segments**, as a program. -/
def asmFoldP : Program (List (List CToken) × List CToken) (List (List CToken)) (prodBitEncoding SgB TB) SgB :=
  linFold SgB ctokenBits asmTokP 4 20 (fun σ x => by rw [asmTokP_run]; exact asmTok_size σ x)

@[simp] theorem asmFoldP_run (σ : List (List CToken)) (t : List CToken) : asmFoldP.run (σ, t) = t.foldl asmTok σ := by
  have hrun : (fun s x => asmTokP.run (s, x)) = asmTok := by funext s x; simp
  simp [asmFoldP, hrun]

/-- The encoding of an entry of the assembly: whether the event exchanges the two segments on top, and its tokens. -/
abbrev AEB : BitEncoding (Bool × List CToken) := prodBitEncoding BB TB

/-- **One event on a stack of segments**, as a program. -/
def evAsmP : Program (List (List CToken) × (Bool × List CToken)) (List (List CToken)) (prodBitEncoding SgB AEB) SgB :=
  let st := projectFirst SgB AEB
  let sw := (projectFirst BB TB).comp (projectSecond SgB AEB)
  let t := (projectSecond BB TB).comp (projectSecond SgB AEB)
  asmFoldP.comp ((ifProgram sw (swapTopP st) st).fanout t)

@[simp] theorem evAsmP_run (σ : List (List CToken)) (b : Bool) (t : List CToken) :
    evAsmP.run (σ, (b, t)) = t.foldl asmTok (if b then swapTop σ else σ) := by
  cases b <;> simp [evAsmP, ifProgram_run]

theorem evAsmP_size (σ : List (List CToken)) (e : Bool × List CToken) :
    SgB.size (evAsmP.run (σ, e)) ≤ SgB.size σ + 24 * AEB.size e + 12 := by
  obtain ⟨b, t⟩ := e
  rw [evAsmP_run]
  have hf := foldl_size_le SgB ctokenBits asmTok 4 20 asmTok_size (if b then swapTop σ else σ) t
  have hs := swapTop_size σ
  have he : AEB.size (b, t) = 2 * BB.size b + 1 + TB.size t := prodBitEncoding_size _ _ _
  have hb : (if b then SgB.size (swapTop σ) else SgB.size σ) ≤ SgB.size σ + 12 := by
    split_ifs <;> omega
  have hb' : SgB.size (if b then swapTop σ else σ) ≤ SgB.size σ + 12 := by
    split_ifs <;> simp_all
  simp only [sz_TB] at he ⊢
  nlinarith

/-- **The events on a stack of segments**, as a program. -/
def asmEvsFoldP : Program (List (List CToken) × List (Bool × List CToken)) (List (List CToken))
    (prodBitEncoding SgB (listBitEncoding AEB)) SgB :=
  linFold SgB AEB evAsmP 24 12 evAsmP_size

@[simp] theorem asmEvsFoldP_run (σ : List (List CToken)) (es : List (Bool × List CToken)) :
    asmEvsFoldP.run (σ, es) = es.foldl (fun σ e => e.2.foldl asmTok (if e.1 then swapTop σ else σ)) σ := by
  have hrun : (fun s x => evAsmP.run (s, x)) = (fun σ (e : Bool × List CToken) =>
      e.2.foldl asmTok (if e.1 then swapTop σ else σ)) := by
    funext s x; obtain ⟨b, t⟩ := x; simp
  simp [asmEvsFoldP, hrun]

/-- Whether an event exchanges the two segments on top, as a program. -/
def evIsSwapP : Program Ev Bool evBits BB := isNatProgram ((projectFirst NB _).comp evFldE) 7

@[simp] theorem evIsSwapP_run (e : Ev) : evIsSwapP.run e = e.isSwap := by
  cases e <;> simp [evIsSwapP, Ev.fields, Ev.isSwap]

/-- **The assembly of a list of events**, by the mapped form: the tokens of every event at its counter, then the
fold of the entries. -/
theorem asmEvsG_eq (F : ℕ → Ev → Option (List CToken)) : ∀ (j : ℕ) (σ : List (List CToken)) (evs : List Ev),
    asmEvsG F j σ evs =
      if (evs.mapIdx fun m e => F (j + ((evs.take m).map evCost).sum) e).all Option.isSome then
        some ((evs.mapIdx fun m e => (e.isSwap, (F (j + ((evs.take m).map evCost).sum) e).getD [])).foldl
          (fun σ e => e.2.foldl asmTok (if e.1 then swapTop σ else σ)) σ, j + (evs.map evCost).sum)
      else none
  | j, σ, [] => by simp [asmEvsG]
  | j, σ, e :: es => by
      rw [asmEvsG, List.mapIdx_cons, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, List.all_cons, List.foldl_cons, List.map_take]
      have hidx : ∀ {β : Type} (g : ℕ → Option (List CToken) → Ev → β),
          (es.mapIdx fun m e' => g m (F (j + (evCost e + ((es.map evCost).take m).sum)) e') e') =
          (es.mapIdx fun m e' => g m (F (j + evCost e + ((es.map evCost).take m).sum) e') e') := by
        intro β g; congr 1; funext m e'; rw [Nat.add_assoc]
      rw [hidx (fun _ o _ => o), hidx (fun _ o e' => (e'.isSwap, o.getD []))]
      cases F j e with
      | none => simp
      | some t =>
          simp only [Option.bind_some, Option.isSome_some, Bool.true_and, Option.getD_some]
          rw [asmEvsG_eq F (j + evCost e) _ es]
          simp only [List.map_take, Nat.add_assoc, evAsm]

section Asm

variable {Y : Type} {eY : BitEncoding Y}

/-- **The tokens of a list of events assembled on a stack of segments**, from the counter `j0`, the tokens of an event
at its counter by `tok`. -/
def asmEvsP (evs : Program Y (List Ev) eY evsB) (j0 : Program Y ℕ eY NB)
    (tok : Program ((ℕ × Ev) × Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB) :
    Program Y (Option (List CToken × ℕ)) eY (optionBitEncoding (prodBitEncoding TB NB)) :=
  let arg := ((addP (inProgram j0) (naturalListSum.comp ((mapFramedList evCostOneP).comp
    (takeP ((projectFirst NB evBits).comp (entProgram _)) (inProgram evs))))).fanout ((projectSecond NB evBits).comp (entProgram _))).fanout
      (projectSecond _ eY)
  let ts := mapWithProgram (enumProgram evs) (tok.comp arg)
  let ents := mapWithProgram (enumProgram evs) ((evIsSwapP.comp ((projectSecond NB evBits).comp (entProgram _))).fanout
    ((optionGetD TB []).comp (tok.comp arg)))
  ifProgram (allBoolFramedListProgram.comp ((mapFramedList (optionIsSome TB)).comp ts))
    ((optionSome _).comp (((flattenFramedList _).comp (revProgram (asmEvsFoldP.comp ((constant eY SgB []).fanout ents)))).fanout
      (addP j0 (naturalListSum.comp ((mapFramedList evCostOneP).comp evs)))))
    (constant eY _ none)

/-- **The program of the assembly is the assembly of the events.** -/
theorem asmEvsP_run (evs : Program Y (List Ev) eY evsB) (j0 : Program Y ℕ eY NB)
    (tok : Program ((ℕ × Ev) × Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB)
    (F : ℕ → Ev → Option (List CToken)) (y : Y) (hF : ∀ c e, tok.run ((c, e), y) = F c e) :
    (asmEvsP evs j0 tok).run y =
      (asmEvsG F (j0.run y) [] (evs.run y)).map fun r => (r.1.reverse.flatten, r.2) := by
  have hc : evCostOneP.run = evCost := funext evCostOneP_run
  rw [asmEvsG_eq]
  unfold asmEvsP
  rw [ifProgram_run]
  simp only [Program.comp_run, allBoolFramedListProgram_run, mapFramedList_run, mapWithProgram_run, enumProgram_run,
    Program.fanout_run, addP_run, inProgram_run, naturalListSum_run, takeP_run, entProgram_run, projectFirst_run,
    projectSecond_run, hF, hc, optionIsSome_run, optionGetD_run, flattenFramedList_run, optionSome_run,
    constant_run, List.map_map, foldl_and_true, List.mapIdx_eq_zipIdx_map, revProgram_run, asmEvsFoldP_run,
    evIsSwapP_run]
  simp only [List.map_take, List.all_map, Function.comp_def, id_eq, optionIsSome_run, optionGetD_run, List.map_map]
  split_ifs <;> simp

end Asm

/-- **The tokens of the events of a detached tree**, as a program: the assembly of the tokens of `evTokPs`. -/
theorem asmEvsP_evTokPs_run (s : Bool) (legOf : Y → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (evs : Program Y (List Ev) eY evsB)
    (j0 : Program Y ℕ eY NB) (y : Y) (hleg : ∀ i j o a, legT.run ((i, (j, (o, a))), y) = (legOf y i j o a).tokens)
    (hb : Backward (ws.run y)) :
    (asmEvsP evs j0 (evTokPs CP ws iP legT s)).run y =
      Cat.asmEvs (ws.run y) (legOf y) (iP.run y) s (j0.run y) (evs.run y) := by
  rw [asmEvsP_run evs j0 _ (fun c e => Cat.evToks (ws.run y) (legOf y) (iP.run y) s c e) y
    (fun c e => evTokPs_run CP ws iP legT s legOf y hleg hb c e)]
  rfl

end SymPlGH.Paper.Section14Record
