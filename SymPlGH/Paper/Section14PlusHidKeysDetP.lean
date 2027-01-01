module

public import SymPlGH.Paper.Section14PlusHidKeysDet

/-!
# The keys of a detached tree, as a program (Lemma 14.36)

The tokens of the keys of the events of a detached tree (`keyEvTokP`), assembled on the stack of segments by the
program of the assembly of the events (`asmEvsP`), with the join tokens and empty marks dropped (`keyFilterP`), are the
tokens of the keys of the tree (`detTreeKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  notP notP_run getDP getDP_run orBP orBP_run)

section Tokens

variable {Y : Type} {eY : BitEncoding Y}

/-- **The program of the encoding of a list of keys as one segment** (`keyEnc`). -/
def keyEncP (l : Program Y (List CToken) eY TB) : Program Y (List CToken) eY TB :=
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ TB [keyEmptyTok])
    (consP (getDP (natProgram 0) l keyEmptyTok)
      (flatMapWithProgram (dropP (natProgram 1) l)
        (consP (entProgram ctokenBits) (singleProgram (constant _ ctokenBits keyJoinTok)))))

@[simp] theorem keyEncP_run (l : Program Y (List CToken) eY TB) (y : Y) : (keyEncP l).run y = keyEnc (l.run y) := by
  unfold keyEncP
  cases h : l.run y with
  | nil => simp [h, keyEnc, lengthProgram_run, constant_run]
  | cons k ks => simp [h, keyEnc, lengthProgram_run, constant_run, natProgram_run, getDP_run, dropP_run]

/-- **The program dropping the join tokens and the empty marks** (`keyFilter`). -/
def keyFilterP (l : Program Y (List CToken) eY TB) : Program Y (List CToken) eY TB :=
  flatMapWithProgram l (ifProgram (andP (notP (isNatProgram ((projectFirst NB _).comp (entProgram ctokenBits)) 8))
      (notP (isNatProgram ((projectFirst NB _).comp (entProgram ctokenBits)) 20)))
    (singleProgram (entProgram ctokenBits)) (constant _ TB []))

@[simp] theorem keyFilterP_run (l : Program Y (List CToken) eY TB) (y : Y) :
    (keyFilterP l).run y = keyFilter (l.run y) := by
  unfold keyFilterP keyFilter
  rw [flatMapWithProgram_run]
  induction l.run y with
  | nil => rfl
  | cons t ts ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h8 : t.1 = 8 <;> by_cases h20 : t.1 = 20 <;> simp [keyKeep, h8, h20, constant_run]

end Tokens

section Events

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y}
  (iY : Program Y ℕ eY NB)
  (vY : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) BB)

/-- The legs with a variable, in the context of the legs of a word of a local tensor of an event. -/
abbrev evLegVarP : Program ((ℕ × Letter) × EvZ Y) Bool
    (prodBitEncoding (prodBitEncoding NB PB) (prodBitEncoding (prodBitEncoding NB evBits) eY)) BB :=
  vY.comp (((inProgram (iY.comp evLift)).fanout ((inProgram evCnt).fanout (entProgram (prodBitEncoding NB PB)))).fanout
    (inProgram evLift))

/-- **The program of the tokens of the keys of an event** (`keyEvToks`) of a detached tree of the side `s`. -/
def keyEvTokP (s : Bool) : Program (EvZ Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB :=
  let tag := (projectFirst NB _).comp (evFld (eY := eY))
  ifProgram (isNatProgram tag 1) ((optionSome TB).comp (keyEncP (occKeysP (iY.comp evLift) evCnt
      (constant _ WB [Cat.colourLetter s false]) (constant _ WB [Cat.colourLetter s false, Cat.colourLetter s false])
      (evLegVarP iY vY)))) <|
  ifProgram (isNatProgram tag 2) ((optionSome TB).comp (keyEncP (occKeysP (iY.comp evLift) evCnt
      (constant _ WB [Cat.colourLetter s false]) (CP.wl.comp (CP.readoutWire.comp ((constant _ BB s).fanout evN1)))
      (evLegVarP iY vY)))) <|
  ifProgram (orBP (isNatProgram tag 5) (isNatProgram tag 6)) (constant _ OTB (some [keyEmptyTok])) <|
  ifProgram (isNatProgram tag 7) (constant _ OTB (some [keyJoinTok, keyJoinTok])) (constant _ OTB (some []))

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem keyEvTokP_run (s : Bool) (y : Y)
    (hv : ∀ i j o a, vY.run ((i, (j, (o, a))), y) = decide (plusVarCount (leg i j o a) = 1))
    (h1 : ∀ j o a, plusVarCount (leg (iY.run y) j o a) ≤ 1) (j : ℕ) (e : Ev) :
    (keyEvTokP CP iY vY s).run ((j, e), y) = keyEvToks Cat leg (iY.run y) s j e := by
  have hocc : ∀ (U V : Program (EvZ Y) Word (prodBitEncoding (prodBitEncoding NB evBits) eY) WB),
      (occKeysP (iY.comp evLift) evCnt U V (evLegVarP iY vY)).run ((j, e), y) =
        (occKeys leg (iY.run y) j (U.run ((j, e), y)) (V.run ((j, e), y))).map keyTok := fun U V =>
    occKeysP_run _ _ _ U V ((j, e), y) (fun o a => by simp [hv]; congr) (fun o a => h1 j o a)
  cases e <;> simp [keyEvTokP, keyEvToks, Ev.fields, hocc, constant_run, CP.wl_run, CP.readoutWire_run]

end Events

section Node

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  {Y : Type} {eY : BitEncoding Y} (iY : Program Y ℕ eY NB) (eY' : Program Y ENode eY enodeBits)
  (wsY : Program Y WordProgram eY programBits)
  (vY : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) BB)

/-- The tokens of the keys of a local tensor `jP` of the node `iY` with its legs `U`, `V`. -/
def occKeysVP (jP : Program Y ℕ eY NB) (U V : Program Y Word eY WB) : Program Y (List CToken) eY TB :=
  occKeysP iY jP U V (vY.comp (((inProgram iY).fanout ((inProgram jP).fanout (entProgram (prodBitEncoding NB PB)))).fanout
    (projectSecond _ eY)))

theorem occKeysVP_run {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (jP : Program Y ℕ eY NB)
    (U V : Program Y Word eY WB) (y : Y)
    (hv : ∀ i j o a, vY.run ((i, (j, (o, a))), y) = decide (plusVarCount (leg i j o a) = 1))
    (h1 : ∀ j o a, plusVarCount (leg (iY.run y) j o a) ≤ 1) :
    (occKeysVP iY vY jP U V).run y = (occKeys leg (iY.run y) (jP.run y) (U.run y) (V.run y)).map keyTok :=
  occKeysP_run _ _ _ U V y (fun o a => by simp [hv]) (fun o a => h1 _ o a)

/-- The tree of a detached tree node. -/
abbrev hidDetTreeP : Program Y RTree eY rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp (enodeFieldsP eY')))))

/-- The source of the map of a detached tree node. -/
abbrev hidDetSrcP : Program Y Word eY WB := KP.detSrc.comp ((hidDetTreeP eY').fanout (wsY.fanout (numP eY' 0)))

/-- The wire of a detached tree node. -/
abbrev hidDetWireP : Program Y Letter eY PB := getDP (natProgram 0) (hidDetSrcP KP eY' wsY) (0, false)

/-- The keys of a detached tree node of the side `s`. -/
def detSideKP (s : Bool) : Program Y (List CToken) eY TB :=
  let tr := (optionGetD (prodBitEncoding TB NB) ([], 0)).comp
    (asmEvsP (treeEvsP (hidDetTreeP eY')) (natProgram 2) (keyEvTokP CP iY vY s))
  appP (appP (appP (occKeysVP iY vY (natProgram 0) (CP.wl.comp (hidDetWireP KP eY' wsY))
        (constant _ WB [Cat.colourLetter s true, Cat.colourLetter s false]))
      (occKeysVP iY vY (natProgram 1) (constant _ WB []) (constant _ WB [Cat.colourLetter s false])))
      (keyFilterP ((projectFirst TB NB).comp tr)))
    (occKeysVP iY vY ((projectSecond TB NB).comp tr) (constant _ WB [Cat.colourLetter s true, Cat.colourLetter s false])
      (constant _ WB []))

/-- **The keys of a detached tree node**, as a program. -/
def detKP : Program Y (List CToken) eY TB :=
  ifProgram (isNatProgram (lengthProgram (hidDetSrcP KP eY' wsY)) 1)
    (ifProgram (CP.side.comp (hidDetWireP KP eY' wsY)) (detSideKP CP KP iY eY' wsY vY true)
      (detSideKP CP KP iY eY' wsY vY false))
    (constant _ TB [])

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem detKP_run (y : Y) {t : RTree} {w : ℕ} (he : eY'.run y = .detached t w)
    (hv : ∀ i j o a, vY.run ((i, (j, (o, a))), y) = decide (plusVarCount (leg i j o a) = 1))
    (h1 : ∀ j o a, plusVarCount (leg (iY.run y) j o a) ≤ 1)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (env : ℕ → List PlusVarKey) :
    (detKP CP KP iY eY' wsY vY).run y =
      (nodeTextKeys Cat (wsY.run y) leg K rotT env (iY.run y) (.detached t w)).map keyTok := by
  have hsrc : (hidDetSrcP KP eY' wsY).run y = (K.detached t (wsY.run y) w).src := by
    simp [hidDetSrcP, hidDetTreeP, he, ENode.fields, KP.detSrc_run, numP_run, optionGetD_run]
  have htree : (hidDetTreeP eY').run y = t := by simp [hidDetTreeP, he, ENode.fields, optionGetD_run]
  have hside : ∀ (s : Bool) (m : Letter), (hidDetWireP KP eY' wsY).run y = m →
      (detSideKP CP KP iY eY' wsY vY s).run y =
        ((occKeys leg (iY.run y) 0 (Cat.wl m) [Cat.colourLetter s true, Cat.colourLetter s false] ++
          occKeys leg (iY.run y) 1 [] [Cat.colourLetter s false] ++ (treeKeys Cat leg (iY.run y) s t 2).1 ++
          occKeys leg (iY.run y) (treeKeys Cat leg (iY.run y) s t 2).2
            [Cat.colourLetter s true, Cat.colourLetter s false] [])).map keyTok := by
    intro s m hm
    obtain ⟨seg, hseg, hfil⟩ := treeKeys_asm Cat leg (iY.run y) s h1 t 2 []
    have htr : (asmEvsP (treeEvsP (hidDetTreeP eY')) (natProgram 2) (keyEvTokP CP iY vY s)).run y =
        some (seg, (treeKeys Cat leg (iY.run y) s t 2).2) := by
      rw [asmEvsP_run _ _ _ (keyEvToks Cat leg (iY.run y) s) y (fun c e => keyEvTokP_run CP iY vY s y hv h1 c e),
        treeEvsP_run, htree, natProgram_run, hseg]
      simp
    unfold detSideKP
    simp only [appP_run, Program.comp_run, htr, optionGetD_run, Option.getD_some, projectFirst_run, projectSecond_run,
      keyFilterP_run, hfil]
    rw [occKeysVP_run iY vY _ _ _ y hv h1, occKeysVP_run iY vY _ _ _ y hv h1, occKeysVP_run iY vY _ _ _ y hv h1]
    simp only [Program.comp_run, hm, CP.wl_run, constant_run, natProgram_run, projectSecond_run, htr, optionGetD_run,
      Option.getD_some, List.map_append]
  unfold detKP
  dsimp only [nodeTextKeys]
  simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, hsrc]
  rcases hs : (K.detached t (wsY.run y) w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
  · simp [constant_run]
  · have hm : (hidDetWireP KP eY' wsY).run y = m := by
      simp only [hidDetWireP, getDP_run, natProgram_run]
      rw [hsrc, hs]
      rfl
    simp only [List.length_singleton, isNatProgram_run, decide_true, ifProgram_run, Program.comp_run, hm, CP.side_run]
    cases hsd : Cat.side m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hside false m hm]
      simp [detTopKeys, hsd]
    · simp only [↓reduceIte]
      rw [hside true m hm]
      simp [detTopKeys, hsd]
  · simp [constant_run]

end Node

end SymPlGH.Paper.Section14Record
