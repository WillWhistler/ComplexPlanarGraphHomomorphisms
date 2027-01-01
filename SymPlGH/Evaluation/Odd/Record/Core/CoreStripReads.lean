module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLabels

/-!
# The readings of the far and the dual letters of the word subdivisions of the island cores

Lemma 14.36 (the support of a word subdivision lies on the diagonal of the tuples, where the
readings of the far and the dual letters agree), Lemma 14.37, with the quotient lemma of Lemma 12.4; read in the
labelled frame of Section 14.

At every word subdivision of the walk of a core two readings per letter of its word read the codes of the far and the
dual reader variables of the letter: readings of the shape `ξS` whose value is the code of one variable of the tuple, at
the variable offset of the visit moved by the position of the reader variable in the node (`farAt`, `dualAt`). For
every word subdivision of the walk of a core, in the order of the root tokens, and every letter `k` of its word (`ks`),
the descriptor of the far letter and then that of the dual letter are listed (`coreStripDescs`), as programs over the
visited cores (`coreStripDescsProgram`, `stripDescsProgram`, with their run lemmas). The labels of the descriptors are extended by
these readings after the other read descriptors (`withStrips`): a reading with a variable has the codes of its shape and
the label of its variable. The place of a reading among the descriptors is found by the offset of its token, its letter
and its side (`posS`); where the readings of the word subdivisions are at tokens of pairwise distinct offsets, the
descriptor at that place is a reading of that variable at the token (`posS_spec_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt)

/-! ## The descriptors of the readings of the word subdivisions -/

section Descs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ) (ξS : Ξ)
  (ks : ℕ → List ℕ) (yoff : ℕ → ℕ) (farAt dualAt : ℕ → ℕ → ℕ)

/-- **The two readings of the letter `k` of a word subdivision** at the token `t` of the core `p`: the variable of its
far letter, then that of its dual letter. -/
def stripPair (p t k : ℕ) : List (ℕ × ℕ × (Ξ × Option ℕ)) :=
  [(p, t, (ξS, some (yoff t + farAt t k))), (p, t, (ξS, some (yoff t + dualAt t k)))]

/-- **The readings of a word subdivision** at the token `t`: the two readings of every letter of its word. -/
def stripEntries (p t : ℕ) : List (ℕ × ℕ × (Ξ × Option ℕ)) :=
  (ks t).flatMap (stripPair ξS yoff farAt dualAt p t)

/-- **The readings of the word subdivisions of a core** `(p, U, a, ρ)`: those of every visit of its walk with the kind
code `2`, in the order of their root tokens. -/
def coreStripDescs (x : ℕ × CExpr S × ℕ × H) : List (ℕ × ℕ × (Ξ × Option ℕ)) :=
  (coreVisitSites inProgram outP carries islC x.2.1 x.2.2.1 x.2.2.2).flatMap fun ts =>
    if kindAt ts.1 = 2 then stripEntries ξS ks yoff farAt dualAt x.1 ts.1 else []

end Descs

/-! ## The descriptors as programs -/

section DescPrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) {Ξ : Type} (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (ksP : Program (E × ℕ) (List ℕ) (prodBitEncoding eE NB) (listBitEncoding NB))
  (yoffP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (farP dualP : Program (E × (ℕ × ℕ)) ℕ (prodBitEncoding eE (prodBitEncoding NB NB)) NB)

/-- The bits of a descriptor of a reading with an optional variable. -/
abbrev stripDescBits : BitEncoding (ℕ × ℕ × (Ξ × Option ℕ)) :=
  readDescBits (prodBitEncoding eΞ (optionBitEncoding NB))

/-- **The readings of the word subdivision at the token `a + i` of a core, as a program**: at a token with a site and
the kind code `2`, the two readings of every letter of its word; nothing otherwise. -/
def visitStripProgram : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (List (ℕ × ℕ × (Ξ × Option ℕ)))
    (prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)) (listBitEncoding (stripDescBits eΞ)) :=
  let I := prodBitEncoding NB (prodBitEncoding (coreDataBits H) eE)
  let iP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := projectFirst _ _
  let xeP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ((ℕ × ℕ × ℕ × H) × E) I (prodBitEncoding (coreDataBits H) eE) :=
    projectSecond _ _
  let pP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := (projectFirst _ _).comp ((projectFirst _ _).comp xeP)
  let aP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp xeP))
  let eP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) E I eE := (projectSecond _ _).comp xeP
  let tP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) ℕ I NB := EvenProg.addP aP iP
  let stP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) (Option (H × H)) I (optionBitEncoding (liftPairBits H)) :=
    EvenProg.getDP iP ((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).comp xeP) none
  let testP : Program (ℕ × ((ℕ × ℕ × ℕ × H) × E)) Bool I BB :=
    EvenProg.andBP ((optionIsSome (liftPairBits H)).comp stP) (EvenProg.isNatProgram (kindP.comp (eP.fanout tP)) 2)
  let J := prodBitEncoding NB I
  let kJ : Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) ℕ J NB := projectFirst _ _
  let eJ : Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) E J eE := eP.comp (projectSecond _ _)
  let tJ : Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) ℕ J NB := tP.comp (projectSecond _ _)
  let pJ : Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) ℕ J NB := pP.comp (projectSecond _ _)
  let yJ : Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) ℕ J NB := yoffP.comp (eJ.fanout tJ)
  let dJ (vP : Program (E × (ℕ × ℕ)) ℕ (prodBitEncoding eE (prodBitEncoding NB NB)) NB) :
      Program (ℕ × (ℕ × ((ℕ × ℕ × ℕ × H) × E))) (ℕ × ℕ × (Ξ × Option ℕ)) J (stripDescBits eΞ) :=
    pJ.fanout (tJ.fanout ((constant _ eΞ ξS).fanout ((optionSome NB).comp
      (EvenProg.addP yJ (vP.comp (eJ.fanout (tJ.fanout kJ)))))))
  ifProgram testP (SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (ksP.comp (eP.fanout tP))
      (EvenProg.consP (dJ farP) (EvenProg.singleProgram (dJ dualP))))
    (constant _ _ [])

/-- The strip visit program computes the visit. -/
theorem visitStripProgram_run (i : ℕ) (x : ℕ × ℕ × ℕ × H) (e : E) :
    (visitStripProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ ξS ksP yoffP farP dualP).run (i, (x, e)) =
      if ((((coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP).run (x, e)).getD i none).isSome &&
          decide (kindP.run (e, x.2.1 + i) = 2)) = true then
        stripEntries ξS (fun t => ksP.run (e, t)) (fun t => yoffP.run (e, t)) (fun t k => farP.run (e, (t, k)))
          (fun t k => dualP.run (e, (t, k))) x.1 (x.2.1 + i)
      else [] := by
  simp only [visitStripProgram, ifProgram_run, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionIsSome_run, EvenProg.getDP_run, EvenProg.addP_run, constant_run,
    SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, EvenProg.consP_run, EvenProg.singleProgram_run, optionSome_run,
    stripEntries]
  rfl

/-- **The readings of the word subdivisions of a core, as a program.** -/
def coreStripDescsProgram : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × ℕ × (Ξ × Option ℕ)))
    (prodBitEncoding (coreDataBits H) eE) (listBitEncoding (stripDescBits eΞ)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
    ((EvenProg.rangeOfProgram (optionBitEncoding (liftPairBits H))).comp
      (coreSitesAtProgram eE eA toksP tagP startP inPtP outPtP islCP))
    (visitStripProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ ξS ksP yoffP farP dualP)

/-- **The program of the readings of the word subdivisions of a core gives them** (`coreStripDescs`). -/
theorem coreStripDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (islC : CExpr S → Bool) (e : E) (p : ℕ) (U : CExpr S) (a w : ℕ) (ρ : H)
    (Ht : SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U a w)
    (hlen : a + U.tokens.length ≤ (toksP.run e).length) :
    (coreStripDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ ξS ksP yoffP farP dualP).run
        ((p, a, U.tokens.length, ρ), e) =
      coreStripDescs inProgram outP carries islC (fun t => kindP.run (e, t)) ξS (fun t => ksP.run (e, t))
        (fun t => yoffP.run (e, t)) (fun t k => farP.run (e, (t, k))) (fun t k => dualP.run (e, (t, k)))
        (p, U, a, ρ) := by
  have hs := coreSitesAtProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP inProgram outP carries islC e U a w p ρ Ht hlen
  simp only [coreStripDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run, visitStripProgram_run, hs, length_tokenSitesOf, coreStripDescs, coreVisitSites]
  rw [flatMap_filterMap_eq]
  refine List.flatMap_congr fun i _ => ?_
  rcases (tokenSitesOf inProgram outP carries islC U ρ 1).getD i none with _ | ⟨ρt, st⟩
  · simp
  · simp

/-- **The readings of the word subdivisions of the visited cores, as a program.** -/
def stripDescsProgram : Program E (List (ℕ × ℕ × (Ξ × Option ℕ))) eE (listBitEncoding (stripDescBits eΞ)) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀)
    (coreStripDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eΞ ξS ksP yoffP farP dualP)

/-- **The program of the readings of the word subdivisions gives those of the visited cores.** -/
theorem stripDescsProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island islC : CExpr S → Bool) (e : E) (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U (q + cl.tokens.length) (v + nVars cl)) :
    (stripDescsProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP kindP eΞ ξS ksP yoffP farP dualP).run e =
      (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
        (coreStripDescs inProgram outP carries islC (fun t => kindP.run (e, t)) ξS (fun t => ksP.run (e, t))
          (fun t => yoffP.run (e, t)) (fun t k => farP.run (e, (t, k))) (fun t k => dualP.run (e, (t, k)))) := by
  simp only [stripDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island hx
  have hT := htok cl x.2.1 q v hsub hisl
  rw [← ha] at hT
  exact coreStripDescsProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP kindP eΞ ξS ksP yoffP farP dualP inProgram outP
    carries islC e x.1 x.2.1 x.2.2.1 _ x.2.2.2 hT (by rw [hlen]; exact subAt_tokens_le hU)

end DescPrograms

/-! ## The labels with the readings of the word subdivisions -/

section StripLabels

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Ξ Θ : Type}
  {eΞ : BitEncoding Ξ} {eΘ : BitEncoding Θ} (Lb : DescLabels bits q r arity (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r)
  (stripQ : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (stripRead : ∀ x p (a : Fin (arity x) → Fin q), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)

/-- A read descriptor without a variable. -/
def liftDescProgram : Program (ℕ × ℕ × Ξ) (ℕ × ℕ × (Ξ × Option ℕ)) (readDescBits eΞ) (stripDescBits eΞ) :=
  (projectFirst _ _).fanout (((projectFirst _ _).comp (projectSecond _ _)).fanout
    (((projectSecond _ _).comp (projectSecond _ _)).fanout (constant _ (optionBitEncoding NB) none)))

/-- The read descriptor of a descriptor, its variable dropped. -/
def dropDescP : Program (ℕ × ℕ × (Ξ × Option ℕ)) (ℕ × ℕ × Ξ) (stripDescBits eΞ) (readDescBits eΞ) :=
  (projectFirst _ _).fanout (((projectFirst _ _).comp (projectSecond _ _)).fanout
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- The lift descriptor program computes the descriptor. -/
@[simp] theorem liftDescProgram_run (d : ℕ × ℕ × Ξ) : (liftDescProgram (eΞ := eΞ)).run d = (d.1, d.2.1, (d.2.2, none)) := by
  simp [liftDescProgram]

/-- The drop descriptor program computes the descriptor. -/
@[simp] theorem dropDescP_run (d : ℕ × ℕ × (Ξ × Option ℕ)) :
    (dropDescP (eΞ := eΞ)).run d = (d.1, d.2.1, d.2.2.1) := by
  simp [dropDescP]

include stripRead in
/-- **The labels of the descriptors with the readings of the word subdivisions**: the read descriptors of `Lb` without
a variable, followed by the readings `sP`; a reading with a variable has the codes `valsS` and the label `stripLab` of
its variable, the others those of `Lb`. -/
def withStrips : DescLabels bits q r arity (stripDescBits eΞ) eΘ where
  readP := EvenProg.appP ((mapFramedList liftDescProgram).comp Lb.readP) sP
  dirP := Lb.dirP
  valsProgram := ifProgram ((optionIsSome NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))
    (constant _ _ valsS) (Lb.valsProgram.comp dropDescP)
  labR x d a := match d.2.2.2 with
    | some p => stripLab x p a
    | none => Lb.labR x (d.1, d.2.1, d.2.2.1) a
  labD := Lb.labD
  queryR :=
    let I := prodBitEncoding (prodBitEncoding bits (stripDescBits eΞ)) (listBitEncoding (finBitEncoding q))
    let xP : Program ((Context × (ℕ × ℕ × (Ξ × Option ℕ))) × List (Fin q)) Context I bits :=
      (projectFirst _ _).comp (projectFirst _ _)
    let dP : Program ((Context × (ℕ × ℕ × (Ξ × Option ℕ))) × List (Fin q)) (ℕ × ℕ × (Ξ × Option ℕ)) I
      (stripDescBits eΞ) := (projectSecond _ _).comp (projectFirst _ _)
    let oP : Program ((Context × (ℕ × ℕ × (Ξ × Option ℕ))) × List (Fin q)) (Option ℕ) I (optionBitEncoding NB) :=
      (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dP))
    let aP : Program ((Context × (ℕ × ℕ × (Ξ × Option ℕ))) × List (Fin q)) (List (Fin q)) I
      (listBitEncoding (finBitEncoding q)) := projectSecond _ _
    ifProgram ((optionIsSome NB).comp oP) (stripQ.comp ((xP.fanout ((optionGetD NB 0).comp oP)).fanout aP))
      (Lb.queryR.comp ((xP.fanout (dropDescP.comp dP)).fanout aP))
  queryD := Lb.queryD
  readR x d a := by
    rcases d with ⟨tc, t, ξ, o⟩
    cases o with
    | none => simpa using Lb.readR x (tc, t, ξ) a
    | some p => simpa using stripRead x p a
  readD := Lb.readD
  dR := (Lb.dR.1, Lb.dR.2.1, (Lb.dR.2.2, none))
  dD := Lb.dD

/-- The readings with the strips. -/
theorem withStrips_readP_run (x : Context) :
    (withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x =
      (Lb.readP.run x).map (fun d => (d.1, d.2.1, (d.2.2, none))) ++ sP.run x := by
  simp [withStrips]

end StripLabels

/-! ## The places of the readings of the word subdivisions -/

section Places

variable {Ξ : Type} [DecidableEq Ξ] (ξS : Ξ) (yoff offAt : ℕ → ℕ) (farAt dualAt : ℕ → ℕ → ℕ)

/-- The variable read on the side `o` of the letter `k` at the token `t`: the far letter at `false`, the dual letter at
`true`. -/
def sideAt (o : Bool) (t k : ℕ) : ℕ := if o then dualAt t k else farAt t k

/-- **The place of the reading of the side `o` of the letter `k` of the word subdivision with the offset `off`**: the
first descriptor at a token with that offset reading that variable. -/
def posS (l : List (ℕ × ℕ × (Ξ × Option ℕ))) (off k : ℕ) (o : Bool) : ℕ :=
  l.findIdx fun d => decide (offAt d.2.1 = off ∧ d.2.2 = (ξS, some (yoff d.2.1 + sideAt farAt dualAt o d.2.1 k)))

end Places

end SymPlGH.Evaluation.Odd.Record
