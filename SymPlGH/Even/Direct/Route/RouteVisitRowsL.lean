module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeAll
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes

/-!
# The rows of the visits of a core at the lifts

Lemma 14.37, read in the labelled frame of Lemma 14.24.

The probe evaluator at the lifts represents, at every node of the enlarged form, the probe row at the lifts of its
expansion in typed coordinates (`LiftedLetters.evalPL_spec_lift`): the laws of the probe rows at the lifts hold with
the rows read off the probe rows (`LiftedLetters.liftedProbeLaws_read`), so no family of word lines enters. The entry
of a visit of a core is the evaluator at the node of the visit, at its right lift, label and twist
(`CoreVisit.entryOf`), so it represents the probe row of the value at the lifts of the expansion of the node after the
input list of the visit (`CoreVisit.entryOf_represents_lift`). At the route, with the right lift of a visit as its typed
lift, this is the representation field of the rows of a visit (`routeVisitRows_hrep`, `routeVisitRows_of_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

variable (laws) in
/-- **The rows at the lifts read off the probe rows** (Lemmas 14.24 and 14.37): the full row read off the probe
row at the lifts of the value after the input list `α_h A_s`, at the input lines of the typed input selected word at
its left lift. -/
abbrev readRowTL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : TSel readers, tu.map Sigma.fst = u → tv.map Sigma.fst = v → Fin M.blocks → M.FullRow :=
  fun ρ {u v} e ℓ h s tu tv eu ev c =>
    M.readRow hsize (T.selWord readers hreaders tu (leftLift T.σ u ρ)) (T.letters_selWord readers hreaders tu _ eu) c
      (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)

/-- **The probe rows at the lifts satisfy the laws of the probe evaluator, with the rows read off the probe rows**
(Lemmas 14.24 and 14.37): as `liftedProbeLaws_lift`, with the rows at the label and the twist `1`
the read-offs of the probe rows (`readRowTL`) in place of the full rows of a family of word lines. -/
theorem liftedProbeLaws_read (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hS : T.ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) :
    LiftedProbeLaws hsize T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s))
      (T.readRowTL laws readers hreaders mat A ML) where
  toLiftedSelLaws := liftedSelLaws_lift (laws := laws) (A := A) (act := act) T readers hreaders mat couponOutL
    couponLetters
  mv_take := fun g l k tw => (T.moveSel_take (hreaders := hreaders) g k l tw).symm
  mv_drop := fun g l k tw => T.moveSel_drop (hreaders := hreaders) g k l tw
  mv_mv := fun g' g b d tw => T.moveSel_moveSel readers hreaders hS g' g (d⁻¹ * b) tw b d rfl
  letters_tySel := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).letters_tySel
  tySel_append := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).tySel_append
  prow_support := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_support
  prow_comp := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_comp
  prow_tensor := (T.liftedProbeRules_lift readers hreaders mat ML hA hT).prow_tensor
  read_one := fun _ {_u _v} _ _ _ _ _ _ _ _ _ _ _ => rfl

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The probe evaluator at the lifts represents the probe row at the lifts in typed coordinates**
(Lemmas 14.24 and 14.37): `evalPL_spec` at the laws of the probe rows of the values at the lifts
(`liftedProbeLaws_read`). On a node of the enlarged form whose expansion has an input word of length at most `K`, at a
right lift `ρ`, a consistent labelling at the lift agreeing with the tuple and the turn tuple, a label `h` and a twist
`s`, and an output selected word read at the lift from an input selected word, whose typed selected word at its left
lift is of line letters, the entry represents the probe row of the value at the lifts after `α_h A_s`, the typed input
word at the lift `(left lift) · s`, at the typed output selected word at its left lift. -/
theorem evalPL_spec_lift (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hS : T.ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
    {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ} {Asel : SelAlg R}
    {AL : LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders)} {P : ProbeTables M hsize Λ val}
    {isLocal isStripP isLeafP : CExpr S → Bool}
    {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
    {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
      (Fin M.blocks → P.Entry) → P.Entry}
    {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
    {X : CompressedExpansion S} {O : ℕ → Asel.Sel} {Q : CExpr S → Asel.Sel → Prop} {K : ℕ}
    (HP : ProbeHypsL code hr hrL outP ws wp Asel T.σ AL P isLocal isStripP isLeafP LH SH PH X O Q K
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (c : CExpr S) (hfor : ProbeForm isLocal isStripP isLeafP c) (hpw : ProbeWords ws isLocal isStripP c)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (hK : E.1.length ≤ K)
    (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp Asel O Q c off)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel O c off)) (h : R.Perms) (s : H)
    (sv : AL.Sel) (svw : TSel readers) (hsv : AL.den sv = svw) (ev : svw.map Sigma.fst = E.2.1)
    (hl : ∀ x ∈ T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ), M.isLine x.1)
    (su : TSel readers) (hsu : su.map Sigma.fst = E.1)
    (hgh : svw = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su))
    (col : Fin M.blocks) :
    P.Represents (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ h s sv col)
      (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s)
        (T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ)) (T.letters_selWord readers hreaders svw _ ev) col) :=
  evalPL_spec (T.liftedProbeLaws_read readers hreaders mat A couponOutL ML hA hT hS couponLetters) HP hinP houtP htop
    c hfor hpw hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col

end LiftedLetters

/-! ## The entries of the visits at the lifts -/

namespace CoreVisit

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d : ℕ} {Z : Type}
  {Wk : CoreWalk R S H d (T.moveSel readers hreaders) Z} (Ev : CoreEval Wk M hsize Λ val)

/-- **The entry of a visit represents the probe row at the lifts of the expansion of its node**
(Lemmas 14.24 and 14.37):
the entry of a visit is the evaluator at the lifts on its node at its right lift, label and
twist (`entryOf`); at every tuple of the domain where the labelling of the expansion is consistent at the right lift
and agrees with the tuple and the turn tuple, and the output selected word is read at the lift from an input selected
word, at the label of the visit, it represents, at every column, the probe row of the value at the lifts of the
expansion after the input list of the visit, the typed input word at `(left lift) · s`. -/
theorem entryOf_represents_lift (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hS : T.ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (hact : Wk.act = act) {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
    {wp : CExpr S → List ℕ} {Asel : SelAlg R} (isLeafP : CExpr S → Bool) (X : CompressedExpansion S)
    (O : Z → ℕ → Asel.Sel) (Q : Z → CExpr S → Asel.Sel → Prop) (K : ℕ) (D : Z → Prop)
    (HP : ∀ z, D z → ProbeHypsL Wk.code hr hrL Wk.outP Wk.ws wp Asel T.σ (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP
      isLeafP (Ev.LH z) (Ev.SH z) (Ev.PH z) X (O z) (Q z) K
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      Wk.outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X Wk.ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (vis : CoreVisit.Of Wk) (hfor : ProbeForm Ev.isLocal Ev.isStripP isLeafP vis.row.node)
    (hpw : ProbeWords Wk.ws Ev.isLocal Ev.isStripP vis.row.node) {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws vis.row.node = some (E, ps)) (hK : E.1.length ≤ K)
    (ℓ₀ : Z → Expr.Labels R.Perms readers E.2.2)
    (hc : ∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers vis.row.ρ E.2.2 (ℓ₀ z))
    (hy : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) ps (vis.row.y z))
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) (Q z) vis.row.node vis.row.off)
    (hw : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) (wordCoords Wk.ws X wp vis.row.node)
      (oracleTurns hr Asel (O z) vis.row.node vis.row.off))
    (ev : ∀ z, D z → ((Wk.AL z).den (vis.sv z)).map Sigma.fst = E.2.1)
    (hl : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders ((Wk.AL z).den (vis.sv z)) (leftLift T.σ E.2.1 vis.row.ρ),
      M.isLine x.1)
    (su : Z → TSel readers) (hsu : ∀ z, D z → (su z).map Sigma.fst = E.1)
    (hgh : ∀ z, D z → (Wk.AL z).den (vis.sv z) = T.outSelL readers hreaders couponOutL vis.row.ρ E.2.2 (ℓ₀ z)
      (T.moveSel readers hreaders (vis.tw z) (leftLift T.σ E.1 vis.row.ρ) (su z)))
    (z : Z) (hz : D z) (col : Fin M.blocks) :
    Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
      (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 vis.row.ρ * vis.s) vis.row.ρ E.2.2 (ℓ₀ z)
          (vis.tw z) vis.s)
        (T.selWord readers hreaders ((Wk.AL z).den (vis.sv z)) (leftLift T.σ E.2.1 vis.row.ρ))
        (T.letters_selWord readers hreaders ((Wk.AL z).den (vis.sv z)) _ (ev z hz)) col) := by
  subst hact
  exact T.evalPL_spec_lift readers hreaders mat A couponOutL ML hA hT hS couponLetters (HP z hz) hinP houtP htop
    vis.row.node hfor hpw hE hK vis.row.ρ (ℓ₀ z) (vis.row.y z) vis.row.off (hc z hz) (hy z hz) (hfit z hz)
    (hw z hz) (vis.tw z) vis.s (vis.sv z) _ rfl (ev z hz) (hl z hz) (su z) (hsu z hz) (hgh z hz) col

end CoreVisit

end SymPlGH.Evaluation.Odd.Record

/-! ## The representation field of the rows of a visit of a core of the route -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)
open SymPlGH.Core (LabelCongruence)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' N : ℕ}
  {Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d'
    ((routeLifted C f conj s).moveSel readers hreaders) (Fin N → Fin q)}
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The representation field of the rows of a visit of a core of the route** (Lemmas 14.24 and 14.37): with the right
lift of the visit as its typed lift, the node of the rows the expansion of the node of the visit,
the twist of the rows the twist of the visit and the output selections the denotations of the output selected words of
the visit, the entries of the visit represent the probe rows of the value at the lifts (`entryOf_represents_lift`). -/
theorem routeVisitRows_hrep (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hS : (routeLifted C f conj s).ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hact : Wk.act = act) {hrT : ∀ a, (C.datum f conj).readerCount a ≤ d'} {hrL : ∀ a, readers a ≤ d'}
    {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ} {Asel : SelAlg (C.datum f conj)}
    (isLeafP : CExpr (routeSignatureM C₀ f conj) → Bool) (X : CompressedExpansion (routeSignatureM C₀ f conj))
    (O : (Fin N → Fin q) → ℕ → Asel.Sel) (Q : (Fin N → Fin q) → CExpr (routeSignatureM C₀ f conj) → Asel.Sel → Prop)
    (KB : ℕ)
    (HP : ∀ z, D z → ProbeHypsL Wk.code hrT hrL Wk.outP Wk.ws wp Asel (routeLifted C f conj s).σ (Wk.AL z) Ev.P
      Ev.isLocal Ev.isStripP isLeafP (Ev.LH z) (Ev.SH z) (Ev.PH z) X (O z) (Q z) KB
      (fun ρ {_u _v} e ℓ => (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
        (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ e ℓ)
      ((routeLifted C f conj s).outSelL readers hreaders couponOutL) (fun w l => (routeLifted C f conj s).word w l)
      (fun tw l => (routeLifted C f conj s).selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers
          hreaders (leftLift (routeLifted C f conj s).σ u ρ * t) ρ e ℓ h t)
        ((routeLifted C f conj s).selWord readers hreaders tv (leftLift (routeLifted C f conj s).σ v ρ))
        ((routeLifted C f conj s).letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers
        hreaders (leftLift (routeLifted C f conj s).σ u ρ * t) ρ e ℓ h t)))
    (hinP : ∀ (c : CExpr (routeSignatureM C₀ f conj)) {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) → Wk.inProgram c = wordPerm (routeLifted C f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (routeSignatureM C₀ f conj)) {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
        Wk.outP c = wordPerm (routeLifted C f conj s).σ E.2.1)
    (htop : ∀ c : CExpr (routeSignatureM C₀ f conj), IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm R) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2),
        (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
          ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ E.2.2 ℓ →
        SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (vis : CoreVisit.Of Wk) (hfor : ProbeForm Ev.isLocal Ev.isStripP isLeafP vis.row.node)
    (hpw : ProbeWords Wk.ws Ev.isLocal Ev.isStripP vis.row.node)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws vis.row.node = some (E, ps)) (hK : E.1.length ≤ KB)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2)
    (hc : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers vis.row.ρ E.2.2 (ℓ₀ z))
    (hy : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) ps (vis.row.y z))
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) (Q z) vis.row.node vis.row.off)
    (hw : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) (wordCoords Wk.ws X wp vis.row.node)
      (oracleTurns hrT Asel (O z) vis.row.node vis.row.off))
    (ev : ∀ z, D z → ((Wk.AL z).den (vis.sv z)).map Sigma.fst = E.2.1)
    (hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders ((Wk.AL z).den (vis.sv z))
      (leftLift (routeLifted C f conj s).σ E.2.1 vis.row.ρ), M.isLine x.1)
    (su : (Fin N → Fin q) → TSel readers) (hsu : ∀ z, D z → (su z).map Sigma.fst = E.1)
    (hgh : ∀ z, D z → (Wk.AL z).den (vis.sv z) = (routeLifted C f conj s).outSelL readers hreaders couponOutL
      vis.row.ρ E.2.2 (ℓ₀ z) ((routeLifted C f conj s).moveSel readers hreaders (vis.tw z)
        (leftLift (routeLifted C f conj s).σ E.1 vis.row.ρ) (su z))) :
    ∀ col z, ok vis.row.ρ col → ∀ hz : D z,
      Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
        (ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
            (leftLift (routeLifted C f conj s).σ E.1 (id vis.row.ρ) * vis.s) (id vis.row.ρ) E.2.2 (ℓ₀ z) (vis.tw z)
            vis.s)
          ((routeLifted C f conj s).selWord readers hreaders ((Wk.AL z).den (vis.sv z))
            (leftLift (routeLifted C f conj s).σ E.2.1 (id vis.row.ρ)))
          ((routeLifted C f conj s).letters_selWord readers hreaders ((Wk.AL z).den (vis.sv z))
            (leftLift (routeLifted C f conj s).σ E.2.1 (id vis.row.ρ)) (ev z hz)) col) :=
  fun col z _ hz => CoreVisit.entryOf_represents_lift (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A
    couponOutL ML Ev hA hT hS couponLetters hact isLeafP X O Q KB D HP hinP houtP htop vis hfor hpw hE hK ℓ₀ hc hy hfit
    hw ev hl su hsu hgh z hz col

/-- **The rows of a visit of a core of the route from the probe evaluator at the lifts**
(Lemmas 14.24 and 14.37): the node
of the rows is the expansion of the node of the visit at its right lift, the twist of the
rows the twist of the visit, the output selections the denotations of the output selected words of the visit, and the
representation field is `routeVisitRows_hrep`; the readings at the root, the commuting legs and lines, the top label
and the congruences are the remaining fields. -/
def routeVisitRows_of_eval (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hS : (routeLifted C f conj s).ActsOnSorts readers hreaders act)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hact : Wk.act = act) {hrT : ∀ a, (C.datum f conj).readerCount a ≤ d'} {hrL : ∀ a, readers a ≤ d'}
    {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ} {Asel : SelAlg (C.datum f conj)}
    (isLeafP : CExpr (routeSignatureM C₀ f conj) → Bool) (X : CompressedExpansion (routeSignatureM C₀ f conj))
    (O : (Fin N → Fin q) → ℕ → Asel.Sel) (Q : (Fin N → Fin q) → CExpr (routeSignatureM C₀ f conj) → Asel.Sel → Prop)
    (KB : ℕ)
    (HP : ∀ z, D z → ProbeHypsL Wk.code hrT hrL Wk.outP Wk.ws wp Asel (routeLifted C f conj s).σ (Wk.AL z) Ev.P
      Ev.isLocal Ev.isStripP isLeafP (Ev.LH z) (Ev.SH z) (Ev.PH z) X (O z) (Q z) KB
      (fun ρ {_u _v} e ℓ => (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
        (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ e ℓ)
      ((routeLifted C f conj s).outSelL readers hreaders couponOutL) (fun w l => (routeLifted C f conj s).word w l)
      (fun tw l => (routeLifted C f conj s).selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers
          hreaders (leftLift (routeLifted C f conj s).σ u ρ * t) ρ e ℓ h t)
        ((routeLifted C f conj s).selWord readers hreaders tv (leftLift (routeLifted C f conj s).σ v ρ))
        ((routeLifted C f conj s).letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers
        hreaders (leftLift (routeLifted C f conj s).σ u ρ * t) ρ e ℓ h t)))
    (hinP : ∀ (c : CExpr (routeSignatureM C₀ f conj)) {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) → Wk.inProgram c = wordPerm (routeLifted C f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (routeSignatureM C₀ f conj)) {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
        Wk.outP c = wordPerm (routeLifted C f conj s).σ E.2.1)
    (htop : ∀ c : CExpr (routeSignatureM C₀ f conj), IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm R) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2),
        (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
          ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ E.2.2 ℓ →
        SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hpos : ∀ a, 0 < readers a)
    (vis : CoreVisit.Of Wk) (hfor : ProbeForm Ev.isLocal Ev.isStripP isLeafP vis.row.node)
    (hpw : ProbeWords Wk.ws Ev.isLocal Ev.isStripP vis.row.node)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws vis.row.node = some (E, ps)) (hK : E.1.length ≤ KB)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2)
    (hc : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers vis.row.ρ E.2.2 (ℓ₀ z))
    (hy : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) ps (vis.row.y z))
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) (Q z) vis.row.node vis.row.off)
    (hw : ∀ z, D z → Agrees Wk.code hrL E.2.2 (ℓ₀ z) (wordCoords Wk.ws X wp vis.row.node)
      (oracleTurns hrT Asel (O z) vis.row.node vis.row.off))
    (ev : ∀ z, D z → ((Wk.AL z).den (vis.sv z)).map Sigma.fst = E.2.1)
    (hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders ((Wk.AL z).den (vis.sv z))
      (leftLift (routeLifted C f conj s).σ E.2.1 vis.row.ρ), M.isLine x.1)
    (su : (Fin N → Fin q) → TSel readers) (hsu : ∀ z, D z → (su z).map Sigma.fst = E.1)
    (hgh : ∀ z, D z → (Wk.AL z).den (vis.sv z) = (routeLifted C f conj s).outSelL readers hreaders couponOutL
      vis.row.ρ E.2.2 (ℓ₀ z) ((routeLifted C f conj s).moveSel readers hreaders (vis.tw z)
        (leftLift (routeLifted C f conj s).σ E.1 vis.row.ρ) (su z)))
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE E.1))
    (hν : IsOnes _ ν)
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op vis.row.ρ E.2.2 D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op vis.row.ρ
      (readsOn (S := routeSignatureM C₀ f conj) E.2.1) D
      (fun z => selReadsLabelsOn E.2.1 (TSel.orFirst hpos E.2.1 ((Wk.AL z).den (vis.sv z)))
        (TSel.letters_orFirst hpos _ _)))
    (htopN : ∀ z, D z → CoreVisit.topOf Wk vis z = SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 (ℓ₀ z))
    (htopc : ∀ col, LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (CoreVisit.topOf Wk vis))
    (htwc : ∀ col, LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) vis.tw) :
    RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id vis where
  u := E.1
  v := E.2.1
  eN := E.2.2
  sT := vis.s
  ν := ν
  hν := hν
  tv := fun z => TSel.orFirst hpos E.2.1 ((Wk.AL z).den (vis.sv z))
  htv := fun z => TSel.letters_orFirst hpos _ _
  ℓ₀ := ℓ₀
  hcons := hc
  hcomm := hcomm
  hreads := hreads
  hl := fun z hz => by
    simp only [TSel.orFirst_of_letters hpos (ev z hz)]
    exact hl z hz
  hrep := fun col z hok hz => by
    have h := routeVisitRows_hrep C f conj s laws C₀ A act readers hreaders couponOutL ML Ev ok D hA hT hS
      couponLetters hact isLeafP X O Q KB HP hinP houtP htop vis hfor hpw hE hK ℓ₀ hc hy hfit hw ev hl su hsu hgh col z
      hok hz
    convert h using 3
    exact TSel.orFirst_of_letters hpos (ev z hz)
  htop := htopN
  htopc := htopc
  htwc := htwc

end SymPlGH.Record.Direct
