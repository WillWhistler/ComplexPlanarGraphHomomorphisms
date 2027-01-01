module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankL

/-!
# The hypotheses of the probe evaluator at the lifts at every instance

Lemma 14.37, read in the labelled frame of Lemmas 13.25, 13.27 and 14.24 (the core read at the right lifts, labels
and twists of its nodes, twisted parts included).

* `gateHL`, `idLHL`, `idProbeHL`: the handles at the lifts of the one-letter gates of the word subdivisions, of the
  identities of the ports and of the identities of one selected letter: the entries of least weight representing their
  local matrices and probe rows at the lifts, in typed coordinates. They represent them when the tables contain these
  matrices and rows (`gateHL_rep`, `idLHL_rep`, `idProbeHL_rep_of_represents`); a gate is read at the fixed
  consistent labels of its letter, its value at the unit being the same at every consistent labelling.
* `nestedL_bankL`: a bank of the probe rows at the lifts at the input words of length at most `K + 2` gives the banks
  of the levels of every word subdivision at a port of a class `portOK` of length at most `K` (`PortNest.LevelBankL`),
  so the subdivision is nested at the lifts with the banks of its levels (`PortNest.NestedL`).
* `probeHypsL_islands_of_represents`: at one instance, the hypotheses `ProbeHypsL` of the probe evaluator at the lifts
  hold for the handles at the lifts of the tables (`localHL`, the strip handle `stripSHL` on `gateHL`, `idProbeHL`,
  `idLHL`, and `leafHL`), at the tests of the closure, local and strip label classes of the island coupons and a class
  `isLeafP` of leaves (`leafHL_rep_of_representsP`), when the strip coupons expand
  to the read gates of their words, the tables contain the local matrices at the lifts of the closure and local
  coupons, of the gates and of the identities of the ports, and represent the probe rows at the lifts of the leaves and
  of the identities of one selected letter, the admitted labellings at the lifts are unique, and a bank of the probe
  rows at the lifts at the input words of length at most `K + 2` lies in the tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The leaf handle at the lifts at the leaves of a class -/

section LeafRepP

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ} {A : SelAlg R}
  {X : CompressedExpansion S} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {P : ProbeTables M hsize Λ val} {wt : Λ → ℕ} {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}

variable (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R) in
/-- **The leaf handle at the lifts represents the probe row at the lifts at the leaves of a class**
(`ProbeHypsL.leafRep` for the leaves `isLeafP`), when the probe rows at the lifts of their expansions are represented
by entries of the tables (Lemma 14.37) at the leaves with tied leg words and the labelling admitted at such a leaf is
unique at every lift. -/
theorem leafHL_rep_of_representsP (isLeafP isLocal isStripP : CExpr S → Bool)
    (hcov : ∀ c : CExpr S, isLeafP c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms)
        (s : H) (svw : List (Σ a : Fin n, Fin (readers a))) (ev : svw.map Sigma.fst = E.2.1) (col : Fin M.blocks),
        ∃ x : P.Entry, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col))
    (huniq : ∀ c : CExpr S, isLeafP c = true → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2, ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ c y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ c y off E ps ℓ' → ℓ = ℓ') :
    ∀ c : CExpr S, ProbeLeaf isLocal isStripP c → isLeafP c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
      ∀ (h : R.Perms) (s : H) (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))), AL.den sv = svw →
      ∀ (ev : svw.map Sigma.fst = E.2.1), (∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1) →
      ∀ col : Fin M.blocks,
      P.Represents (leafHL code hr hrL ws wp A X O Q Cons P wt AL prowL c y off ρ h s sv col)
        (prowL ρ E.2.2 ℓ h s svw ev col) := by
  intro c _ hlf htie E ps hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev _ col
  subst hsv
  have hadm : ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ c y off E ps ℓ := ⟨hc, hy, hfit, hw⟩
  have hex : ∃ x : P.Entry, LeafTie ws c → ∀ (E' : Σ u v, OExpr S u v) (ps' : List ℕ),
      CExpr.expandVars X ws c = some (E', ps') →
      ∀ ℓ', ProbeAdmitsL code hr hrL ws wp A X O Q Cons ρ c y off E' ps' ℓ' →
        ∀ ev' : (AL.den sv).map Sigma.fst = E'.2.1, P.Represents x (prowL ρ E'.2.2 ℓ' h s (AL.den sv) ev' col) := by
    obtain ⟨x, hx⟩ := hcov c hlf htie hE ρ ℓ h s (AL.den sv) ev col
    refine ⟨x, fun _ E' ps' hE' ℓ' hadm' ev' => ?_⟩
    have e' := hE.symm.trans hE'
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [← huniq c hlf ρ y off hE ℓ ℓ' hadm hadm']
    exact hx
  exact choiceEntryW_spec hex htie E ps hE ℓ hadm ev

end LeafRepP

/-! ## The handles at the lifts of the gates and of the identities -/

section GatesL

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q))

/-- **The handle at the lifts of a one-letter gate** (Lemmas 13.25, 14.24 and 14.37): at a port of length at most
`K`, at the right lift `ρ`, the label `h` and the twist `s`, the entry of least weight representing the local matrix at
the lifts of the gate at its fixed labels, into the typed output word at its left lift. -/
def gateHL (K : ℕ) (wt : Λ → ℕ) (a : Fin R₀.letters) (Q : List (Fin R₀.letters)) (ρ : H) (h : R.Perms) (s : H) :
    P.LEntry :=
  if Q.length ≤ K then
    choiceEntryW (P.plw wt) fun x =>
      P.LRepresents x (T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s))
  else none

/-- **The handle at the lifts of the identity of a port** (Lemmas 13.25, 14.24 and 14.37): at a port of length at
most `K`, the entry of least weight representing the local matrix at the lifts of its identity at the label `h` and the
twist `s`, into the typed port at its left lift. A word subdivision on the empty word reads its child after it. -/
def idLHL (K : ℕ) (wt : Λ → ℕ) (Q : List (Fin R₀.letters)) (ρ : H) (h : R.Perms) (s : H) : P.LEntry :=
  if Q.length ≤ K then
    choiceEntryW (P.plw wt) fun x => P.LRepresents x (T.word Q (leftLift T.σ Q ρ))
      (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s))
  else none

/-- **The handle at the lifts of the identity of one selected letter** (Lemmas 13.25, 14.24 and 14.37): the entry
of least weight representing the probe row at the lifts of the identity of the letter at the label `t` and the twist
`g`, at the right lift `ρ`, on the typed selected letter at its left lift. -/
def idProbeHL (wt : Λ → ℕ) (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks) :
    P.Entry :=
  choiceEntryW (P.pew wt) fun e => P.Represents e
    (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
      (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c)

variable {T mat A readers hreaders ML P far dualL nextPort gate gl} {act : H → R.Perms → R.Perms}

/-- **The gate handle at the lifts represents the local matrix at the lifts of the gate** (the hypothesis `hgateE` of
the strip handle at the lifts) at the ports of length at most `K`, at every consistent labelling at the lift: the value
at the unit of the gate at a consistent labelling is its value at the fixed labels (`hgate`), whose local matrices at
the lifts are representatives of the tables. -/
theorem gateHL_rep {wt : Λ → ℕ} (K : ℕ)
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (hcov : ∀ a Q ρ h s, Q.length ≤ K → ∃ a' : Fin P.nL,
      P.lrep a' = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s) ∧
        P.lout a' = T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ)) :
    ∀ a Q ρ h s ℓg, Q.length ≤ K →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      P.LRepresents (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl K wt a Q ρ h s)
        (T.word ([far a] ++ (nextPort a Q ++ [dualL a])) (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) ℓg h s)) := by
  intro a Q ρ h s ℓg hQ hc
  have hval : T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) ℓg h s =
      T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s := by
    unfold LiftedLetters.typedVal
    rw [hgate ρ a Q ℓg hc]
  rw [hval]
  unfold gateHL
  simp only [hQ, ↓reduceIte]
  exact choiceEntryW_spec (P.exists_lrepresents (hcov a Q ρ h s hQ))

/-- **The identity handle at the lifts of a port represents the local matrix at the lifts of its identity** at the
ports of length at most `K`, when these local matrices are representatives of the tables. -/
theorem idLHL_rep {wt : Λ → ℕ} (K : ℕ)
    (hcov : ∀ Q ρ h s, Q.length ≤ K → ∃ a : Fin P.nL,
      P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s) ∧
        P.lout a = T.word Q (leftLift T.σ Q ρ)) :
    ∀ Q ρ h s, Q.length ≤ K →
      P.LRepresents (idLHL T mat A readers hreaders ML P K wt Q ρ h s) (T.word Q (leftLift T.σ Q ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s)) := by
  intro Q ρ h s hQ
  unfold idLHL
  simp only [hQ, ↓reduceIte]
  exact choiceEntryW_spec (P.exists_lrepresents (hcov Q ρ h s hQ))

/-- **The identity handle at the lifts represents the probe row at the lifts of the identity of one selected letter**
(the hypothesis `hidE` of the strip handle at the lifts), when these probe rows are represented by entries of the
tables (Lemma 14.37). -/
theorem idProbeHL_rep_of_represents {wt : Λ → ℕ}
    (hcov : ∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
      ∃ e : P.Entry, P.Represents e
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
          (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c)) :
    ∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
      P.Represents (idProbeHL T mat A readers hreaders ML P wt x t g ρ c)
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
          (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c) :=
  fun x t g ρ c => choiceEntryW_spec (hcov x t g ρ c)

end GatesL

/-! ## The consistency, the probe rows and the local matrices at the lifts -/

namespace LiftedLetters

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ML : MultLines M hsize)

variable (laws) in
/-- **The consistency at the lifts** of the expressions over the untyped datum (Lemmas 13.25, 14.24 and 14.34)Lemmas -/
abbrev consTL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    Prop :=
  fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ

variable (laws) in
/-- **The probe rows at the lifts in typed coordinates** (Lemmas 13.25, 14.24 and 14.37): the probe row of the value
at the lifts after the input list `α_h A_s`, the typed input word at the lift `(left lift) · s`, at the typed output
selected word at its left lift. -/
abbrev prowTL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow :=
  fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
    (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c

variable (laws) in
/-- **The local matrices at the lifts in typed coordinates** (Lemmas 13.25, 14.24 and 14.37): the local matrix of the
value at the lifts after the input list `α_h A_s`, the typed input word at the lift `(left lift) · s`. -/
abbrev lmatTL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat :=
  fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)

end LiftedLetters

/-! ## The banks of the levels of the word subdivisions at the lifts -/

section BanksL

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q))

/-- **The banks of the levels of a word subdivision from a bank of the probe rows at the lifts** (Lemma 14.37 on the
enlarged ports of Lemmas 13.25, 14.24 and 14.37): when the probe rows at the lifts of every node at an input word of
length at most `K + 2` lie in the lines of the tables, at every typed selected word of line letters, the nested
subdivision of a word at a port of the class `portOK` of length at most `K`, at the labels built from those of its
child and the fixed labels of the gates, is nested at the lifts with the banks of its levels: the input of a level is
its port, and the inputs of the two tensor products of its letter update are the next port with the dual letter and
the far letter, of lengths at most `K + 2`. -/
theorem nestedL_bankL (K : ℕ) (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hbank : ∀ (ρ : H) {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) (ℓ : Expr.Labels R.Perms readers e),
      u.length ≤ K + 2 → ∀ (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ x ∈ sv, M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c)) :
    ∀ (W Q' : List (Fin R₀.letters)) {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature (innerPort nextPort W Q') Y)
      (ℓC : Expr.Labels R.Perms readers eC) (ρ : H), portOK W Q' → Q'.length ≤ K →
      PortNest.NestedL (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ
        (PortNest.LevelBankL (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ
          (fun tw l => T.selWord readers hreaders tw l)
          (fun ρ {u v} e ℓ h s tv ev c => ML.mrow
            (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
            (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c) P)
        W Q' eC ℓC ρ (nestStrip far dualL nextPort gate W Q' eC) (nestLabL far dualL nextPort gate gl W Q' eC ℓC)
  | [], Q', _, eC, ℓC, ρ, _, _ => PortNest.NestedL.nil Q' eC ℓC ρ
  | a :: W, Q', _, eC, ℓC, ρ, hOK, hQ => by
      have hn := hport a W Q' hOK
      have ih := nestedL_bankL K portOK hport hbank W (nextPort a Q') eC ℓC (leftLift T.σ [dualL a] ρ) hn.1
        (by rw [hn.2]; exact hQ)
      have bk : PortNest.LevelBankL (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ
          (fun tw l => T.selWord readers hreaders tw l)
          (fun ρ {u v} e ℓ h s tv ev c => ML.mrow
            (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
            (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c) P
          ρ a Q' (nestStrip far dualL nextPort gate W (nextPort a Q') eC)
          (nestLabL far dualL nextPort gate gl (a :: W) Q' eC ℓC) := by
        refine ⟨fun h s tv ev hl c => hbank ρ _ _ (by dsimp only; omega) h s _ _ hl c,
          fun tv ev hl c => hbank ρ _ _ ?_ 1 1 _ _ hl c, fun tv ev hl c => hbank ρ _ _ ?_ 1 1 _ _ hl c⟩
        · simp only [List.length_append, List.length_singleton, hn.2]
          omega
        · simp only [List.length_append, List.length_singleton, hn.2]
          omega
      exact PortNest.NestedL.cons a W Q' eC ℓC ρ _ _ ih bk

end BanksL

/-! ## The hypotheses of the probe evaluator at the lifts at one instance -/

section IslandsL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The hypotheses of the probe evaluator at the lifts at one instance** (Lemmas 13.25, 13.27, 14.24 and 14.37): for
the handles at the lifts of the tables, at the tests of the four label classes, when
* the word coordinates of the word nodes are bounded and the outputs of the closure and local coupons have length at
  most `K`;
* the strip coupons expand to the read gates of their words (P2(a), the empty word included) at input ports of a class
  `portOK` of their words, the crossing of each letter keeping the class of the rest of the word and the length of the
  port; the gates carry consistent labels of top label `1` at every lift, with the value at the unit of their fixed
  labels;
* the tables contain the local matrices at the lifts of the closure and local coupons, of the gates and of the
  identities of the ports of length at most `K`, and represent the probe rows at the lifts of the leaves and of the
  identities of one selected letter, the labelling admitted at the lifts at a local coupon or a leaf being unique;
* the probe rows at the lifts of the nodes at the input words of length at most `K + 2` lie in the lines of the
  tables (a bank, Lemma 14.37).
The specification of the strip handle at the lifts is `stripSHL_rep`. -/
theorem probeHypsL_islands_of_represents (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R₀.signature → List ℕ) (OA : SelAlg R)
    (AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)) (P : ProbeTables M hsize Λ val)
    (X : CompressedExpansion R₀.signature) (O : ℕ → OA.Sel) (Q : CExpr R₀.signature → OA.Sel → Prop)
    (closeL localL stripL : ℕ → Bool) (isLeafP : CExpr R₀.signature → Bool) (K : ℕ) (wt : Λ → ℕ)
    (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms readers (gate a Q'))
    (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htopL : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hout : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e → vs.length ≤ K)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hgate : ∀ ρ a Q' ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q') ℓg =
        T.unitL laws mat A readers hreaders ρ (gate a Q') (gl a Q'))
    (hgl : ∀ ρ a Q', R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') (gl a Q'))
    (htop : ∀ ρ a Q' ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') ℓg →
      Expr.top (gate a Q') ℓg = 1)
    (huniqL : ∀ (l : ℕ) (s₀ t : ℕ × Bool), (closeL l || localL l) = true → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws (.table l s₀ t) = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ (.table l s₀ t) y off E ps
          ℓ →
        ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ (.table l s₀ t) y off E ps
          ℓ' → ℓ = ℓ')
    (hcovL : ∀ l us vs e, (closeL l || localL l) = true → X.table l us vs = some e →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H),
        ∃ a, P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ (us.map X.letterOf) ρ * s) ρ e
            ℓ h s) ∧
          P.lout a = T.word (vs.map X.letterOf) (leftLift T.σ (vs.map X.letterOf) ρ))
    (hcovF : ∀ c : CExpr R₀.signature, isLeafP c = true → LeafTie ws c →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
        ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (h : R.Perms) (s : H)
        (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (ev : svw.map Sigma.fst = E.2.1) (col : Fin M.blocks),
        ∃ x : P.Entry,
          P.Represents x (T.prowTL laws mat A readers hreaders ML ρ E.2.2 ℓ h s svw ev col))
    (huniqF : ∀ c : CExpr R₀.signature, isLeafP c = true → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ)
      {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ c y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) ρ c y off E ps ℓ' → ℓ = ℓ')
    (hcovG : ∀ a Q' ρ h s, Q'.length ≤ K → ∃ a' : Fin P.nL,
      P.lrep a' =
          ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q' ρ * s) ρ (gate a Q') (gl a Q') h s) ∧
        P.lout a' = T.word ([far a] ++ (nextPort a Q' ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q' ++ [dualL a])) ρ))
    (hcovId : ∀ Q' ρ h s, Q'.length ≤ K → ∃ a : Fin P.nL,
      P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q' ρ * s) ρ (Expr.id Q') 1 h s) ∧
        P.lout a = T.word Q' (leftLift T.σ Q' ρ))
    (hcovI : ∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
      ∃ e : P.Entry, P.Represents e
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
          (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c))
    (hbank : ∀ (ρ : H) {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) (ℓ : Expr.Labels R.Perms readers e),
      u.length ≤ K + 2 → ∀ (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)),
      (∀ x ∈ sv, M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c)) :
    ProbeHypsL code hr hrL outP ws wp OA T.σ AL P (isLocalC closeL localL) (isStripC stripL) isLeafP
      (localHL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) P wt T.σ (fun w l => T.word w l)
        (T.lmatTL laws mat A readers hreaders ML))
      (stripSHL code act inProgram outP ws X AL P T.σ far dualL nextPort stripOf
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl K wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P K wt))
      (leafHL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) P wt AL
        (T.prowTL laws mat A readers hreaders ML)) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML) where
  wordBound := hwb
  localOut := localOut_of_table closeL localL K hout
  localRep := localHL_rep closeL localL huniqL hcovL
  leafRep := leafHL_rep_of_representsP (fun tw l => T.selWord readers hreaders tw l) isLeafP _ _ hcovF huniqF
  stripRep := stripSHL_rep T ML hA hT hR couponLetters K portOK hport far dualL gate gl closeL localL stripL hinP houtP
    htopL hwb hX hportX hgate hgl htop (gateHL_rep K hgate hcovG) (idLHL_rep K hcovId)
    (idProbeHL_rep_of_represents hcovI)
    (fun W Q' _ eC ℓC ρ hOK hQ _ => nestedL_bankL T ML P far dualL nextPort gate gl K portOK hport hbank W Q' eC ℓC ρ
      hOK hQ)
    (fun Q' _ eC ℓC ρ hQ _ h s tv ev hl c => hbank ρ eC ℓC (by omega) h s _ _ hl c)
  bank := LiftedLetters.probeBankL_of_bank T ML P _ _ _ (Nat.le_add_right K 2) hbank

end IslandsL

end SymPlGH.Evaluation.Odd.Record
