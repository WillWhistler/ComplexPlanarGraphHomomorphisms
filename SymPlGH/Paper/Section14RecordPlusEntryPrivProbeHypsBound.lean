module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHypsL

/-!
# The hypotheses of the probe evaluator at the lifts with the handles of the gates at a larger bound (Lemma 14.43)

The handles of the gates and of the identities of the ports read their
ports up to a bound `KH`; at the ports of length at most `K ≤ KH` they represent the local matrices of the gates and
of the identities whenever the tables contain them there (`gateHL_rep_le`, `idLHL_rep_le`). So the hypotheses of the
probe evaluator at the lifts at one instance hold at the bound `K` with the handles of the gates and of the identities
at the bound `KH` (`probeHypsL_islands_of_representsK`), from tables containing the local matrices of the gates and
of the identities only at the ports of length at most `K`.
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

section GatesLe

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {ML : MultLines M hsize} {P : ProbeTables M hsize Λ val}
  {far dualL : Fin R₀.letters → Fin R₀.letters}
  {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
  {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
  {gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)} {act : H → R.Perms → R.Perms}

/-- **The gate handle at the bound `KH` represents the local matrix at the lifts of the gate at the ports of length at
most `K ≤ KH`**, when the tables contain the local matrices of the gates there. -/
theorem gateHL_rep_le {wt : Λ → ℕ} (K KH : ℕ) (hKH : K ≤ KH)
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (hcov : ∀ a Q ρ h s, Q.length ≤ K → ∃ a' : Fin P.nL,
      P.lrep a' = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s) ∧
        P.lout a' = T.word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ)) :
    ∀ a Q ρ h s ℓg, Q.length ≤ K →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      P.LRepresents (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl KH wt a Q ρ h s)
        (T.word ([far a] ++ (nextPort a Q ++ [dualL a])) (leftLift T.σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) ℓg h s)) := by
  intro a Q ρ h s ℓg hQ hc
  have hval : T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) ℓg h s =
      T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (gate a Q) (gl a Q) h s := by
    unfold LiftedLetters.typedVal
    rw [hgate ρ a Q ℓg hc]
  rw [hval]
  unfold gateHL
  simp only [hQ.trans hKH, ↓reduceIte]
  exact choiceEntryW_spec (P.exists_lrepresents (hcov a Q ρ h s hQ))

/-- **The identity handle at the bound `KH` represents the local matrix at the lifts of the identity of a port of
length at most `K ≤ KH`**, when the tables contain these local matrices. -/
theorem idLHL_rep_le {wt : Λ → ℕ} (K KH : ℕ) (hKH : K ≤ KH)
    (hcov : ∀ Q ρ h s, Q.length ≤ K → ∃ a : Fin P.nL,
      P.lrep a = ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s) ∧
        P.lout a = T.word Q (leftLift T.σ Q ρ)) :
    ∀ Q ρ h s, Q.length ≤ K →
      P.LRepresents (idLHL T mat A readers hreaders ML P KH wt Q ρ h s) (T.word Q (leftLift T.σ Q ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q ρ * s) ρ (Expr.id Q) 1 h s)) := by
  intro Q ρ h s hQ
  unfold idLHL
  simp only [hQ.trans hKH, ↓reduceIte]
  exact choiceEntryW_spec (P.exists_lrepresents (hcov Q ρ h s hQ))

end GatesLe

section IslandsLK

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The hypotheses of the probe evaluator at the lifts at one instance, the handles of the gates and of the identities
at a bound `KH ≥ K`**: as
`probeHypsL_islands_of_represents`, for the handles at the lifts of the tables, at the tests of the four label classes, when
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
  tables (a bank).
The specification of the strip handle at the lifts is `stripSHL_rep`. -/
theorem probeHypsL_islands_of_representsK (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (inProgram outP : CExpr R₀.signature → H)
    (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R₀.signature → List ℕ) (OA : SelAlg R)
    (AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)) (P : ProbeTables M hsize Λ val)
    (X : CompressedExpansion R₀.signature) (O : ℕ → OA.Sel) (Q : CExpr R₀.signature → OA.Sel → Prop)
    (closeL localL stripL : ℕ → Bool) (isLeafP : CExpr R₀.signature → Bool) (K KH : ℕ) (hKH : K ≤ KH) (wt : Λ → ℕ)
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
        (gateHL T mat A readers hreaders ML P far dualL nextPort gate gl KH wt)
        (idProbeHL T mat A readers hreaders ML P wt) (idLHL T mat A readers hreaders ML P KH wt))
      (leafHL code hr hrL ws wp OA X O Q (T.consTL laws mat A act readers) P wt AL
        (T.prowTL laws mat A readers hreaders ML)) X O Q K (T.consTL laws mat A act readers)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (T.prowTL laws mat A readers hreaders ML) (T.lmatTL laws mat A readers hreaders ML) where
  wordBound := hwb
  localOut := localOut_of_table closeL localL K hout
  localRep := localHL_rep closeL localL huniqL hcovL
  leafRep := leafHL_rep_of_representsP (fun tw l => T.selWord readers hreaders tw l) isLeafP _ _ hcovF huniqF
  stripRep := stripSHL_rep T ML hA hT hR couponLetters K portOK hport far dualL gate gl closeL localL stripL hinP houtP
    htopL hwb hX hportX hgate hgl htop (gateHL_rep_le K KH hKH hgate hcovG) (idLHL_rep_le K KH hKH hcovId)
    (idProbeHL_rep_of_represents hcovI)
    (fun W Q' _ eC ℓC ρ hOK hQ _ => nestedL_bankL T ML P far dualL nextPort gate gl K portOK hport hbank W Q' eC ℓC ρ
      hOK hQ)
    (fun Q' _ eC ℓC ρ hQ _ h s tv ev hl c => hbank ρ eC ℓC (by omega) h s _ _ hl c)
  bank := LiftedLetters.probeBankL_of_bank T ML P _ _ _ (Nat.le_add_right K 2) hbank

end IslandsLK
end SymPlGH.Evaluation.Odd.Record
