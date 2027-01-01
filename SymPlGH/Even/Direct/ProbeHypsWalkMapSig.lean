module

public import SymPlGH.Even.Direct.ProbeHypsMapSig
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWith
public import SymPlGH.Even.Direct.Core.CoreFitsMapSig

/-!
# The hypotheses of the probe evaluator of a core with its coupons mapped

Lemmas 14.36 and 14.37, read in the labelled frame of Lemma 14.24, along a map of coupon signatures keeping the words
and the matrices of the coupons (as the embedding of a datum into the datum with mirrors).

The probe evaluator of a core with its coupons mapped, at input and output permutations agreeing with those of the
walk on the mapped expressions (`CoreEval.mapSigWith`), reads its tests and handles at the mapped expressions. So the
hypotheses of the probe evaluator at the lifts pass from the walk to the walk with its coupons mapped
(`ProbeHypsL.coreMapSigWith`, from `ProbeHypsL.mapSigWith`). At lifted letters, with the consistent labellings, the
output selected words, the probe rows and the local matrices at the lifts read at the matrices of the coupons, these
are kept along the map when the matrix of every image coupon is that of the coupon and the outputs of the coupons are
kept (`LiftedLetters.cons_mapSig`, `LiftedLetters.outSelL_mapSig`, `LiftedLetters.typedVal_mapSig`), and the turns of
the oracle are those of the node (`oracleTurns_mapSig`): the hypotheses at the walk with its coupons mapped follow from
those at the walk, the tests false at the empty reader layer, the word coordinates and the conditions of the oracle
agreeing on the mapped nodes, and the expansion of a mapped node the mapped expansion of the node
(`ProbeHypsL.coreMapSigWithL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S S' : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
  {f : Fin S.coupons → Fin S'.coupons} {hin : ∀ k, S'.input (f k) = S.input k}
  {hout : ∀ k, S'.output (f k) = S.output k} {i o : CExpr S' → H}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {A A' : SelAlg R} {lift : Fin n → H}
  {isLeafP : CExpr S → Bool}
  {X : CompressedExpansion S} {X' : CompressedExpansion S'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
  {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A'.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {Cons' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {outSelL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {prowL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  {lmatL' : H → ∀ {u v : List (Fin n)} (e : Expr S' u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}

/-- **The hypotheses of the probe evaluator at the lifts of a core with its coupons mapped** (Lemma 14.37):
at the walk with its coupons mapped at permutations `i`, `o`, `o` agreeing with the output permutations of the walk on
the mapped expressions, and its probe evaluator (`CoreEval.mapSigWith`), they hold when they hold at the walk, under
the hypotheses of `ProbeHypsL.mapSigWith`. -/
theorem ProbeHypsL.coreMapSigWith (z : Fin N → Fin q)
    (HP : ProbeHypsL Wk.code hr hrL Wk.outP Wk.ws wp A lift (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP isLeafP (Ev.LH z)
      (Ev.SH z) (Ev.PH z) X O Q K Cons outSelL ty tySel prowL lmatL)
    (hf : Function.Injective f) (h0 : Ev.isLocal (.select []) = false) (h0s : Ev.isStripP (.select []) = false)
    (h0l : isLeafP (.select []) = false) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
    (hwp : ∀ c, wp' (CExpr.mapSig f c) = wp c)
    (hX : ∀ c, CExpr.expandVars X' Wk.ws (CExpr.mapSig f c) = (CExpr.expandVars X Wk.ws c).map (mapRes f hin hout))
    (hfit : ∀ c off, OracleFits wp' A' O' Q' (CExpr.mapSig f c) off ↔ OracleFits wp A O Q c off)
    (hturn : ∀ c off, OracleFits wp A O Q c off →
      oracleTurns hr A' O' (CExpr.mapSig f c) off = oracleTurns hr A O c off)
    (hcons : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      Cons' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) ↔ Cons ρ e ℓ)
    (houtSel : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) tu,
      outSelL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) tu = outSelL ρ e ℓ tu)
    (hprow : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms)
      (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v) (c : Fin M.blocks),
      prowL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s tv ev c =
        prowL ρ e ℓ h s tv ev c)
    (hlmat : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms)
      (s : H), lmatL' ρ (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ) h s =
        lmatL ρ e ℓ h s) :
    ProbeHypsL (Wk.mapSigWith f i o).code hr hrL (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws wp' A' lift
      ((Wk.mapSigWith f i o).AL z) (Ev.mapSigWith (f := f) i o).P (Ev.mapSigWith (f := f) i o).isLocal
      (Ev.mapSigWith (f := f) i o).isStripP (pushSig f isLeafP) ((Ev.mapSigWith (f := f) i o).LH z)
      ((Ev.mapSigWith (f := f) i o).SH z) ((Ev.mapSigWith (f := f) i o).PH z) X' O' Q' K Cons' outSelL' ty tySel
      prowL' lmatL' :=
  HP.mapSigWith (hin := hin) (hout := hout) hf h0 h0s h0l ho hwp hX hfit hturn hcons houtSel hprow hlmat

end Walk

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S S' : CouponSignature n} {H : Type} [Group H] (T : LiftedLetters R n H) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {d : ℕ}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {N q : ℕ} {Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
  {f : Fin S.coupons → Fin S'.coupons} {hin : ∀ k, S'.input (f k) = S.input k}
  {hout : ∀ k, S'.output (f k) = S.output k} {i o : CExpr S' → H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  {B : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} (ML : MultLines M hsize)
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}
  {couponOutL' : H → Fin S'.coupons → R.Perms → TSel readers → TSel readers}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {A : SelAlg R} {isLeafP : CExpr S → Bool}
  {X : CompressedExpansion S} {X' : CompressedExpansion S'} {O : ℕ → A.Sel}
  {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A.Sel → Prop} {K : ℕ}

/-- **The hypotheses of the probe evaluator at the lifts of a core with its coupons mapped, at lifted letters**
(Lemmas 14.24 and 14.37): with the consistent labellings, the output selected words, the probe rows
and the local matrices at the lifts read at the matrices of the coupons, they hold at the walk with its coupons mapped
(the matrices `mat'`, the outputs `couponOutL'`) when they hold at the walk (the matrices `mat`, the outputs
`couponOutL`), when the matrix and the outputs of every image coupon are those of the coupon, the tests are false at
the empty reader layer, `o` agrees with the output permutations of the walk on the mapped nodes, the word coordinates
and the conditions of the oracle agree on the mapped nodes, and the expansion of a mapped node is the mapped expansion
of the node. -/
theorem ProbeHypsL.coreMapSigWithL (z : Fin N → Fin q)
    (HP : ProbeHypsL Wk.code hr hrL Wk.outP Wk.ws wp A T.σ (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP isLeafP (Ev.LH z)
      (Ev.SH z) (Ev.PH z) X O Q K
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l)
      (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow (T.typedVal laws mat B readers hreaders (leftLift T.σ u ρ * t) ρ e ℓ h t)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM (T.typedVal laws mat B readers hreaders (leftLift T.σ u ρ * t) ρ e ℓ h t)))
    (hf : Function.Injective f) (hmat : ∀ k, HEq (mat' (f k)) (mat k))
    (hco : ∀ ρ k g tu, couponOutL' ρ (f k) g tu = couponOutL ρ k g tu)
    (h0 : Ev.isLocal (.select []) = false) (h0s : Ev.isStripP (.select []) = false)
    (h0l : isLeafP (.select []) = false) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
    (hwp : ∀ c, wp' (CExpr.mapSig f c) = wp c) (hQ : ∀ c σ, Q' (CExpr.mapSig f c) σ ↔ Q c σ)
    (hX : ∀ c, CExpr.expandVars X' Wk.ws (CExpr.mapSig f c) = (CExpr.expandVars X Wk.ws c).map (mapRes f hin hout)) :
    ProbeHypsL (Wk.mapSigWith f i o).code hr hrL (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws wp' A T.σ
      ((Wk.mapSigWith f i o).AL z) (Ev.mapSigWith (f := f) i o).P (Ev.mapSigWith (f := f) i o).isLocal
      (Ev.mapSigWith (f := f) i o).isStripP (pushSig f isLeafP) ((Ev.mapSigWith (f := f) i o).LH z)
      ((Ev.mapSigWith (f := f) i o).SH z) ((Ev.mapSigWith (f := f) i o).PH z) X' O Q' K
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat' B act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL') (fun w l => T.word w l)
      (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow (T.typedVal laws mat' B readers hreaders (leftLift T.σ u ρ * t) ρ e ℓ h t)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM (T.typedVal laws mat' B readers hreaders (leftLift T.σ u ρ * t) ρ e ℓ h t)) :=
  ProbeHypsL.coreMapSigWith Ev z HP hf h0 h0s h0l ho hwp hX
    (oracleFits_mapSig_iff f hwp hQ)
    (fun c off _ => oracleTurns_mapSig f hr A O c off)
    (fun ρ _ _ e ℓ => T.cons_mapSig f hin hout hmat B ρ e ℓ)
    (fun ρ _ _ e ℓ tu => T.outSelL_mapSig f hin hout (hreaders := hreaders) (couponOutL := couponOutL)
      (couponOutL' := couponOutL') (hco := hco) ρ e ℓ tu)
    (fun ρ _ _ e ℓ h s tv ev c => by
      simp only [T.typedVal_mapSig laws f hin hout mat mat' hmat B readers hreaders])
    (fun ρ _ _ e ℓ h s => by
      simp only [T.typedVal_mapSig laws f hin hout mat mat' hmat B readers hreaders])

end Lifted

end SymPlGH.Evaluation.Odd.Record
