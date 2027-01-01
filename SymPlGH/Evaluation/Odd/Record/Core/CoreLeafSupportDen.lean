module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafSupport
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadDomain
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitOffsets

/-!
# The island hook represents the rows of a core read through another oracle

Lemmas 14.36 and 14.37, read in the labelled frame of
Section 14.

The hypotheses of the probe evaluator at the lifts (`ProbeHypsL`) are stated at one representation of the selected
words, one oracle and one expansion. At an island core of a walk they may hold at a representation and an oracle
depending on the tuple, over an expansion that agrees with the expansion of the walk at the core only, while the walk
reads its turn tuples off another oracle. The island hook still represents the full rows of the core
(`RowVisit.representsRows_islandHPL_den`): the turn tuple of the core depends only on the selected words of the oracle
at the keys of the core (`oracleTurns_congr_den`), the expansion and the word coordinates of the core are those of the
hypotheses, and `routeIHL_rep` applies at every tuple of the domain. The keys of a node reached by a walk lie among
the keys of the root (`RowVisitsAt.off_add_nWord_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram routeIHL_rep)

section Keys

open EvenProg (SubAt wordInd nWord_tokens)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The word nodes of a subterm lie among those of the expression**: the word tokens before its first token and
its own word nodes are at most the word nodes of the expression. -/
theorem wordSum_add_nWord_le {c s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    ((c.tokens.take q).map wordInd).sum + nWord s ≤ nWord c := by
  obtain ⟨pre, post, hc, hl⟩ := EvenProg.toks_decomp c hs
  have h₁ : (pre ++ s.tokens ++ post).take q = pre := by
    rw [List.append_assoc]
    exact List.take_left' hl
  rw [nWord_tokens s, nWord_tokens c, hc, h₁]
  simp only [List.map_append, List.sum_append]
  omega

variable {H : Type} [Group H] {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {island : CExpr R₀.signature → Bool}

/-- **The keys of a reached node lie among the keys of the root** (Lemma 14.37): the offset of a reached node and its
word nodes end at most at the offset of the root and its word nodes. -/
theorem RowVisitsAt.off_add_nWord_le {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    v.off + nWord v.node ≤ v₀.off + nWord v₀.node := by
  obtain ⟨vb, hs⟩ := h.subAt
  have := wordSum_add_nWord_le hs
  rw [h.off_tokens]
  omega

end Keys

section Bridge

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  {q d : ℕ} {N : ℕ} (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)
  (AL : (Fin N → Fin q) → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (Tb : EvenTables M hsize Λ val) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)

namespace RowVisit

/-- **The island hook represents the full rows of an island core of the walk, at hypotheses of the probe evaluator
read through another oracle** (Lemma 14.37 at the lifts; Section 14): as
`representsRows_islandHPL`, with the hypotheses of the probe evaluator at every tuple `z` of the domain at a
representation `A₀ z`, an oracle `O₀ z` and a condition `Q₀ z`, over an expansion `X₀` and word coordinates `wp₀`, when
* the expansion of the core at `X` is its expansion at `X₀`, and its word coordinates at `(X, wp)` are those at
  `(X₀, wp₀)`;
* the selected words of `O₀ z` and of the oracle `O z` of the walk agree at the keys of the core;
* the oracle `O₀ z` fits the core at its offset. -/
theorem representsRows_islandHPL_den (W : WordLines M) (ML : MultLines M hsize)
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    {A : H → Matrix RT.Reg RT.Reg L.K} (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hS : T.ActsOnSorts readers hreaders act)
    (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {X X₀ : CompressedExpansion R₀.signature} {hr : ∀ a, RT.readerCount a ≤ d} (hrL : ∀ a, readers a ≤ d)
    {wp wp₀ : CExpr R₀.signature → List ℕ} {Asel : SelAlg RT} {O : (Fin N → Fin q) → ℕ → Asel.Sel}
    {A₀ : (Fin N → Fin q) → SelAlg RT} {O₀ : (z : Fin N → Fin q) → ℕ → (A₀ z).Sel}
    {Q₀ : (z : Fin N → Fin q) → CExpr R₀.signature → (A₀ z).Sel → Prop} {D : (Fin N → Fin q) → Prop}
    {closeL localL stripL leafL : ℕ → Bool} {K : ℕ}
    {LH : (z : Fin N → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : (z : Fin N → Fin q) → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature →
      List (Fin d) → ℕ → H → RT.Perms → H → (AL z).Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : (z : Fin N → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL z).Sel →
      Fin M.blocks → Pt.Entry}
    (HP : ∀ z, D z → ProbeHypsL code hr hrL outP ws wp₀ (A₀ z) T.σ (AL z) Pt (isLocalC closeL localL)
      (isStripC stripL) (isLeafC leafL) (LH z) (SH z) (PH z) X₀ (O₀ z) (Q₀ z) K
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X₀ ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X₀ ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X₀ ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hK : 1 ≤ K) (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (z : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pt.n),
      InLines Tb.rep (M.readRow hsize [z] rfl c' (Pt.rep r)))
    (v : RowVisit R₀.signature H (Fin N → Fin q) (fun z => (AL z).Sel) d) (sv : (z : Fin N → Fin q) → (AL z).Sel)
    (hJ : IslandCoreC closeL localL stripL leafL v.node)
    (hpw : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) v.node)
    (hX : ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws v.node = some (E, ps) →
      CExpr.expandVars X₀ ws v.node = some (E, ps))
    (hwc : wordCoords ws X wp v.node = wordCoords ws X₀ wp₀ v.node)
    (hden : ∀ z, D z → ∀ k, v.off ≤ k → k < v.off + nWord v.node → (A₀ z).den (O₀ z k) = Asel.den (O z k))
    (hfit : ∀ z, D z → OracleFits wp₀ (A₀ z) (O₀ z) (Q₀ z) v.node v.off)
    (x : (Fin N → Fin q) → Σ a : Fin R₀.letters, Fin (readers a))
    (hσ : ∀ z, D z → (AL z).den (v.σ z) = [x z])
    (hx : ∀ z, D z → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws v.node = some (E, ps) →
        [x z].map Sigma.fst = E.1 ∧ M.isLine (T.lo (leftLift T.σ E.1 v.ρ) (x z).1))
    (hsv : ∀ z, D z → ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws v.node = some (E, ps) → ∀ ℓ : Expr.Labels RT.Perms readers E.2.2,
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps (v.y z) →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp v.node) (oracleTurns hr Asel (O z) v.node v.off) →
          (AL z).den (sv z) = T.outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ
            (T.moveSel readers hreaders 1 (leftLift T.σ E.1 v.ρ) [x z]) ∧
          ∀ x' ∈ T.selWord readers hreaders ((AL z).den (sv z)) (leftLift T.σ E.2.1 v.ρ), M.isLine x'.1) :
    v.RepresentsRows W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D Tb
      (fun z col => islandHPL code act inProgram outP ws T.σ (AL z) Pt Rd (T.selWord readers hreaders) closeL localL stripL
        (LH z) (SH z) (PH z) v.node (v.y z) v.off v.ρ (v.σ z) (sv z) col) := by
  intro z hz E ps hE ℓ hc hy hw
  obtain ⟨heu, hxl⟩ := hx z hz E ps hE
  obtain ⟨hsvz, hl⟩ := hsv z hz E ps hE ℓ hc hy hw
  have hE₀ := hX E ps hE
  have hturn : oracleTurns hr Asel (O z) v.node v.off = oracleTurns hr (A₀ z) (O₀ z) v.node v.off :=
    oracleTurns_congr_den hr hr v.node v.off fun k h₁ h₂ => (hden z hz k h₁ h₂).symm
  have hw₀ : Agrees code hrL E.2.2 ℓ (wordCoords ws X₀ wp₀ v.node) (oracleTurns hr (A₀ z) (O₀ z) v.node v.off) := by
    rw [← hwc, ← hturn]
    exact hw
  have eu : TSel.letters ((AL z).den (v.σ z)) = E.1 := by rw [hσ z hz]; exact heu
  have ev : TSel.letters (T.outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ E.1 v.ρ) ((AL z).den (v.σ z)))) = E.2.1 :=
    T.letters_outSelL couponLetters v.ρ E.2.2 ℓ _ ((T.letters_moveSel readers hreaders 1 _ _).trans eu)
  have ev' : ((AL z).den (sv z)).map Sigma.fst = E.2.1 := by
    rw [hsvz]
    exact T.letters_outSelL couponLetters v.ρ E.2.2 ℓ _ ((T.letters_moveSel readers hreaders 1 _ _).trans heu)
  have key : ∀ (tu tu' tv tv' : TSel readers) (eu₁ : tu.letters = E.1) (ev₁ : tv.letters = E.2.1)
      (eu₂ : tu'.letters = E.1) (ev₂ : tv'.letters = E.2.1), tu = tu' → tv = tv' → ∀ col,
      W.fullRowOfL T readers hreaders mat A hsize v.ρ E.2.2 ℓ 1 1 tu tv eu₁ ev₁ col =
        W.fullRowOfL T readers hreaders mat A hsize v.ρ E.2.2 ℓ 1 1 tu' tv' eu₂ ev₂ col := by
    intro tu tu' tv tv' _ _ _ _ h₁ h₂ col
    subst h₁ h₂
    rfl
  refine ⟨eu, ev, fun col => ?_⟩
  rw [key _ [x z] _ ((AL z).den (sv z)) eu ev heu ev' (hσ z hz) (by rw [hsvz, hσ z hz]) col]
  exact routeIHL_rep Tb T readers hreaders act code inProgram outP ws (AL z) Pt Rd W ML hA hT hS couponOutL couponLetters
    hrL (HP z hz) hinP houtP htop hK hdisj hreadT v.node hE₀ v.ρ ℓ (v.y z) v.off hJ hpw hc hy (hfit z hz) hw₀ (v.σ z)
    (x z) (hσ z hz) hxl heu (sv z) _ rfl ev' hl hsvz col

end RowVisit

end Bridge

end SymPlGH.Evaluation.Odd.Record
