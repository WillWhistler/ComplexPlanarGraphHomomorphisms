module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandTables

/-!
# The handles of the probe evaluator at their keys

Lemma 14.37 (the transition tables: for every node of kind F, the value of its local multilinear map as `0` or `c
v'` with `c` a nonzero number and `v'` a representative).

The handles of the local maps and of the leaves of the probe evaluator (`localH`, `leafH`) choose an entry at the
labellings the evaluator admits, among them those where the oracle fits the node (`OracleFits`, a condition `Q` on the
oracle values). A program cannot read `Q`. The keyed handles (`localHK`, `leafHK`) make the same choice at the
consistent labellings reading the tuple and the turn tuple of the oracle, whether the oracle fits or not; a leaf reads
the first `KT + 1` slots of the oracle value at every word node (`oracleTurnsK`), which is the turn tuple where the
oracle fits word nodes of at most `KT` turn slots (`WordCoordsLe`, `oracleTurnsK_eq`). Where the oracle fits the keyed
handles are the handles (`localHK_eq`, `leafHK_eq`), so the hypotheses of the probe evaluator carry over to them
(`ProbeHyps.toKeyedHandles`): every specification there is asked where the oracle fits. The same holds at the lifts
of the letters, at a right lift, a label and a twist (`localHKL`, `leafHKL`,
`ProbeHypsL.toKeyedHandles`; Lemmas 13.25 and 14.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Turns

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel)
  (wp : CExpr S → List ℕ) (KT : ℕ)

/-- **The turn tuple read from an oracle, at most `KT + 1` slots at every word node.** -/
def oracleTurnsK : CExpr S → ℕ → List (Fin d)
  | .comp f g, off => oracleTurnsK f off ++ oracleTurnsK g (off + nWord f)
  | .tensor f g, off => oracleTurnsK f off ++ oracleTurnsK g (off + nWord f)
  | .table _ _ _, off => (selTurns hr (A.den (O off))).take (KT + 1)
  | .identity _, off => (selTurns hr (A.den (O off))).take (KT + 1)
  | .cup _, off => (selTurns hr (A.den (O off))).take (KT + 1)
  | .cap _, off => (selTurns hr (A.den (O off))).take (KT + 1)
  | _, _ => []

/-- **The word nodes of an expression have at most `KT` turn slots.** -/
def WordCoordsLe : CExpr S → Prop
  | .comp f g => WordCoordsLe f ∧ WordCoordsLe g
  | .tensor f g => WordCoordsLe f ∧ WordCoordsLe g
  | .table l s t => (wp (.table l s t)).length ≤ KT
  | .identity q => (wp (.identity q)).length ≤ KT
  | .cup q => (wp (.cup q)).length ≤ KT
  | .cap q => (wp (.cap q)).length ≤ KT
  | _ => True

variable {hr A O wp KT}

/-- **Where the oracle fits a node with at most `KT` turn slots at every word node, the turn tuple is read off the first
`KT + 1` slots at every word node.** -/
theorem oracleTurnsK_eq {Q : CExpr S → A.Sel → Prop} :
    ∀ (c : CExpr S) (off : ℕ), OracleFits wp A O Q c off → WordCoordsLe wp KT c →
      oracleTurnsK hr A O KT c off = oracleTurns hr A O c off
  | .comp f g, off, hf, hk => by
      simp only [oracleTurnsK, oracleTurns, oracleTurnsK_eq f off hf.1 hk.1, oracleTurnsK_eq g _ hf.2 hk.2]
  | .tensor f g, off, hf, hk => by
      simp only [oracleTurnsK, oracleTurns, oracleTurnsK_eq f off hf.1 hk.1, oracleTurnsK_eq g _ hf.2 hk.2]
  | .table _ _ _, off, hf, hk => List.take_of_length_le (by rw [length_selTurns, hf.1]; exact Nat.le_succ_of_le hk)
  | .identity _, off, hf, hk => List.take_of_length_le (by rw [length_selTurns, hf.1]; exact Nat.le_succ_of_le hk)
  | .cup _, off, hf, hk => List.take_of_length_le (by rw [length_selTurns, hf.1]; exact Nat.le_succ_of_le hk)
  | .cap _, off, hf, hk => List.take_of_length_le (by rw [length_selTurns, hf.1]; exact Nat.le_succ_of_le hk)
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl

end Turns

section Keyed

variable {d : ℕ} (ML : MultLines M hsize) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion R.signature) (O : ℕ → A.Sel) (wt : Λ → ℕ)

/-- **The keyed handle of a local map** (Lemma 14.37): the entry of least weight representing its local matrix at
every consistent labelling reading the tuple and the turn tuple of the oracle. -/
def localHK (f : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws f = some (E, ps) → ∀ ℓ, R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
      Agrees code hr E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
        P.LRepresents x E.2.1 (ML.lmat E.2.2 ℓ h)

variable (KT : ℕ)

/-- **The keyed handle of a leaf at a selected word** (Lemma 14.37): the entry of least weight representing its probe
row at the selected word and the output column at every consistent labelling reading the tuple and the first `KT + 1`
turn slots of the oracle at every word node. -/
def leafHKw (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (svw : SelWord R)
    (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (E, ps) → ∀ ℓ, R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
      Agrees code hr E.2.2 ℓ (wordCoords ws X wp c) (oracleTurnsK hr A O KT c off) →
        ∀ ev : svw.letters = E.2.1, P.Represents x (ML.prow E.2.2 ℓ h svw ev col)

/-- **The keyed handle of a leaf** (Lemma 14.37): `leafHKw` at the output selected word. -/
def leafHK (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (sv : A.Sel) (col : Fin M.blocks) :
    P.Entry :=
  leafHKw ML code hr ws wp A P X O wt KT c y off h (A.den sv) col

variable {ML code hr ws wp A P X O wt KT}

/-- **Where the oracle fits, the keyed handle of a local map is the handle.** -/
theorem localHK_eq {Q : CExpr R.signature → A.Sel → Prop} {f : CExpr R.signature} {off : ℕ}
    (hfit : OracleFits wp A O Q f off) (y : List (Fin d)) (h : R.Perms) :
    localHK ML code hr ws wp A P X O wt f y off h = localH ML code hr ws wp A P X O Q wt f y off h := by
  unfold localHK localH
  congr 1
  funext x
  apply propext
  constructor
  · intro H E ps hE ℓ hadm
    exact H E ps hE ℓ hadm.1 hadm.2.1 hadm.2.2.2
  · intro H E ps hE ℓ hc hy hw
    exact H E ps hE ℓ ⟨hc, hy, hfit, hw⟩

/-- **Where the oracle fits, the keyed handle of a leaf is the handle.** -/
theorem leafHK_eq {Q : CExpr R.signature → A.Sel → Prop} {c : CExpr R.signature} {off : ℕ}
    (hfit : OracleFits wp A O Q c off) (hk : WordCoordsLe wp KT c) (htie : LeafTie ws c) (y : List (Fin d))
    (h : R.Perms) (sv : A.Sel) (col : Fin M.blocks) :
    leafHK ML code hr ws wp A P X O wt KT c y off h sv col = leafH ML code hr ws wp A P X O Q wt c y off h sv col := by
  unfold leafHK leafHKw leafH
  rw [oracleTurnsK_eq c off hfit hk]
  congr 1
  funext x
  apply propext
  constructor
  · intro H _ E ps hE ℓ hadm ev
    exact H E ps hE ℓ hadm.1 hadm.2.1 hadm.2.2.2 ev
  · intro H E ps hE ℓ hc hy hw ev
    exact H htie E ps hE ℓ ⟨hc, hy, hfit, hw⟩ ev

/-- **The hypotheses of the probe evaluator for the keyed handles** (Lemma 14.37): those for the handles of the local
maps and of the leaves give those for the keyed handles, every specification being asked where the oracle fits, the
word coordinates being bounded at the leaves with an expansion and tied leg words. -/
theorem ProbeHyps.toKeyedHandles {isLocal isStripP isLeafP : CExpr R.signature → Bool}
    {Q : CExpr R.signature → A.Sel → Prop} {K : ℕ}
    {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
      R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
    {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    (H : ProbeHyps ML code hr ws wp A P isLocal isStripP isLeafP (localH ML code hr ws wp A P X O Q wt) SH
      (leafH ML code hr ws wp A P X O Q wt) X O Q K couponOut)
    (hleafK : ∀ c, isLeafP c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → WordCoordsLe wp KT c) :
    ProbeHyps ML code hr ws wp A P isLocal isStripP isLeafP (localHK ML code hr ws wp A P X O wt) SH
      (leafHK ML code hr ws wp A P X O wt KT) X O Q K couponOut where
  forced := H.forced
  couponLetters := H.couponLetters
  wordBound := H.wordBound
  localOut := H.localOut
  localRep := by
    intro f hf E ps hE ℓ y off hc hy hfit hw h
    rw [localHK_eq hfit]
    exact H.localRep f hf hE ℓ y off hc hy hfit hw h
  leafRep := by
    intro c hpl hlf htie E ps hE ℓ y off hc hy hfit hw h sv svw hsv ev hl col
    rw [leafHK_eq hfit (hleafK c hlf htie hE) htie]
    exact H.leafRep c hpl hlf htie hE ℓ y off hc hy hfit hw h sv svw hsv ev hl col
  stripRep := H.stripRep
  bank := H.bank

end Keyed

/-! ## The keyed handles at the lifts -/

section KeyedL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (ws : WordProgram) (wp : CExpr S → List ℕ) (A : SelAlg R) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion S) (O : ℕ → A.Sel) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (ty : List (Fin n) → H → List (Fin R.letters))
  (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The keyed handle of a local map at the lifts** (Lemmas 13.25, 14.24 and 14.37): the entry of least weight
representing its local matrix at the lifts, into the typed output word at its left lift, at every labelling consistent
at the lift reading the tuple and the turn tuple of the oracle. -/
def localHKL (f : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) : P.LEntry :=
  choiceEntryW (P.plw wt) fun x => ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws f = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
        P.LRepresents x (ty E.2.1 (leftLift lift E.2.1 ρ)) (lmatL ρ E.2.2 ℓ h s)

variable (KT : ℕ)

/-- **The keyed handle of a leaf at the lifts at a selected word** (Lemmas 13.25, 14.24 and 14.37): the entry of least
weight representing its probe row at the lifts at the selected word and the output column at every labelling
consistent at the lift reading the tuple and the first `KT + 1` turn slots of the oracle at every word node. -/
def leafHKLw (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (svw : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurnsK hr A O KT c off) →
        ∀ ev : svw.map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col)

/-- **The keyed handle of a leaf at the lifts** (Lemma 14.37): `leafHKLw` at the output selected word. -/
def leafHKL (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (sv : AL.Sel)
    (col : Fin M.blocks) : P.Entry :=
  leafHKLw code hr hrL ws wp A P X O wt Cons prowL KT c y off ρ h s (AL.den sv) col

variable {code hr hrL ws wp A P X O wt Cons lift AL ty prowL lmatL KT}

/-- **Where the oracle fits, the keyed handle of a local map at the lifts is the handle at the lifts.** -/
theorem localHKL_eq {Q : CExpr S → A.Sel → Prop} {f : CExpr S} {off : ℕ} (hfit : OracleFits wp A O Q f off)
    (y : List (Fin d)) (ρ : H) (h : R.Perms) (s : H) :
    localHKL code hr hrL ws wp A P X O wt Cons lift ty lmatL f y off ρ h s =
      localHL code hr hrL ws wp A X O Q Cons P wt lift ty lmatL f y off ρ h s := by
  unfold localHKL localHL
  congr 1
  funext x
  apply propext
  constructor
  · intro H E ps hE ℓ hadm
    exact H E ps hE ℓ hadm.1 hadm.2.1 hadm.2.2.2
  · intro H E ps hE ℓ hc hy hw
    exact H E ps hE ℓ ⟨hc, hy, hfit, hw⟩

omit [Group H] in
/-- **Where the oracle fits, the keyed handle of a leaf at the lifts is the handle at the lifts.** -/
theorem leafHKL_eq {Q : CExpr S → A.Sel → Prop} {c : CExpr S} {off : ℕ} (hfit : OracleFits wp A O Q c off)
    (hk : WordCoordsLe wp KT c) (htie : LeafTie ws c) (y : List (Fin d)) (ρ : H) (h : R.Perms) (s : H)
    (sv : AL.Sel) (col : Fin M.blocks) :
    leafHKL code hr hrL ws wp A P X O wt Cons AL prowL KT c y off ρ h s sv col =
      leafHL code hr hrL ws wp A X O Q Cons P wt AL prowL c y off ρ h s sv col := by
  unfold leafHKL leafHKLw leafHL
  rw [oracleTurnsK_eq c off hfit hk]
  congr 1
  funext x
  apply propext
  constructor
  · intro H _ E ps hE ℓ hadm ev
    exact H E ps hE ℓ hadm.1 hadm.2.1 hadm.2.2.2 ev
  · intro H E ps hE ℓ hc hy hw ev
    exact H htie E ps hE ℓ ⟨hc, hy, hfit, hw⟩ ev

/-- **The hypotheses of the probe evaluator at the lifts for the keyed handles** (Lemma 14.37): those for the handles
at the lifts of the local maps and of the leaves give those for the keyed handles at the lifts, every specification
being asked where the oracle fits, the word coordinates being bounded at the leaves with an expansion and tied leg
words. -/
theorem ProbeHypsL.toKeyedHandles {outP : CExpr S → H} {isLocal isStripP isLeafP : CExpr S → Bool}
    {Q : CExpr S → A.Sel → Prop} {K : ℕ}
    {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
      (Fin M.blocks → P.Entry) → P.Entry}
    {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
    {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
    (HP : ProbeHypsL code hr hrL outP ws wp A lift AL P isLocal isStripP isLeafP
      (localHL code hr hrL ws wp A X O Q Cons P wt lift ty lmatL) SH
      (leafHL code hr hrL ws wp A X O Q Cons P wt AL prowL) X O Q K Cons outSelL ty tySel prowL lmatL)
    (hleafK : ∀ c, isLeafP c = true → LeafTie ws c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → WordCoordsLe wp KT c) :
    ProbeHypsL code hr hrL outP ws wp A lift AL P isLocal isStripP isLeafP
      (localHKL code hr hrL ws wp A P X O wt Cons lift ty lmatL) SH
      (leafHKL code hr hrL ws wp A P X O wt Cons AL prowL KT) X O Q K Cons outSelL ty tySel prowL lmatL where
  wordBound := HP.wordBound
  localOut := HP.localOut
  localRep := by
    intro f hf E ps hE ρ ℓ y off hc hy hfit hw h s
    rw [localHKL_eq hfit]
    exact HP.localRep f hf hE ρ ℓ y off hc hy hfit hw h s
  leafRep := by
    intro c hpl hlf htie E ps hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    rw [leafHKL_eq hfit (hleafK c hlf htie hE) htie]
    exact HP.leafRep c hpl hlf htie hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
  stripRep := HP.stripRep
  bank := HP.bank

end KeyedL

end SymPlGH.Evaluation.Odd.Record
