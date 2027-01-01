module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle

/-!
# The probe evaluator on the enlarged form of an island core

Lemma 14.37 (at a node `t = (t_1 ... t_k) Λ` of kind F, the enlarged map is `Λ`
applied inside the two rails, with one coevaluation `1 → A_i A_iᵛ` inserted between successive child ports, the
enlarged children applied in order and an identity child for every bounded bare line. At a word
subdivision ttilde is (18.9.b)
with t replaced by ttilde …. So the column `u_c` at an outer column `c` is computed with one
ledger), Lemma 14.37, read in the labelled frame
of Lemmas 13.25, 13.27 and 14.24.

The core of an island owner is compiled in the enlarged recursion form of Lemma 14.37: a node is a local map inside the
two rails followed by the tensor product of its enlarged children; a word subdivision is the enlarged gate of its word
followed by the identity of the word on either side of the enlarged child; the other nodes (identity children of bare
lines) are leaves. The evaluator `evalP` runs on this compressed expression at a twist, an output selected word and an
OUTPUT column:

* a local map `f` composed with `g`: the composite step of the probe tables on the local matrix of `f` (handle `LH`) and
  the entry of `g` at the twist `1` and the same column;
* a tensor product: the tensor step, the second factor at the column and the first at the output left block of the
  second, at the twist of the top label of the second factor;
* a word subdivision `f ∘ (i₁ ⊗ (C ⊗ i₂))` (accepted by `isStripP`, which sees the whole node): the strip handle `SH` on
  the entries of the enlarged child `C`;
* every other node: the leaf handle `PH`.

The letters of the text act on a group `H` of lifts (`wordPerm`, `leftLift`, `nodeTwist`), and the evaluator runs at
the lifts (`evalPL`): a node is read at a right lift `ρ`, a label `h` and a twist `s`, as in the ledger evaluator at
the lifts (`evalOL`). A local map is read at `(ρ, h, s)` and the rest at `(ρ, 1, 1)`; a tensor product reads its
second factor at `(ρ, h, s)` and its first at the left lift of the output of the second, at the label `top g · act t h`
and the twist `t s`, `t` the twist of the second factor Lemma 14.24; the enlarged child of a word subdivision is read
at the left lift of the outer word after it, at the label and the twist `1`. The output selected words are words of
untyped letters (`LiftSelAlg`). The probe rows at the lifts are abstract (`LiftedProbeLaws`): with the consistency and
the output selections at the lifts (`LiftedSelLaws`), rows on typed words at the left lifts of the untyped words, with
their support, their identities at composites and tensor products, and the rows of the evaluator at the lifts read off
them at the label and the twist `1`.

`evalPL_spec` proves, by induction on the expression, that the entry represents the probe row at the lifts of the
expansion at the output column, under the specifications of the handles and the bank of probe rows (Lemma 14.37 on
enlarged ports, `ProbeHypsL`), at word subdivisions whose target word is the source word between the two outer words
(`StripWords`, `ProbeWords`); `readE_evalPL_spec` reads the row of the node off the probe entry at a one-letter input
(Lemma 14.37). At one lift (`H = Unit`) the probe rows of the datum satisfy the laws (`liftedProbeLaws_datum`), the
evaluator at the lifts is `evalP` (`evalPL_oneLift`) and the hypotheses `ProbeHyps` are those at one lift
(`ProbeHyps.toOneLift`), so `evalP_spec` and `readE_evalP_spec` are the statements at one lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion readsOn readsSlots portWordAt Forced OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- **The length of the output word of a node** of a compressed expression. -/
def outLenC (ws : SymPlGH.Record.Direct.WordProgram) : CExpr S → ℕ
  | .occ k => (S.output k).length
  | .read _ => 1
  | .table _ _ t => (portWordAt ws t).length
  | .identity w => (portWordAt ws w).length
  | .cup w => (portWordAt ws w).length + (portWordAt ws w).length
  | .cap _ => 0
  | .select ls => ls.length
  | .comp _ g => outLenC ws g
  | .tensor f g => outLenC ws f + outLenC ws g

/-- The output length of a compressed expression is the length of the output word of its expansion. -/
theorem outLenC_spec (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → E.2.1.length = outLenC ws c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      simp [outLenC]
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [outLenC]
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      simp [outLenC, SymPlGH.NativeOwner.WordNode.dualWord]
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := outLenC_spec X ws g hg
        exact this
      · exact absurd h (by simp)
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_append, outLenC]
        rw [outLenC_spec X ws f hf, outLenC_spec X ws g hg]
      · exact absurd h (by simp)

/-- **The outer words of a word subdivision** (Lemma 14.37): at a node `f ∘ (i₁ ⊗ (C ⊗ i₂))` of a coupon `f`
between the ports `s` and `t`, around the outer identities `i₁` of `a₁` and `i₂` of `a₂`, the target word is the source
word between the two outer words, and the two outer words have one length. -/
def StripWords (ws : SymPlGH.Record.Direct.WordProgram) : CExpr S → Prop
  | .comp (.table _ s t) (.tensor (.identity a₁) (.tensor _ (.identity a₂))) =>
      portWordAt ws t = portWordAt ws a₁ ++ (portWordAt ws s ++ portWordAt ws a₂) ∧
        (portWordAt ws a₁).length = (portWordAt ws a₂).length
  | _ => True

/-- **The leg words of an enlarged leaf** (Lemma 14.37): at the shape of the enlarged leaf of a decoder, the
identity after the decoder and the cap closing its leg read words of one length. -/
def LeafTie (ws : SymPlGH.Record.Direct.WordProgram) : CExpr S → Prop
  | .comp (.tensor (.identity _) (.tensor (.comp (.tensor _ (.identity ds)) (.tensor (.identity _)
      (.tensor (.cap ds') (.identity _)))) (.identity _))) (.table _ _ _) =>
      (portWordAt ws ds').length = (portWordAt ws ds).length
  | _ => True

instance (ws : SymPlGH.Record.Direct.WordProgram) (c : CExpr S) : Decidable (LeafTie ws c) := by
  rw [LeafTie.eq_def]
  split <;> infer_instance

/-- A composite whose second arm is no table holds no decoder leaf. -/
theorem leafTie_comp_of_not_table (ws : SymPlGH.Record.Direct.WordProgram) {f g : CExpr S}
    (h : ∀ l s t, g ≠ .table l s t) : LeafTie ws (.comp f g) := by
  rw [LeafTie.eq_def]
  split
  · rename_i heq
    simp only [CExpr.comp.injEq] at heq
    exact absurd heq.2 (h _ _ _)
  · trivial

/-- A composite whose first arm is no tensor product holds no decoder leaf. -/
theorem leafTie_comp_of_not_tensor (ws : SymPlGH.Record.Direct.WordProgram) {f g : CExpr S}
    (h : ∀ a b, f ≠ .tensor a b) : LeafTie ws (.comp f g) := by
  rw [LeafTie.eq_def]
  split
  · rename_i heq
    simp only [CExpr.comp.injEq] at heq
    exact absurd heq.1 (h _ _)
  · trivial
/-- The leg words of an enlarged leaf whose identity and cap sit at one port are tied. -/
theorem leafTie_of_port (ws : SymPlGH.Record.Direct.WordProgram) (w₀ ds i e w₁ : ℕ × Bool) (D T : CExpr S) :
    LeafTie ws (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor D (.identity ds))
      (.tensor (.identity i) (.tensor (.cap ds) (.identity e)))) (.identity w₁))) T) := by
  cases T <;> first | rfl | trivial


end Shape

/-! ## The enlarged recursion form -/

section Form

variable {n : ℕ} {S : CouponSignature n} (ws : SymPlGH.Record.Direct.WordProgram)
  (isLocal isStripP isLeafP : CExpr S → Bool)

/-- **The enlarged recursion form** of an island core: local maps followed by the enlarged form, tensor products of
enlarged forms, word subdivisions around an enlarged child, and leaves accepted by `isLeafP`. -/
def ProbeForm : CExpr S → Prop
  | .comp f g =>
      if isLocal f then ProbeForm g
      else match g with
        | .tensor i₁ (.tensor C i₂) =>
            if isStripP (.comp f (.tensor i₁ (.tensor C i₂))) then ProbeForm C
            else isLeafP (.comp f (.tensor i₁ (.tensor C i₂))) = true
        | g' => isLeafP (.comp f g') = true
  | .tensor f g => ProbeForm f ∧ ProbeForm g
  | c => isLeafP c = true

/-- **The outer words at the word subdivisions and the leg words at the leaves of the enlarged form** (`StripWords` at
every word subdivision and `LeafTie` at every leaf met by the evaluator, following `ProbeForm`). -/
def ProbeWords : CExpr S → Prop
  | .comp f g =>
      if isLocal f then ProbeWords g
      else match g with
        | .tensor i₁ (.tensor C i₂) =>
            if isStripP (.comp f (.tensor i₁ (.tensor C i₂))) then
              StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) ∧ ProbeWords C
            else LeafTie ws (.comp f (.tensor i₁ (.tensor C i₂)))
        | g' => LeafTie ws (.comp f g')
  | .tensor f g => ProbeWords f ∧ ProbeWords g
  | c => LeafTie ws c

/-- The nodes read by the leaf handle: not a tensor product, not a local map followed by a node, not a word
subdivision. -/
def ProbeLeaf : CExpr S → Prop
  | .comp f g => isLocal f = false ∧ ∀ i₁ C i₂, g = .tensor i₁ (.tensor C i₂) → isStripP (.comp f g) = false
  | .tensor _ _ => False
  | _ => True

variable {isLocal isStripP isLeafP} in
/-- A leaf of the enlarged form is accepted by the leaf test. -/
theorem probeForm_leaf {c : CExpr S} (hfor : ProbeForm isLocal isStripP isLeafP c)
    (hleaf : ProbeLeaf isLocal isStripP c) : isLeafP c = true := by
  cases c with
  | comp f g =>
      obtain ⟨hloc, hst⟩ := hleaf
      unfold ProbeForm at hfor
      simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hfor
      cases g with
      | tensor i₁ g₂ =>
          cases g₂ with
          | tensor C i₂ =>
              simp only [hst i₁ C i₂ rfl, Bool.false_eq_true, ↓reduceIte] at hfor
              exact hfor
          | _ => exact hfor
      | _ => exact hfor
  | tensor f g => exact hleaf.elim
  | _ =>
      unfold ProbeForm at hfor
      exact hfor

variable {ws isLocal isStripP} in
/-- At a leaf of the enlarged form the leg words are tied. -/
theorem probeWords_leaf {c : CExpr S} (hpw : ProbeWords ws isLocal isStripP c)
    (hleaf : ProbeLeaf isLocal isStripP c) : LeafTie ws c := by
  cases c with
  | comp f g =>
      obtain ⟨hloc, hst⟩ := hleaf
      unfold ProbeWords at hpw
      simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hpw
      cases g with
      | tensor i₁ g₂ =>
          cases g₂ with
          | tensor C i₂ =>
              simp only [hst i₁ C i₂ rfl, Bool.false_eq_true, ↓reduceIte] at hpw
              exact hpw
          | _ => exact hpw
      | _ => exact hpw
  | tensor f g => exact hleaf.elim
  | _ =>
      unfold ProbeWords at hpw
      exact hpw

end Form

section Evaluator

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (P : ProbeTables M hsize Λ val) (isLocal isStripP : CExpr R.signature → Bool)
  (LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry)
  (SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel →
    Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry)

/-- **The probe evaluator on the enlarged form of an island core** (for Lemma 22.5): the entry of the probe row of a
node at a twist, an output selected word and an output column. -/
def evalP : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry
  | .comp f g, y, off, h, sv, c =>
      if isLocal f then
        P.compE (LH f (y.take (nVars f)) off h) (evalP g (y.drop (nVars f)) (off + nWord f) 1 sv c)
      else
        match g with
        | .tensor i₁ (.tensor C i₂) =>
            if isStripP (.comp f (.tensor i₁ (.tensor C i₂))) then
              SH f i₁ C i₂ y off h sv c (fun c₁ => evalP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C))
                (off + nWord f + nWord i₁) 1 (A.take (outLenC ws C) (A.drop (outLenC ws i₁) sv)) c₁)
            else PH (.comp f (.tensor i₁ (.tensor C i₂))) y off h sv c
        | g' => PH (.comp f g') y off h sv c
  | .tensor f g, y, off, h, sv, c =>
      P.tensE (fun c₁ => evalP f (y.take (nVars f)) off (topC code g (y.drop (nVars f)) * h)
          (A.take (outLenC ws f) sv) c₁)
        (evalP g (y.drop (nVars f)) (off + nWord f) h (A.drop (outLenC ws f) sv) c)
  | c', y, off, h, sv, c => PH c' y off h sv c

end Evaluator

section Hyps

variable {d : ℕ} (ML : MultLines M hsize) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R)
  (P : ProbeTables M hsize Λ val) (isLocal isStripP isLeafP : CExpr R.signature → Bool)
  (LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry)
  (SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel →
    Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry)
  (X : CompressedExpansion R.signature) (O : ℕ → A.Sel) (Q : CExpr R.signature → A.Sel → Prop) (K : ℕ)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **The hypotheses of the probe evaluator** (Lemma 14.37): the forced lists of the expansion, the letters of the
output selected words of the coupons, the bounds of the word coordinates of the word nodes, the bound `K` of the output
words of the local maps (the ports of the enlarged disks are from a finite list, Lemma 14.37), the specifications of
the handles of the local maps (`LH`: the local matrix at every twist), of the leaves accepted by `isLeafP` (`PH`: the
probe row at every twist, output selected word of line letters and output column) and of the word subdivisions (`SH`:
at an input word of length at most `K` and outer words around the source word (`StripWords`), the probe row at an
output selected word read from an input selected word, given the probe rows of the enlarged child at the twist `1` at
every column and every output selected word read from an input selected word, when the input word of the child has
length at most `K`), and the bank of the probe rows of the nodes of the enlarged form at input words of length at most
`K` (Lemma 14.37 on the enlarged ports). -/
structure ProbeHyps : Prop where
  forced : X.ForcedLists R laws
  couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k
  wordBound : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2
  localOut : ∀ f : CExpr R.signature, isLocal f = true → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ K
  localRep : ∀ f : CExpr R.signature, isLocal f = true → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws f = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d))
      (off : ℕ), R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y → OracleFits wp A O Q f off →
      Agrees code hr E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
      ∀ h : R.Perms, P.LRepresents (LH f y off h) E.2.1 (ML.lmat E.2.2 ℓ h)
  leafRep : ∀ c : CExpr R.signature, ProbeLeaf isLocal isStripP c → isLeafP c = true → LeafTie ws c →
    ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2)
      (y : List (Fin d)) (off : ℕ), R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
      OracleFits wp A O Q c off → Agrees code hr E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
      ∀ (h : R.Perms) (sv : A.Sel) (svw : SelWord R), A.den sv = svw → ∀ (ev : svw.letters = E.2.1),
      (∀ s ∈ svw, M.isLine s.1) → ∀ col : Fin M.blocks,
      P.Represents (PH c y off h sv col) (ML.prow E.2.2 ℓ h svw ev col)
  stripRep : ∀ f i₁ C i₂ : CExpr R.signature, isLocal f = false →
    isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = true →
    StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.comp f (.tensor i₁ (.tensor C i₂))) = some (E, ps) → E.1.length ≤ K →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
    R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
    OracleFits wp A O Q (.comp f (.tensor i₁ (.tensor C i₂))) off →
    Agrees code hr E.2.2 ℓ (wordCoords ws X wp (.comp f (.tensor i₁ (.tensor C i₂))))
      (oracleTurns hr A O (.comp f (.tensor i₁ (.tensor C i₂))) off) →
    ∀ (h : R.Perms) (sv : A.Sel) (svw : SelWord R), A.den sv = svw → ∀ (ev : svw.letters = E.2.1),
    (∀ s ∈ svw, M.isLine s.1) → ∀ (su : SelWord R), su.letters = E.1 →
    svw = outSel couponOut E.2.2 ℓ (SelWord.move h su) → ∀ (col : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    (∀ {EC : Σ u v, OExpr R.signature u v} {psC : List ℕ}, CExpr.expandVars X ws C = some (EC, psC) →
      EC.1.length ≤ K → ∀ (ℓC : Expr.Labels R.Perms R.readerCount EC.2.2), R.ConsistentNode laws EC.2.2 ℓC →
      Agrees code hr EC.2.2 ℓC psC (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) →
      OracleFits wp A O Q C (off + nWord f + nWord i₁) →
      Agrees code hr EC.2.2 ℓC (wordCoords ws X wp C) (oracleTurns hr A O C (off + nWord f + nWord i₁)) →
      ∀ (svC : SelWord R), A.den (A.take (outLenC ws C) (A.drop (outLenC ws i₁) sv)) = svC →
      ∀ (evC : svC.letters = EC.2.1), (∀ s ∈ svC, M.isLine s.1) → ∀ (suC : SelWord R), suC.letters = EC.1 →
      svC = outSel couponOut EC.2.2 ℓC (SelWord.move 1 suC) → ∀ c₁ : Fin M.blocks,
      P.Represents (xC c₁) (ML.prow EC.2.2 ℓC 1 svC evC c₁)) →
    P.Represents (SH f i₁ C i₂ y off h sv col xC) (ML.prow E.2.2 ℓ h svw ev col)
  bank : ∀ c : CExpr R.signature, ProbeForm isLocal isStripP isLeafP c → ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ K →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2),
      R.ConsistentNode laws E.2.2 ℓ → ∀ (h : R.Perms) (svw : SelWord R) (ev : svw.letters = E.2.1),
      (∀ s ∈ svw, M.isLine s.1) → ∀ col : Fin M.blocks, InLinesP P.rep (ML.prow E.2.2 ℓ h svw ev col)

end Hyps

section Spec

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr R.signature → List ℕ} {A : SelAlg R}
  {P : ProbeTables M hsize Λ val} {isLocal isStripP isLeafP : CExpr R.signature → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel →
    Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R.signature} {O : ℕ → A.Sel} {Q : CExpr R.signature → A.Sel → Prop} {K : ℕ}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end Spec

/-! ## The probe rows at the lifts -/

section LiftedLaws

variable (hsize) {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

/-- **The probe rows at the lifts and their laws** (Lemma 14.37, read in the labelled frame of
Lemmas 13.25, 13.27 and 14.24):
with the laws of the consistency and the output selections at the lifts (`LiftedSelLaws`), the moves keep the
cuts of a selected word, the rest moved at the lift after the cut part (`mv_take`, `mv_drop`), and compose at two
lifts as in `G ⋊ H` (`mv_mv`, Lemma 14.24); the typed selected words `tySel` of the untyped selected words at a left
lift have the typed words `ty` of their letters and split at a concatenation, the second part at the lift after the
first; the probe rows `prowL` of the labelled expressions at a right lift, a label `h` and a twist `s`, at an untyped
output selected word and an output column, sit at the typed input word at the lift `(left lift) · s`, at their column
and on the partial bijection of the typed output word at its left lift (`prow_support`); the probe row of a composite
is the local matrix `lmatL` of the first arm followed by the probe row of the second arm at the label and the twist
`1` (`prow_comp`); the probe row of a tensor product into words of line letters is the tensor step on the probe rows
of the arms, the second arm at `(ρ, h, s)` and the column, the first at the left lift of the output of the second, at
the label `top g · act t h`, the twist `t s` and the left block of the typed output word of the second, `t` the twist
of the second arm (`prow_tensor`); and the rows `rowL` at the label and the twist `1` are read off the probe rows at
the input lines of the typed input selected word (`read_one`). -/
structure LiftedProbeLaws (lift : Fin n → H) (act : H → R.Perms → R.Perms)
    (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
    (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
      List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
    (ty : List (Fin n) → H → List (Fin R.letters)) (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)
    (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
    (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)
    (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow) : Prop
    extends LiftedSelLaws lift act mv Cons outSelL where
  mv_take : ∀ (g : R.Perms) (l : H) (k : ℕ) (tw : List (Σ a : Fin n, Fin (readers a))),
    (mv g l tw).take k = mv g l (tw.take k)
  mv_drop : ∀ (g : R.Perms) (l : H) (k : ℕ) (tw : List (Σ a : Fin n, Fin (readers a))),
    (mv g l tw).drop k = mv g (wordPerm lift ((tw.take k).map Sigma.fst) * l) (tw.drop k)
  mv_mv : ∀ (g' g : R.Perms) (b d : H) (tw : List (Σ a : Fin n, Fin (readers a))),
    mv g' d (mv g b tw) = mv (g' * act (d⁻¹ * b) g) d tw
  letters_tySel : ∀ (tw : List (Σ a : Fin n, Fin (readers a))) (l : H),
    (tySel tw l).letters = ty (tw.map Sigma.fst) l
  tySel_append : ∀ (tw tw' : List (Σ a : Fin n, Fin (readers a))) (l : H),
    tySel (tw ++ tw') l = tySel tw l ++ tySel tw' (wordPerm lift (tw.map Sigma.fst) * l)
  prow_support : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v)
    (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx),
    prowL ρ e ℓ h s tv ev c p o q ≠ 0 →
      p.1 = ty u (leftLift lift u ρ * s) ∧ q.1 = c ∧ M.leftOf (tySel tv (leftLift lift v ρ)) q.1 = some o.1
  prow_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)), Cons ρ (Expr.comp f g) ℓ → ∀ (h : R.Perms) (s : H)
    (tw : List (Σ a : Fin n, Fin (readers a))) (ew : tw.map Sigma.fst = w) (c : Fin M.blocks),
    prowL ρ (Expr.comp f g) ℓ h s tw ew c =
      M.compP (ty v (leftLift lift v ρ)) (lmatL ρ f ℓ.2.1 h s) (prowL ρ g ℓ.2.2 1 1 tw ew c)
  prow_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)), Cons ρ (Expr.tensor f g) ℓ → ∀ (h : R.Perms) (s : H)
    (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) (ev₁ : tv₁.map Sigma.fst = v)
    (ev₂ : tv₂.map Sigma.fst = v') (ev : (tv₁ ++ tv₂).map Sigma.fst = v ++ v'),
    (∀ x ∈ tySel tv₁ (leftLift lift v (leftLift lift v' ρ)), M.isLine x.1) →
    (∀ x ∈ tySel tv₂ (leftLift lift v' ρ), M.isLine x.1) → ∀ c c₁ : Fin M.blocks,
    M.leftOf (tySel tv₂ (leftLift lift v' ρ)) c = some c₁ →
      prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c =
        M.tensP hsize (ty u (leftLift lift u (leftLift lift v' ρ) * (nodeTwist lift u' v' ρ * s)))
          (ty u' (leftLift lift u' ρ * s)) c₁
          (prowL (leftLift lift v' ρ) f ℓ.2.1 (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
            (nodeTwist lift u' v' ρ * s) tv₁ ev₁ c₁)
          (prowL ρ g ℓ.2.2 h s tv₂ ev₂ c)
  read_one : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    Cons ρ e ℓ → ∀ (tu tv : List (Σ a : Fin n, Fin (readers a))) (eu : tu.map Sigma.fst = u)
    (ev : tv.map Sigma.fst = v) (eu' : (tySel tu (leftLift lift u ρ)).letters = ty u (leftLift lift u ρ)),
    (∀ x ∈ tySel tu (leftLift lift u ρ), M.isLine x.1) → (∀ x ∈ tySel tv (leftLift lift v ρ), M.isLine x.1) →
    ∀ c : Fin M.blocks, rowL ρ e ℓ 1 1 tu tv eu ev c =
      M.readRow hsize (tySel tu (leftLift lift u ρ)) eu' c (prowL ρ e ℓ 1 1 tv ev c)

/-- **The consistency of the arms at the lifts** (Lemma 14.34, read in the labelled frame of Lemmas 13.25 and 14.24): a
consistent composite has consistent arms at its lift, and its label is the label of the second arm after the label of
the first moved by the twist of the middle word; a consistent tensor product has its first factor consistent at the
left lift of the output of the second, its second at its lift, and its label is the label of the first after the label
of the second moved by the twist of the first. -/
structure LiftedConsRules (lift : Fin n → H) (act : H → R.Perms → R.Perms)
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) : Prop where
  cons_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)), Cons ρ (Expr.comp f g) ℓ →
      Cons ρ f ℓ.2.1 ∧ Cons ρ g ℓ.2.2 ∧ ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist lift v w ρ) (Expr.top f ℓ.2.1)
  cons_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)), Cons ρ (Expr.tensor f g) ℓ →
      Cons (leftLift lift v' ρ) f ℓ.2.1 ∧ Cons ρ g ℓ.2.2 ∧
        ℓ.1 = Expr.top f ℓ.2.1 * act (nodeTwist lift u v (leftLift lift v' ρ)) (Expr.top g ℓ.2.2)

/-- **The rules of the probe rows at the lifts** (Lemma 14.37, read in the labelled frame of
Lemmas 13.25, 13.27 and 14.24):
the parts of `LiftedProbeLaws` that the composite and tensor steps read — the consistency of the arms of a
composite and a tensor product (`LiftedConsRules`), the typed selected words of the untyped selected words, the
support of the probe rows, and their composite and tensor rules. -/
structure LiftedProbeRules (lift : Fin n → H) (act : H → R.Perms → R.Perms)
    (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
    (ty : List (Fin n) → H → List (Fin R.letters)) (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)
    (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
      ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
    (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat) :
    Prop extends LiftedConsRules lift act Cons where
  letters_tySel : ∀ (tw : List (Σ a : Fin n, Fin (readers a))) (l : H),
    (tySel tw l).letters = ty (tw.map Sigma.fst) l
  tySel_append : ∀ (tw tw' : List (Σ a : Fin n, Fin (readers a))) (l : H),
    tySel (tw ++ tw') l = tySel tw l ++ tySel tw' (wordPerm lift (tw.map Sigma.fst) * l)
  prow_support : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v)
    (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx),
    prowL ρ e ℓ h s tv ev c p o q ≠ 0 →
      p.1 = ty u (leftLift lift u ρ * s) ∧ q.1 = c ∧ M.leftOf (tySel tv (leftLift lift v ρ)) q.1 = some o.1
  prow_comp : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)), Cons ρ (Expr.comp f g) ℓ → ∀ (h : R.Perms) (s : H)
    (tw : List (Σ a : Fin n, Fin (readers a))) (ew : tw.map Sigma.fst = w) (c : Fin M.blocks),
    prowL ρ (Expr.comp f g) ℓ h s tw ew c =
      M.compP (ty v (leftLift lift v ρ)) (lmatL ρ f ℓ.2.1 h s) (prowL ρ g ℓ.2.2 1 1 tw ew c)
  prow_tensor : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)), Cons ρ (Expr.tensor f g) ℓ → ∀ (h : R.Perms) (s : H)
    (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) (ev₁ : tv₁.map Sigma.fst = v)
    (ev₂ : tv₂.map Sigma.fst = v') (ev : (tv₁ ++ tv₂).map Sigma.fst = v ++ v'),
    (∀ x ∈ tySel tv₁ (leftLift lift v (leftLift lift v' ρ)), M.isLine x.1) →
    (∀ x ∈ tySel tv₂ (leftLift lift v' ρ), M.isLine x.1) → ∀ c c₁ : Fin M.blocks,
    M.leftOf (tySel tv₂ (leftLift lift v' ρ)) c = some c₁ →
      prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c =
        M.tensP hsize (ty u (leftLift lift u (leftLift lift v' ρ) * (nodeTwist lift u' v' ρ * s)))
          (ty u' (leftLift lift u' ρ * s)) c₁
          (prowL (leftLift lift v' ρ) f ℓ.2.1 (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
            (nodeTwist lift u' v' ρ * s) tv₁ ev₁ c₁)
          (prowL ρ g ℓ.2.2 h s tv₂ ev₂ c)

namespace LiftedProbeRules

variable {hsize} {lift : Fin n → H} {act : H → R.Perms → R.Perms}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  (PR : LiftedProbeRules hsize lift act Cons ty tySel prowL lmatL)

include PR in
/-- **A probe row at the lifts vanishes at an output column outside the partial bijection** of its typed output
word. -/
theorem prowL_eq_zero_of_leftOf (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v)
    (c : Fin M.blocks) (hc : M.leftOf (tySel tv (leftLift lift v ρ)) c = none) : prowL ρ e ℓ h s tv ev c = 0 := by
  funext p o q
  by_contra hne
  obtain ⟨_, hq, hb⟩ := PR.prow_support ρ e ℓ h s tv ev c p o q hne
  rw [hq, hc] at hb
  exact absurd hb (by simp)

include PR in
/-- The typed selected word of the output of a tensor product at its left lift splits at the arms, the first at the
left lift of its word after the second. -/
theorem tySel_tensorOut (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) {v v' : List (Fin n)}
    (ev₁ : tv₁.map Sigma.fst = v) (ρ : H) :
    tySel (tv₁ ++ tv₂) (leftLift lift (v ++ v') ρ) =
      tySel tv₁ (leftLift lift v (leftLift lift v' ρ)) ++ tySel tv₂ (leftLift lift v' ρ) := by
  rw [PR.tySel_append, ev₁, wordPerm_mul_leftLift_append, leftLift_append]

include PR in
/-- **The tensor step represents the probe row at the lifts of a tensor product into words of line
letters** (Lemmas 13.25, 14.24 and 14.37): the second factor at the column, the first at the left
block of the typed output word of the
second factor (zero off the partial bijection), when the probe row of the tensor product is in the bank. -/
theorem tensE_prowL_spec (P : ProbeTables M hsize Λ val) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) (hc : Cons ρ (Expr.tensor f g) ℓ)
    (h : R.Perms) (s : H) (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) (ev₁ : tv₁.map Sigma.fst = v)
    (ev₂ : tv₂.map Sigma.fst = v') (ev : (tv₁ ++ tv₂).map Sigma.fst = v ++ v')
    (hl₁ : ∀ x ∈ tySel tv₁ (leftLift lift v (leftLift lift v' ρ)), M.isLine x.1)
    (hl₂ : ∀ x ∈ tySel tv₂ (leftLift lift v' ρ), M.isLine x.1) (c : Fin M.blocks) {x : Fin M.blocks → P.Entry}
    {y : P.Entry}
    (hx : ∀ c₁, P.Represents (x c₁) (prowL (leftLift lift v' ρ) f ℓ.2.1
      (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h) (nodeTwist lift u' v' ρ * s) tv₁ ev₁ c₁))
    (hy : P.Represents y (prowL ρ g ℓ.2.2 h s tv₂ ev₂ c))
    (bank : InLinesP P.rep (prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c)) :
    P.Represents (P.tensE x y) (prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c) := by
  cases hc₁ : M.leftOf (tySel tv₂ (leftLift lift v' ρ)) c with
  | none =>
      have hnone : M.leftOf (tySel (tv₁ ++ tv₂) (leftLift lift (v ++ v') ρ)) c = none := by
        rw [PR.tySel_tensorOut tv₁ tv₂ ev₁ ρ, MoritaLines.leftOf_append, hc₁]
        rfl
      rw [PR.prowL_eq_zero_of_leftOf ρ _ ℓ h s _ ev c hnone]
      rw [PR.prowL_eq_zero_of_leftOf ρ g ℓ.2.2 h s tv₂ ev₂ c hc₁] at hy
      exact P.tensE_of_zero _ hy
  | some c₁ =>
      have key := PR.prow_tensor ρ f g ℓ hc h s tv₁ tv₂ ev₁ ev₂ ev hl₁ hl₂ c c₁ hc₁
      rw [key] at bank ⊢
      refine P.tensE_spec (u₁ := ty u (leftLift lift u (leftLift lift v' ρ) * (nodeTwist lift u' v' ρ * s)))
        (u₂ := ty u' (leftLift lift u' ρ * s)) (c₁ := c₁) hx hy ?_ ?_ bank
      · intro p o q hne
        obtain ⟨hu, hq, hb⟩ := PR.prow_support ρ g ℓ.2.2 h s tv₂ ev₂ c p o q hne
        rw [hq, hc₁] at hb
        exact ⟨(Option.some.inj hb).symm, hu⟩
      · intro p o q hne
        exact (PR.prow_support _ f ℓ.2.1 _ _ tv₁ ev₁ c₁ p o q hne).1

end LiftedProbeRules

namespace LiftedProbeLaws

variable {hsize} {lift : Fin n → H} {act : H → R.Perms → R.Perms}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}
  (PL : LiftedProbeLaws hsize lift act mv Cons outSelL ty tySel prowL lmatL rowL)

include PL in
/-- The laws of the probe rows at the lifts give their rules. -/
theorem to_rules : LiftedProbeRules hsize lift act Cons ty tySel prowL lmatL :=
  ⟨⟨PL.cons_comp, PL.cons_tensor⟩, PL.letters_tySel, PL.tySel_append, PL.prow_support, PL.prow_comp,
    PL.prow_tensor⟩

include PL in
/-- **A probe row at the lifts vanishes at an output column outside the partial bijection** of its typed output
word (`LiftedProbeRules.prowL_eq_zero_of_leftOf`). -/
theorem prowL_eq_zero_of_leftOf (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = v)
    (c : Fin M.blocks) (hc : M.leftOf (tySel tv (leftLift lift v ρ)) c = none) : prowL ρ e ℓ h s tv ev c = 0 :=
  PL.to_rules.prowL_eq_zero_of_leftOf ρ e ℓ h s tv ev c hc

include PL in
/-- The typed selected word of the output of a tensor product at its left lift splits at the arms
(`LiftedProbeRules.tySel_tensorOut`). -/
theorem tySel_tensorOut (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) {v v' : List (Fin n)}
    (ev₁ : tv₁.map Sigma.fst = v) (ρ : H) :
    tySel (tv₁ ++ tv₂) (leftLift lift (v ++ v') ρ) =
      tySel tv₁ (leftLift lift v (leftLift lift v' ρ)) ++ tySel tv₂ (leftLift lift v' ρ) :=
  PL.to_rules.tySel_tensorOut tv₁ tv₂ ev₁ ρ

include PL in
/-- **The tensor step represents the probe row at the lifts of a tensor product into words of line letters**
(`LiftedProbeRules.tensE_prowL_spec`). -/
theorem tensE_prowL_spec (P : ProbeTables M hsize Λ val) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) (hc : Cons ρ (Expr.tensor f g) ℓ)
    (h : R.Perms) (s : H) (tv₁ tv₂ : List (Σ a : Fin n, Fin (readers a))) (ev₁ : tv₁.map Sigma.fst = v)
    (ev₂ : tv₂.map Sigma.fst = v') (ev : (tv₁ ++ tv₂).map Sigma.fst = v ++ v')
    (hl₁ : ∀ x ∈ tySel tv₁ (leftLift lift v (leftLift lift v' ρ)), M.isLine x.1)
    (hl₂ : ∀ x ∈ tySel tv₂ (leftLift lift v' ρ), M.isLine x.1) (c : Fin M.blocks) {x : Fin M.blocks → P.Entry}
    {y : P.Entry}
    (hx : ∀ c₁, P.Represents (x c₁) (prowL (leftLift lift v' ρ) f ℓ.2.1
      (Expr.top g ℓ.2.2 * act (nodeTwist lift u' v' ρ) h) (nodeTwist lift u' v' ρ * s) tv₁ ev₁ c₁))
    (hy : P.Represents y (prowL ρ g ℓ.2.2 h s tv₂ ev₂ c))
    (bank : InLinesP P.rep (prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c)) :
    P.Represents (P.tensE x y) (prowL ρ (Expr.tensor f g) ℓ h s (tv₁ ++ tv₂) ev c) :=
  PL.to_rules.tensE_prowL_spec P ρ f g ℓ hc h s tv₁ tv₂ ev₁ ev₂ ev hl₁ hl₂ c hx hy bank

end LiftedProbeLaws

end LiftedLaws

/-! ## The probe evaluator at the lifts -/

section LiftedEvaluator

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (isLocal isStripP : CExpr S → Bool)
  (LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
  (SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)

/-- **The probe evaluator at the lifts of the letters** (Lemmas 13.25, 13.27, 14.24 and 14.37): the
entry of the probe row of a node at a right lift `ρ`, a label `h`, a twist `s`, an output selected word and an output
column. A local map `f` composed with `g` takes the composite step on the local matrix of `f` at `(ρ, h, s)` and the
entry of `g` at `(ρ, 1, 1)`; a tensor product takes the tensor step, the second factor at `(ρ, h, s)` and the column,
the first at the left lift of the output of the second, at the label `top g · act t h` and the twist `t s`, `t` the
twist of the second factor; a word subdivision `f ∘ (i₁ ⊗ (C ⊗ i₂))` is read by the strip handle `SH` on the entries
of the enlarged child `C` at the left lift of the output of `i₂`, at the label and the twist `1`; every other node is
read by the leaf handle `PH`. -/
def evalPL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry
  | .comp f g, y, off, ρ, h, s, sv, c =>
      if isLocal f then
        P.compE (LH f (y.take (nVars f)) off ρ h s) (evalPL g (y.drop (nVars f)) (off + nWord f) ρ 1 1 sv c)
      else
        match g with
        | .tensor i₁ (.tensor C i₂) =>
            if isStripP (.comp f (.tensor i₁ (.tensor C i₂))) then
              SH f i₁ C i₂ y off ρ h s sv c (fun c₁ =>
                evalPL C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) (off + nWord f + nWord i₁)
                  (permLift (outP i₂) ρ) 1 1 (AL.take (outLenC ws C) (AL.drop (outLenC ws i₁) sv)) c₁)
            else PH (.comp f (.tensor i₁ (.tensor C i₂))) y off ρ h s sv c
        | g' => PH (.comp f g') y off ρ h s sv c
  | .tensor f g, y, off, ρ, h, s, sv, c =>
      P.tensE (fun c₁ => evalPL f (y.take (nVars f)) off (permLift (outP g) ρ)
          (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
          (permTwist (inProgram g) (outP g) ρ * s) (AL.take (outLenC ws f) sv) c₁)
        (evalPL g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (outLenC ws f) sv) c)
  | c', y, off, ρ, h, s, sv, c => PH c' y off ρ h s sv c

end LiftedEvaluator

section LiftedHyps

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (outP : CExpr S → H) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ) (A : SelAlg R)
  (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (P : ProbeTables M hsize Λ val)
  (isLocal isStripP isLeafP : CExpr S → Bool)
  (LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
  (SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)
  (X : CompressedExpansion S) (O : ℕ → A.Sel) (Q : CExpr S → A.Sel → Prop) (K : ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
  (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (ty : List (Fin n) → H → List (Fin R.letters)) (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R)
  (prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow)
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)

/-- **The hypotheses of the probe evaluator at the lifts** (Lemmas 13.25, 13.27, 14.24 and 14.37): as
`ProbeHyps`, at every right lift, label and twist and at the consistent labellings at the lift: the bounds of the word
coordinates of the word nodes, the bound `K` of the output words of the local maps, the specifications of the handles
of the local maps (`LH`: the local matrix at the lifts, into the typed output word at its left lift), of the leaves
accepted by `isLeafP` (`PH`: the probe row at the lifts at every output selected word whose typed selected word at
its left lift is of line letters, and every output column) and of the word subdivisions (`SH`: at an input word of
length at most `K` and outer words around the source word, the probe row at the lifts at an output selected word read
from an input selected word, given the probe rows of the enlarged child at the left lift of the output of the outer
word after it, at the label and the twist `1`, at every column and every output selected word read from an input
selected word, when the input word of the child has length at most `K`), and the bank of the probe rows at the lifts
of the nodes of the enlarged form at input words of length at most `K`. -/
structure ProbeHypsL : Prop where
  wordBound : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2
  localOut : ∀ f : CExpr S, isLocal f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ K
  localRep : ∀ f : CExpr S, isLocal f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws f = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2)
      (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q f off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp f) (oracleTurns hr A O f off) →
      ∀ (h : R.Perms) (s : H),
        P.LRepresents (LH f y off ρ h s) (ty E.2.1 (leftLift lift E.2.1 ρ)) (lmatL ρ E.2.2 ℓ h s)
  leafRep : ∀ c : CExpr S, ProbeLeaf isLocal isStripP c → isLeafP c = true → LeafTie ws c →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
      ∀ (h : R.Perms) (s : H) (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))), AL.den sv = svw →
      ∀ (ev : svw.map Sigma.fst = E.2.1), (∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1) →
      ∀ col : Fin M.blocks, P.Represents (PH c y off ρ h s sv col) (prowL ρ E.2.2 ℓ h s svw ev col)
  stripRep : ∀ f i₁ C i₂ : CExpr S, isLocal f = false → isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = true →
    StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws (.comp f (.tensor i₁ (.tensor C i₂))) = some (E, ps) → E.1.length ≤ K →
    ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
    Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
    OracleFits wp A O Q (.comp f (.tensor i₁ (.tensor C i₂))) off →
    Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp f (.tensor i₁ (.tensor C i₂))))
      (oracleTurns hr A O (.comp f (.tensor i₁ (.tensor C i₂))) off) →
    ∀ (h : R.Perms) (s : H) (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))), AL.den sv = svw →
    ∀ (ev : svw.map Sigma.fst = E.2.1), (∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1) →
    ∀ (su : List (Σ a : Fin n, Fin (readers a))), su.map Sigma.fst = E.1 →
    svw = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su) →
    ∀ (col : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    (∀ {EC : Σ u v, OExpr S u v} {psC : List ℕ}, CExpr.expandVars X ws C = some (EC, psC) →
      EC.1.length ≤ K → ∀ (ℓC : Expr.Labels R.Perms readers EC.2.2), Cons (permLift (outP i₂) ρ) EC.2.2 ℓC →
      Agrees code hrL EC.2.2 ℓC psC (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) →
      OracleFits wp A O Q C (off + nWord f + nWord i₁) →
      Agrees code hrL EC.2.2 ℓC (wordCoords ws X wp C) (oracleTurns hr A O C (off + nWord f + nWord i₁)) →
      ∀ (svC : List (Σ a : Fin n, Fin (readers a))),
        AL.den (AL.take (outLenC ws C) (AL.drop (outLenC ws i₁) sv)) = svC →
      ∀ (evC : svC.map Sigma.fst = EC.2.1),
        (∀ x ∈ tySel svC (leftLift lift EC.2.1 (permLift (outP i₂) ρ)), M.isLine x.1) →
      ∀ (suC : List (Σ a : Fin n, Fin (readers a))), suC.map Sigma.fst = EC.1 →
      svC = outSelL (permLift (outP i₂) ρ) EC.2.2 ℓC (mv 1 (leftLift lift EC.1 (permLift (outP i₂) ρ)) suC) →
      ∀ c₁ : Fin M.blocks, P.Represents (xC c₁) (prowL (permLift (outP i₂) ρ) EC.2.2 ℓC 1 1 svC evC c₁)) →
    P.Represents (SH f i₁ C i₂ y off ρ h s sv col xC) (prowL ρ E.2.2 ℓ h s svw ev col)
  bank : ∀ c : CExpr S, ProbeForm isLocal isStripP isLeafP c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ K → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
    Cons ρ E.2.2 ℓ → ∀ (h : R.Perms) (s : H) (svw : List (Σ a : Fin n, Fin (readers a)))
    (ev : svw.map Sigma.fst = E.2.1), (∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1) →
    ∀ col : Fin M.blocks, InLinesP P.rep (prowL ρ E.2.2 ℓ h s svw ev col)

end LiftedHyps

section LiftedSpec

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
variable {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {wp : CExpr S → List ℕ} {A : SelAlg R} {lift : Fin n → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isStripP isLeafP : CExpr S → Bool}
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion S} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {ty : List (Fin n) → H → List (Fin R.letters)} {tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tv : List (Σ a : Fin n, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat}
  {rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow}

/-- The probe evaluator at the lifts at a leaf. -/
theorem evalPL_leaf (c : CExpr S) (hleaf : ProbeLeaf isLocal isStripP c) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : R.Perms) (s : H) (sv : AL.Sel) (col : Fin M.blocks) :
    evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ h s sv col = PH c y off ρ h s sv col := by
  cases c with
  | comp f g =>
      obtain ⟨hloc, hst⟩ := hleaf
      cases g with
      | tensor i₁ g₂ =>
          cases g₂ with
          | tensor C i₂ =>
              simp only [evalPL, hloc, hst i₁ C i₂ rfl, Bool.false_eq_true, ↓reduceIte]
          | _ => simp [evalPL, hloc]
      | _ => simp [evalPL, hloc]
  | tensor f g => exact hleaf.elim
  | _ => rfl

/-- The probe evaluator at the lifts at a composite with local first arm. -/
theorem evalPL_comp_local (f g : CExpr S) (hloc : isLocal f = true) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : R.Perms) (s : H) (sv : AL.Sel) (col : Fin M.blocks) :
    evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH (.comp f g) y off ρ h s sv col =
      P.compE (LH f (y.take (nVars f)) off ρ h s)
        (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH g (y.drop (nVars f)) (off + nWord f) ρ 1 1 sv
          col) := by
  conv_lhs => unfold evalPL
  simp only [hloc, ↓reduceIte]

/-- The probe evaluator at the lifts at a strip. -/
theorem evalPL_strip (f i₁ C i₂ : CExpr S) (hloc : isLocal f = false)
    (hst : isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = true) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : R.Perms) (s : H) (sv : AL.Sel) (col : Fin M.blocks) :
    evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH (.comp f (.tensor i₁ (.tensor C i₂))) y off ρ h s sv
        col =
      SH f i₁ C i₂ y off ρ h s sv col (fun c₁ => evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH C
        (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) (off + nWord f + nWord i₁) (permLift (outP i₂) ρ) 1 1
        (AL.take (outLenC ws C) (AL.drop (outLenC ws i₁) sv)) c₁) := by
  conv_lhs => unfold evalPL
  simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte]

/-- The probe evaluator at the lifts at a tensor product. -/
theorem evalPL_tensor (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (sv : AL.Sel)
    (col : Fin M.blocks) :
    evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH (.tensor f g) y off ρ h s sv col =
      P.tensE (fun c₁ => evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH f (y.take (nVars f)) off
          (permLift (outP g) ρ)
          (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
          (permTwist (inProgram g) (outP g) ρ * s) (AL.take (outLenC ws f) sv) c₁)
        (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH g (y.drop (nVars f)) (off + nWord f) ρ h s
          (AL.drop (outLenC ws f) sv) col) := by
  conv_lhs => unfold evalPL

variable (PL : LiftedProbeLaws hsize lift act mv Cons outSelL ty tySel prowL lmatL rowL)
  (HP : ProbeHypsL code hr hrL outP ws wp A lift AL P isLocal isStripP isLeafP LH SH PH X O Q K Cons outSelL ty tySel
    prowL lmatL)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inProgram c = wordPerm lift E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm lift E.2.1)
  (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
      Cons ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)

include PL HP hinP houtP htop in
/-- **The probe evaluator at the lifts represents the probe row at the lifts of the expansion**
(Lemmas 13.25, 13.27, 14.24 and 14.37), at an input word of length at most `K`, at every right lift,
at every consistent labelling at the
lift whose selected labels are the tuple and whose labels at the word coordinates are the turn tuple read from the
oracle, for every label and twist, every output selected word read from an input selected word whose typed selected
word at its left lift is of line letters, and every output column, under the laws of the probe rows at the lifts and
the hypotheses `ProbeHypsL`, the readers, reader layers and word nodes carrying `1` (`htop`), the word subdivisions met
having their outer words around their source words (strong induction on the size of the expression). -/
theorem evalPL_spec_lt :
    ∀ (N : ℕ) (c : CExpr S), sizeOf c < N → ProbeForm isLocal isStripP isLeafP c →
      ProbeWords ws isLocal isStripP c →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ K →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ), Cons ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp A O Q c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off) →
      ∀ (h : R.Perms) (s : H) (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))), AL.den sv = svw →
      ∀ (ev : svw.map Sigma.fst = E.2.1), (∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1) →
      ∀ (su : List (Σ a : Fin n, Fin (readers a))), su.map Sigma.fst = E.1 →
      svw = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su) → ∀ col : Fin M.blocks,
      P.Represents (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ h s sv col)
        (prowL ρ E.2.2 ℓ h s svw ev col) := by
  intro N
  induction N with
  | zero => intro c hsz; exact absurd hsz (Nat.not_lt_zero _)
  | succ N ih =>
    intro c hsz hfor hpw E ps hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col
    cases c with
    | comp f g =>
        by_cases hloc : isLocal f = true
        · have hforg : ProbeForm isLocal isStripP isLeafP g := by
            have h' := hfor
            unfold ProbeForm at h'
            simpa only [hloc, ↓reduceIte] using h'
          have hpwg : ProbeWords ws isLocal isStripP g := by
            have h' := hpw
            unfold ProbeWords at h'
            simpa only [hloc, ↓reduceIte] using h'
          have hbk := HP.bank _ hfor hE hK ρ ℓ hc h s svw ev hl col
          simp only [CExpr.expandVars] at hE
          split at hE
          · rename_i u v0 e pf v w e' pg hf hg
            split_ifs at hE with hv
            subst hv
            have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
            simp only [hcs] at hE
            simp only [Option.some.injEq, Prod.mk.injEq] at hE
            obtain ⟨rfl, rfl⟩ := hE
            obtain ⟨hcf, hcg, -⟩ := PL.cons_comp ρ e e' ℓ hc
            obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
            have hw' := hw
            simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
            obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL HP.wordBound hf g off hfit.1 _ hw'
            have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
            have hszg : sizeOf g < N := by simp only [CExpr.comp.sizeOf_spec] at hsz; omega
            have hm : (mv h (leftLift lift u ρ) su).map Sigma.fst = u := by rw [PL.letters_mv]; exact hsu
            have hghg : svw = outSelL ρ e' ℓ.2.2
                (mv 1 (leftLift lift v ρ) (outSelL ρ e ℓ.2.1 (mv h (leftLift lift u ρ) su))) := by
              rw [PL.mv_one, hgh, PL.outSel_comp]
            have IHg := ih g hszg hforg hpwg hg (HP.localOut f hloc hf) ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg 1 1 sv svw hsv
              ev hl _ (PL.letters_outSel ρ e ℓ.2.1 _ hm) hghg col
            have hLf := HP.localRep f hloc hf ρ ℓ.2.1 _ off hcf hyf hfit.1 hwf h s
            have key := PL.prow_comp ρ e e' ℓ hc h s svw ev col
            rw [key] at hbk ⊢
            rw [evalPL_comp_local f g hloc, nf]
            exact P.compE_spec hLf IHg hbk
          · exact absurd hE (by simp)
        · have hloc' : isLocal f = false := by simpa using hloc
          by_cases hpat : ∃ i₁ C i₂, g = .tensor i₁ (.tensor C i₂)
          · obtain ⟨i₁, C, i₂, rfl⟩ := hpat
            by_cases hst : isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = true
            · have hforC : ProbeForm isLocal isStripP isLeafP C := by
                have h' := hfor
                unfold ProbeForm at h'
                simp only [hloc', hst, Bool.false_eq_true, ↓reduceIte] at h'
                exact h'
              have hpwN : StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) ∧
                  ProbeWords ws isLocal isStripP C := by
                have h' := hpw
                unfold ProbeWords at h'
                simp only [hloc', hst, Bool.false_eq_true, ↓reduceIte] at h'
                exact h'
              have hszC : sizeOf C < N := by
                simp only [CExpr.comp.sizeOf_spec, CExpr.tensor.sizeOf_spec] at hsz
                omega
              rw [evalPL_strip f i₁ C i₂ hloc' hst]
              refine HP.stripRep f i₁ C i₂ hloc' hst hpwN.1 hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su
                hsu hgh col _ ?_
              intro EC psC hEC hKC ℓC hcC hyC hfitC hwC svC hsvC evC hlC suC hsuC hgC c₁
              exact ih C hszC hforC hpwN.2 hEC hKC _ ℓC _ _ hcC hyC hfitC hwC 1 1 _ svC hsvC evC hlC suC hsuC hgC c₁
            · have hst' : isStripP (.comp f (.tensor i₁ (.tensor C i₂))) = false := by simpa using hst
              have hleaf : ProbeLeaf isLocal isStripP (.comp f (.tensor i₁ (.tensor C i₂))) :=
                ⟨hloc', fun _ _ _ _ => hst'⟩
              rw [evalPL_leaf _ hleaf]
              exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
                hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
          · have hleaf : ProbeLeaf isLocal isStripP (.comp f g) :=
              ⟨hloc', fun a b c' he => absurd ⟨a, b, c', he⟩ hpat⟩
            rw [evalPL_leaf _ hleaf]
            exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
              hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | tensor f g =>
        have hbk := HP.bank _ hfor hE hK ρ ℓ hc h s svw ev hl col
        obtain ⟨hforf, hforg⟩ := hfor
        obtain ⟨hpwf, hpwg⟩ := hpw
        simp only [CExpr.expandVars] at hE
        split at hE
        · rename_i u v e pf u' v' e' pg hf hg
          simp only [Option.some.injEq, Prod.mk.injEq] at hE
          obtain ⟨rfl, rfl⟩ := hE
          have hK' : (u ++ u').length ≤ K := hK
          rw [List.length_append] at hK'
          obtain ⟨hcf, hcg, -⟩ := PL.cons_tensor ρ e e' ℓ hc
          obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
          have hw' := hw
          simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
          obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL HP.wordBound hf g off hfit.1 _ hw'
          have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
          have hlenf : outLenC ws f = v.length := (outLenC_spec X ws f hf).symm
          have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
            rw [nf]
            exact topCL_spec code act inProgram outP ws hrL PL.toLiftedSelLaws hinP houtP htop g hg ρ ℓ.2.2 _ hcg hyg
          have hlg : permLift (outP g) ρ = leftLift lift v' ρ := by rw [houtP g hg]; rfl
          have htw : permTwist (inProgram g) (outP g) ρ = nodeTwist lift u' v' ρ := by
            rw [hinP g hg, houtP g hg]; rfl
          have hszf : sizeOf f < N := by simp only [CExpr.tensor.sizeOf_spec] at hsz; omega
          have hszg : sizeOf g < N := by simp only [CExpr.tensor.sizeOf_spec] at hsz; omega
          have ev₁ : (svw.take v.length).map Sigma.fst = v := by rw [List.map_take, ev, List.take_left' rfl]
          have ev₂ : (svw.drop v.length).map Sigma.fst = v' := by rw [List.map_drop, ev, List.drop_left' rfl]
          have hsplit : svw = svw.take v.length ++ svw.drop v.length := (List.take_append_drop _ _).symm
          have htyS : tySel svw (leftLift lift (v ++ v') ρ) =
              tySel (svw.take v.length) (leftLift lift v (leftLift lift v' ρ)) ++
                tySel (svw.drop v.length) (leftLift lift v' ρ) := by
            conv_lhs => rw [hsplit]
            exact PL.tySel_tensorOut _ _ ev₁ ρ
          have hl₁ : ∀ x ∈ tySel (svw.take v.length) (leftLift lift v (leftLift lift v' ρ)), M.isLine x.1 :=
            fun x hx => hl x (by rw [htyS]; exact List.mem_append_left _ hx)
          have hl₂ : ∀ x ∈ tySel (svw.drop v.length) (leftLift lift v' ρ), M.isLine x.1 :=
            fun x hx => hl x (by rw [htyS]; exact List.mem_append_right _ hx)
          have hsv₁ : AL.den (AL.take (outLenC ws f) sv) = svw.take v.length := by rw [AL.den_take, hsv, hlenf]
          have hsv₂ : AL.den (AL.drop (outLenC ws f) sv) = svw.drop v.length := by rw [AL.den_drop, hsv, hlenf]
          have hsu₁ : (su.take u.length).map Sigma.fst = u := by
            rw [List.map_take, hsu]
            exact List.take_left' rfl
          have hsu₂ : (su.drop u.length).map Sigma.fst = u' := by
            rw [List.map_drop, hsu]
            exact List.drop_left' rfl
          have htw' : (leftLift lift u (leftLift lift v' ρ))⁻¹ * leftLift lift (u ++ u') ρ =
              nodeTwist lift u' v' ρ := by
            unfold nodeTwist leftLift
            rw [wordPerm_append]
            group
          have hlu' : wordPerm lift ((su.take u.length).map Sigma.fst) * leftLift lift (u ++ u') ρ =
              leftLift lift u' ρ := by
            rw [hsu₁, wordPerm_mul_leftLift_append]
          have hA : outSelL ρ (Expr.tensor e e') ℓ (mv h (leftLift lift (u ++ u') ρ) su) =
              outSelL (leftLift lift v' ρ) e ℓ.2.1 (mv (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
                (leftLift lift u (leftLift lift v' ρ)) (su.take u.length)) ++
                outSelL ρ e' ℓ.2.2 (mv h (leftLift lift u' ρ) (su.drop u.length)) := by
            rw [PL.outSel_tensor, PL.mv_take, PL.mv_mv, htw', PL.mv_drop, hlu']
          have hlA : (outSelL (leftLift lift v' ρ) e ℓ.2.1 (mv (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
              (leftLift lift u (leftLift lift v' ρ)) (su.take u.length))).length = v.length := by
            have h₀ := PL.letters_outSel (leftLift lift v' ρ) e ℓ.2.1
              (mv (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h) (leftLift lift u (leftLift lift v' ρ))
                (su.take u.length)) (by rw [PL.letters_mv]; exact hsu₁)
            simpa using congrArg List.length h₀
          have hgh' := hgh.trans hA
          have hgh₁ : svw.take v.length = outSelL (leftLift lift v' ρ) e ℓ.2.1
              (mv (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h) (leftLift lift u (leftLift lift v' ρ))
                (su.take u.length)) := by
            rw [hgh', List.take_left' hlA]
          have hgh₂ : svw.drop v.length = outSelL ρ e' ℓ.2.2 (mv h (leftLift lift u' ρ) (su.drop u.length)) := by
            rw [hgh', List.drop_left' hlA]
          have IHf : ∀ c₁, P.Represents (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH f
              (y.take (nVars f)) off (permLift (outP g) ρ)
              (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
              (permTwist (inProgram g) (outP g) ρ * s) (AL.take (outLenC ws f) sv) c₁)
              (prowL (leftLift lift v' ρ) e ℓ.2.1 (Expr.top e' ℓ.2.2 * act (nodeTwist lift u' v' ρ) h)
                (nodeTwist lift u' v' ρ * s) (svw.take v.length) ev₁ c₁) := by
            intro c₁
            rw [htopg, hlg, htw, nf]
            exact ih f hszf hforf hpwf hf (show u.length ≤ K by omega) _ ℓ.2.1 _ off hcf hyf hfit.1 hwf _ _ _ _ hsv₁
              ev₁ hl₁ _ hsu₁ hgh₁ c₁
          have IHg : P.Represents (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH g (y.drop (nVars f))
              (off + nWord f) ρ h s (AL.drop (outLenC ws f) sv) col)
              (prowL ρ e' ℓ.2.2 h s (svw.drop v.length) ev₂ col) := by
            rw [nf]
            exact ih g hszg hforg hpwg hg (show u'.length ≤ K by omega) ρ ℓ.2.2 _ _ hcg hyg hfit.2 hwg h s _ _ hsv₂
              ev₂ hl₂ _ hsu₂ hgh₂ col
          have hsvw : ∀ (tv : List (Σ a : Fin n, Fin (readers a))) (htv : svw = tv)
              (ev' : tv.map Sigma.fst = v ++ v'),
              prowL ρ (Expr.tensor e e') ℓ h s svw ev col = prowL ρ (Expr.tensor e e') ℓ h s tv ev' col := by
            intro tv htv ev'
            subst htv
            rfl
          rw [evalPL_tensor f g]
          rw [hsvw _ hsplit (by rw [← hsplit]; exact ev)] at hbk ⊢
          exact PL.tensE_prowL_spec P ρ e e' ℓ hc h s _ _ ev₁ ev₂ _ hl₁ hl₂ col IHf IHg hbk
        · exact absurd hE (by simp)
    | occ k =>
        have hleaf : ProbeLeaf isLocal isStripP (.occ k) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | read a =>
        have hleaf : ProbeLeaf isLocal isStripP (.read a) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | table l s₀ t =>
        have hleaf : ProbeLeaf isLocal isStripP (.table l s₀ t) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | identity w =>
        have hleaf : ProbeLeaf isLocal isStripP (.identity w) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | cup w =>
        have hleaf : ProbeLeaf isLocal isStripP (.cup w) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | cap w =>
        have hleaf : ProbeLeaf isLocal isStripP (.cap w) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col
    | select ls =>
        have hleaf : ProbeLeaf isLocal isStripP (.select ls) := by unfold ProbeLeaf; trivial
        rw [evalPL_leaf _ hleaf]
        exact HP.leafRep _ hleaf (probeForm_leaf hfor hleaf) (probeWords_leaf hpw hleaf)
          hE ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl col

include PL HP hinP houtP htop in
/-- **The probe evaluator at the lifts represents the probe row at the lifts** (Lemmas 13.25, 13.27, 14.24 and 14.37):
on a node of the enlarged form with an input word of length at most `K`, at every right lift, every consistent
labelling at the lift whose selected labels are the tuple and whose labels at the word coordinates are the turn tuple
read from the oracle, every label and twist, every output selected word read from an input selected word whose typed
selected word is of line letters and every output column, under the laws of the probe rows at the lifts and the
hypotheses `ProbeHypsL`, the word subdivisions of the node having their outer words around their source words. -/
theorem evalPL_spec (c : CExpr S) (hfor : ProbeForm isLocal isStripP isLeafP c)
    (hpw : ProbeWords ws isLocal isStripP c) {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) (hK : E.1.length ≤ K) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ) (hc : Cons ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp A O Q c off)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off)) (h : R.Perms) (s : H)
    (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))) (hsv : AL.den sv = svw)
    (ev : svw.map Sigma.fst = E.2.1) (hl : ∀ x ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine x.1)
    (su : List (Σ a : Fin n, Fin (readers a))) (hsu : su.map Sigma.fst = E.1)
    (hgh : svw = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) su)) (col : Fin M.blocks) :
    P.Represents (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ h s sv col)
      (prowL ρ E.2.2 ℓ h s svw ev col) :=
  evalPL_spec_lt PL HP hinP houtP htop (sizeOf c + 1) c (Nat.lt_succ_self _) hfor hpw hE hK ρ ℓ y off hc hy hfit hw
    h s sv svw hsv ev hl su hsu hgh col

include PL HP hinP houtP htop in
/-- **The read-off of the probe evaluator at the lifts** (Lemmas 13.25, 13.27, 14.24 and 14.37): at the label and the
twist `1`, on a node of the enlarged form with a one-letter input `[x]` whose typed selected letter at the left lift of
the input is `sx`, the read-off step at the input lines of `sx` applied to the probe entry at the output column `col`
represents the row at the lifts of the node at the column `col`, at the output selected word read from `[x]`, when the
lines of the row evaluator contain the read-offs of the probe representatives (`hreadT`). The input of an island core
is the one letter of the dual of its current. -/
theorem readE_evalPL_spec (hK : 1 ≤ K) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T) (c : CExpr S)
    (hfor : ProbeForm isLocal isStripP isLeafP c) (hpw : ProbeWords ws isLocal isStripP c)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ) (hc : Cons ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp A O Q c off)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr A O c off))
    (x : Σ a : Fin n, Fin (readers a)) (sx : Σ a : Fin R.letters, Fin (R.readerCount a))
    (hsx : tySel [x] (leftLift lift E.1 ρ) = [sx]) (hs : M.isLine sx.1) (eu : [x].map Sigma.fst = E.1)
    (sv : AL.Sel) (svw : List (Σ a : Fin n, Fin (readers a))) (hsv : AL.den sv = svw)
    (ev : svw.map Sigma.fst = E.2.1) (hl : ∀ z ∈ tySel svw (leftLift lift E.2.1 ρ), M.isLine z.1)
    (hgh : svw = outSelL ρ E.2.2 ℓ (mv 1 (leftLift lift E.1 ρ) [x])) (col : Fin M.blocks)
    (hreadT : ∀ (z : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin P.n),
      InLines T.rep (M.readRow hsize [z] rfl c' (P.rep r))) :
    T.Represents (Rd.readE sx col (evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH c y off ρ 1 1 sv col))
      (rowL ρ E.2.2 ℓ 1 1 [x] svw eu ev col) := by
  have hKE : E.1.length ≤ K := by
    rw [← eu]
    simpa using hK
  have hlu : ∀ z ∈ tySel [x] (leftLift lift E.1 ρ), M.isLine z.1 := by
    rw [hsx]
    intro z hz
    rw [List.mem_singleton] at hz
    rw [hz]
    exact hs
  have eu' : (tySel [x] (leftLift lift E.1 ρ)).letters = ty E.1 (leftLift lift E.1 ρ) := by
    rw [PL.letters_tySel, eu]
  have hread : ∀ (su : SelWord R) (hsu : su = [sx]) (U : List (Fin R.letters)) (eU : su.letters = U)
      (G : M.PRow), M.readRow hsize su eU col G = M.readRow hsize [sx] rfl col G := by
    intro su hsu U eU G
    subst hsu
    subst eU
    rfl
  rw [PL.read_one ρ E.2.2 ℓ hc [x] svw eu ev eu' hlu hl col, hread _ hsx _ eu']
  have bankT : InLines T.rep (M.readRow hsize [sx] rfl col (prowL ρ E.2.2 ℓ 1 1 svw ev col)) := by
    rcases HP.bank c hfor hE hKE ρ ℓ hc 1 1 svw ev hl col with h0 | ⟨a, r, _, ha⟩
    · rw [h0, M.readRow_zero]
      exact Or.inl rfl
    · rw [ha, M.readRow_smul]
      exact inLines_smul_of a (hreadT sx col r)
  exact Rd.readE_spec sx col (evalPL_spec PL HP hinP houtP htop c hfor hpw hE hKE ρ ℓ y off hc hy hfit hw 1 1 sv svw
    hsv ev hl [x] eu hgh col) bankT

end LiftedSpec

/-! ## The probe evaluator at one lift -/

section Datum

variable (ML : MultLines M hsize) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The consistency of the datum satisfies the rules at one lift** (Lemma 14.34). -/
theorem liftedConsRules_datum :
    LiftedConsRules (fun _ : Fin R.letters => (1 : Unit)) (fun _ g => g)
      (fun _ {_u _v} e ℓ => R.ConsistentNode laws e ℓ) where
  cons_comp := fun _ {_u _v _w} _ _ _ hc => ⟨hc.1, hc.2.1, by rw [hc.2.2, R.topLabel_eq_top, R.topLabel_eq_top]⟩
  cons_tensor := fun _ {_u _v _u' _v'} _ _ _ hc =>
    ⟨hc.1, hc.2.1, by rw [hc.2.2, R.topLabel_eq_top, R.topLabel_eq_top]⟩

/-- **The probe rows of the datum satisfy the rules at one lift** (Lemmas 14.34 and 14.37): at the consistent
labellings of the datum, with its probe rows and local matrices at the twist `h`; no output selections enter. -/
theorem liftedProbeRules_datum :
    LiftedProbeRules hsize (fun _ : Fin R.letters => (1 : Unit)) (fun _ g => g)
      (fun _ {_u _v} e ℓ => R.ConsistentNode laws e ℓ) (fun w _ => w) (fun tw _ => tw)
      (fun _ {_u _v} e ℓ h _ sv ev c => ML.prow e ℓ h sv ev c) (fun _ {_u _v} e ℓ h _ => ML.lmat e ℓ h) where
  toLiftedConsRules := liftedConsRules_datum
  letters_tySel := fun _ _ => rfl
  tySel_append := fun _ _ _ => rfl
  prow_support := fun _ {_u _v} e ℓ h _ sv ev c p o q hne => ML.prow_ne_zero e ℓ h sv ev c p o q hne
  prow_comp := fun _ {_u _v _w} f g ℓ hc h _ sw ew c => ML.prow_comp f g ℓ hc h sw ew c
  prow_tensor := fun _ {_u _v _u' _v'} f g ℓ hc h _ sv₁ sv₂ ev₁ ev₂ ev hl₁ hl₂ c c₁ hc₁ =>
    (ML.prow_tensor f g ℓ hc h sv₁ sv₂ ev₁ ev₂ hl₁ hl₂ ev c c₁ hc₁).trans (by rw [R.topLabel_eq_top])

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (P : ProbeTables M hsize Λ val) (isLocal isStripP : CExpr R.signature → Bool)
  (LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry)
  (SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
  (PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry)

variable {code ws A P isLocal isStripP LH SH PH} {hr : ∀ a, R.readerCount a ≤ d}
  {wp : CExpr R.signature → List ℕ} {isLeafP : CExpr R.signature → Bool} {X : CompressedExpansion R.signature}
  {O : ℕ → A.Sel} {Q : CExpr R.signature → A.Sel → Prop} {K : ℕ}

end Datum

end SymPlGH.Evaluation.Odd.Record
