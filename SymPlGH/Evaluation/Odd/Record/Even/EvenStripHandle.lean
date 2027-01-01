module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripReadTrivial
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Evaluation.Odd.Record.Even.EvenPortNest
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted

/-!
# The strip handle of the probe evaluator

Lemma 14.37, at the lifts of the letters (Lemmas 13.25, 13.27 and 14.24).

A word subdivision of an island core is the node
`.comp (.table l s t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))` of a strip label `l`: the strip coupon
expands to the read gate of its word `W` (`readFold`: the gates of the letters, then the readers of the far word
`W.map far` and of the dual word `(W.map dualL).reverse`), followed by the identities of the two outer words around the
enlarged child `C` (`stripNode_facts`). The strip handle `stripSH` runs the letter updates `stripE` on the entries of
the child at the top label `h` of the child, read off the tuple (`topC`), with the far selections of the oracle value at
the offset of the node moved by `h` and, read from the end, its dual selections. `stripSH_rep` proves that it represents
the probe row of the subdivision at every output selected word read from an input selected word: the reader slots are
the slots of the oracle value (`outSel_readsOn_of_agrees`), the output selected word carries them at its ends, the far
ones moved by `h` (`outSel_readComp`), and the readers are absorbed there (`prow_readStrip_eq_nest_of_sel`).

At the lifts the child can be twisted. The strip handle at the lifts `stripSHL` runs the letter updates at the lifts
(`PortNest.stripEL`) on the entries of the child read at its right lift (the right lift of the node moved past the
reversed dual word), at the top label of the child read off the tuple there (`topCL`), with the far selections, the dual
selections and the letters of the middle part of the output selected word. `stripSHL_rep` proves the specification of
the strip handle of the probe evaluator at the lifts (`ProbeHypsL.stripRep`) at the probe rows of the values at the
lifts in typed coordinates: the readers are absorbed at the output selected word
(`LiftedLetters.mrow_readStrip_eq_nest_of_sel`), the subdivision of `EvenStripForm` is nested at the lifts and its
letter updates represent its rows (`PortNest.stripEL_spec`), the selected word of the child is the middle part of the
output selected word (`outSelL_child`), and on the empty word the probe row splits off the identity of the port at the
label and the twist (`LiftedLetters.mrow_typedVal_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget forced_topLabel readsOn)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- The output selected word of a subdivision is the far selections, the child's selected word and the dual
selections read from the inside out. -/
theorem stripSel_eq (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (sC : SelWord R)
    (h : fs.length = ds.length) : stripSel fs ds sC = fs ++ (sC ++ ds.reverse) :=
  (PortNest.stripSel_eq_stripSelT fs ds sC).trans (PortNest.stripSelT_eq fs ds sC h)

/-- An expression with its target word cast is heterogeneously equal to the expression. -/
theorem heq_castTarget_self {n : ℕ} {S : CouponSignature n} {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    HEq (castTarget h e) e := by
  subst h
  rfl

/-- **The inner port of a word subdivision at a port of the class `portOK` of its word** is in the class of the empty
word and has the length of the port, when the crossing of each letter keeps the class of the rest of the word and the
length of the port. -/
theorem innerPort_portOK (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (portOK : List (Fin R.letters) → List (Fin R.letters) → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → portOK W (nextPort a Q) ∧ (nextPort a Q).length = Q.length) :
    ∀ (W Q : List (Fin R.letters)), portOK W Q →
      portOK [] (innerPort nextPort W Q) ∧ (innerPort nextPort W Q).length = Q.length
  | [], _, hQ => ⟨hQ, rfl⟩
  | a :: W, Q, hQ => by
      obtain ⟨h1, h2⟩ := innerPort_portOK nextPort portOK hport W (nextPort a Q) (hport a W Q hQ).1
      exact ⟨h1, h2.trans (hport a W Q hQ).2⟩

/-- The probe row at equal selected words. -/
theorem MultLines.prow_sv_congr {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms)
    {sv sv' : SelWord R} (hs : sv = sv') {ev : sv.letters = v} {ev' : sv'.letters = v} (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = ML.prow e ℓ h sv' ev' c := by
  subst hs
  rfl

section Inversion

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : SymPlGH.Record.Direct.WordProgram}

/-- The expansion of a composite is the composite of the expansions of its arms. -/
theorem expandVars_comp_inv {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ (u v w : List (Fin n)) (e : OExpr S u v) (e' : OExpr S v w) (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨v, w, e'⟩, pg) ∧
      E = ⟨u, w, Expr.comp e e'⟩ ∧ ps = pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e)) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v0 e pf v w e' pg hf hg
    split_ifs at h with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, rfl⟩
  · simp at h

/-- The expansion of a tensor product is the tensor product of the expansions of its factors. -/
theorem expandVars_tensor_inv {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ (u v u' v' : List (Fin n)) (e : OExpr S u v) (e' : OExpr S u' v') (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨u', v', e'⟩, pg) ∧
      E = ⟨u ++ u', v ++ v', Expr.tensor e e'⟩ ∧ ps = pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e)) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, rfl⟩
  · simp at h

end Inversion

section Arms

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : SymPlGH.Record.Direct.WordProgram}
  {X : CompressedExpansion S} {wp : CExpr S → List ℕ} {A : SelAlg R} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop}

/-- The selected labels and the labels at the word coordinates of a composite, at its second arm; the labels of the
expansion are read with their own reader counts (at the lifts of the letters, those of the untyped letters). -/
theorem arms_comp_facts
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    {f g : CExpr S} {u v w : List (Fin n)} {e : OExpr S u v}
    {e' : OExpr S v w} {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf))
    (ℓ : Expr.Labels R.Perms readers (Expr.comp e e')) (y : List (Fin d)) (off : ℕ)
    (hy : Agrees code hrL (Expr.comp e e') ℓ (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) y)
    (hfit : OracleFits wp A O Q (.comp f g) off)
    (hw : Agrees code hrL (Expr.comp e e') ℓ (wordCoords ws X wp (.comp f g)) (oracleTurns hr A O (.comp f g) off)) :
    Agrees code hrL e' ℓ.2.2 pg (y.drop (nVars f)) ∧
      Agrees code hrL e' ℓ.2.2 (wordCoords ws X wp g) (oracleTurns hr A O g (off + nWord f)) := by
  obtain ⟨_, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
  have hw' := hw
  simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
  obtain ⟨_, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
  have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  exact ⟨by rw [nf]; exact hyg, hwg⟩

/-- The selected labels and the labels at the word coordinates of a tensor product, at both factors. -/
theorem arms_tensor_facts
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    {f g : CExpr S} {u v u' v' : List (Fin n)} {e : OExpr S u v}
    {e' : OExpr S u' v'} {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf))
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor e e')) (y : List (Fin d)) (off : ℕ)
    (hy : Agrees code hrL (Expr.tensor e e') ℓ (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) y)
    (hfit : OracleFits wp A O Q (.tensor f g) off)
    (hw : Agrees code hrL (Expr.tensor e e') ℓ (wordCoords ws X wp (.tensor f g))
      (oracleTurns hr A O (.tensor f g) off)) :
    Agrees code hrL e ℓ.2.1 pf (y.take (nVars f)) ∧ Agrees code hrL e' ℓ.2.2 pg (y.drop (nVars f)) ∧
      Agrees code hrL e ℓ.2.1 (wordCoords ws X wp f) (oracleTurns hr A O f off) ∧
      Agrees code hrL e' ℓ.2.2 (wordCoords ws X wp g) (oracleTurns hr A O g (off + nWord f)) := by
  obtain ⟨hyf, hyg⟩ := agrees_arms code hrL (CExpr.expandVars_spec X ws f hf).2 hy
  have hw' := hw
  simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
  obtain ⟨hwf, hwg⟩ := agrees_wordCoords_arms code hrL hwb hf g off hfit.1 _ hw'
  have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  exact ⟨by rw [nf]; exact hyf, by rw [nf]; exact hyg, hwf, hwg⟩

end Arms

/-- The far selections and the dual selections at the two ends of a concatenation of two words of the same length
around a middle part. -/
theorem ends_of_append {α : Type} (T B D : List α) (n : ℕ) (hT : T.length = n) (hD : D.length = n) :
    (T ++ (B ++ D)).take n = T ∧ (T ++ (B ++ D)).drop ((T ++ (B ++ D)).length - n) = D := by
  refine ⟨List.take_left' hT, ?_⟩
  rw [← List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega)]

section Handle

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram)
  (X : CompressedExpansion R.signature) (A : SelAlg R) (P : ProbeTables M hsize Λ val) (O : ℕ → A.Sel)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters)))
  (gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (idLE : List (Fin R.letters) → R.Perms → P.LEntry)

/-- **The strip handle** (Lemmas 14.34 and 14.37): at a strip coupon on the word `W`, the letter updates on the
entries of the enlarged child at its top label read off the tuple, with the far selections of the oracle value at the
offset of the node moved by that label and, read from the end, its dual selections. On the empty word no gate takes
the twist: the entry of the identity of the input port at the twist, followed by the entries of the child
(`MultLines.prow_split`). -/
def stripSH (f i₁ C _i₂ : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (_sv : A.Sel)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f with
  | .table l s t =>
      match stripOf l (portWordAt ws s) (portWordAt ws t) with
      | some W =>
          if W = [] then P.compE (idLE ((portWordAt ws s).map X.letterOf) h) (xC c)
          else stripE nextPort P gateE idE xC (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)))
            W ((portWordAt ws s).map X.letterOf)
            (SelWord.move (topC code C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)))
              ((A.den (O off)).take W.length)) ((A.den (O off)).drop W.length).reverse h c
      | none => none
  | _ => none

end Handle


/-! ## The strip handle at the lifts -/

/-- The letters along a word read at the ports, when they do not depend on the port, are the letters of the word. -/
theorem lettersAt_const {α π β : Type} (nextPort : α → π → π) (f : α → β) :
    ∀ (W : List α) (Q : π), PortNest.lettersAt nextPort (fun a _ => f a) W Q = W.map f
  | [], _ => rfl
  | a :: W, Q => by simp only [PortNest.lettersAt, lettersAt_const nextPort f W (nextPort a Q), List.map_cons]

section ChildL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {lift : Fin n → H}
  {act : H → R.Perms → R.Perms}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}

/-- **The output selected word of the child of a word subdivision at the lifts** (Lemmas 13.27 and 14.34): in the
output selected word of `G; (I_{u₁} ⊗ (C ⊗ I_{u₃}))` the part after its first `u₁.length` letters, of the length of the
output word of `C`, is the output selected word of `C` at the left lift of `u₃`, read on the middle part of the output
selected word of `G` moved by `1`, when the identity of `u₃` carries the label `1`. -/
theorem outSelL_child (SL : LiftedSelLaws lift act mv Cons outSelL) {Q u₁ u₂ u₃ Y : List (Fin n)}
    (G : Expr S Q (u₁ ++ (u₂ ++ u₃))) (C : Expr S u₂ Y) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp G (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (h1 : ℓ.2.2.2.2.2.2 = 1) (tu : List (Σ a : Fin n, Fin (readers a))) (htu : tu.map Sigma.fst = Q) :
    ((outSelL ρ (Expr.comp G (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ tu).drop
        u₁.length).take Y.length =
      outSelL (leftLift lift u₃ ρ) C ℓ.2.2.2.2.2.1
        (mv 1 (leftLift lift u₂ (leftLift lift u₃ ρ)) (((outSelL ρ G ℓ.2.1 tu).drop u₁.length).take u₂.length)) := by
  have hyl : (outSelL ρ G ℓ.2.1 tu).map Sigma.fst = u₁ ++ (u₂ ++ u₃) := SL.letters_outSel ρ G ℓ.2.1 tu htu
  rw [SL.outSel_comp, SL.outSel_tensor, SL.outSel_tensor]
  have hA := congrArg List.length (SL.letters_outSel (leftLift lift (Y ++ u₃) ρ) (Expr.id u₁) ℓ.2.2.2.1
    (mv (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2) (leftLift lift u₁ (leftLift lift (Y ++ u₃) ρ))
      ((outSelL ρ G ℓ.2.1 tu).take u₁.length))
    (by rw [SL.letters_mv, List.map_take, hyl, List.take_left' rfl]))
  have hB := congrArg List.length (SL.letters_outSel (leftLift lift u₃ ρ) C ℓ.2.2.2.2.2.1
    (mv (Expr.top (Expr.id u₃) ℓ.2.2.2.2.2.2) (leftLift lift u₂ (leftLift lift u₃ ρ))
      (((outSelL ρ G ℓ.2.1 tu).drop u₁.length).take u₂.length))
    (by rw [SL.letters_mv, List.map_take, List.map_drop, hyl, List.drop_left' rfl, List.take_left' rfl]))
  simp only [List.length_map] at hA hB
  rw [List.drop_left' hA, List.take_left' hB]
  change outSelL (leftLift lift u₃ ρ) C ℓ.2.2.2.2.2.1 (mv ℓ.2.2.2.2.2.2 _ _) = _
  rw [h1]

end ChildL

/-- **The probe row at the lifts splits off its input list** (Lemma 14.37 at the lifts): the local matrix of
the identity of the input word at the label `h` and the twist `s`, followed by the probe row at the label and the
twist `1` and the same output column. -/
theorem LiftedLetters.mrow_typedVal_split {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
    {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
    {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H)
    (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s) sv ev c =
      M.compP (T.word u (leftLift T.σ u ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ (Expr.id u) 1 h s))
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ e ℓ 1 1) sv ev c) := by
  have hid : T.unitL laws mat A readers hreaders ρ (Expr.id u) 1 = 1 := T.unitL_id hA ρ u 1 rfl
  rw [mul_one, ← ML.mrow_mul]
  congr 1
  unfold LiftedLetters.typedVal
  rw [Matrix.submatrix_mul_equiv, hid]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, laws.slotAction_one, hA.one]

section HandleL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
  (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (lift : Fin R₀.letters → H)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
  (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
  (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)

/-- **The strip handle at the lifts** (Lemmas 13.25, 14.24, 14.34 and 14.37): at a strip coupon on the word `W`, read
at the right lift `ρ`, the label `h` and the twist `s`, the letter updates at the lifts on the entries of the enlarged
child, at the top label of the child read off the tuple at the right lift of the child, with the far selections of the
output selected word, its dual selections read from the end and the letters of its middle part. On
the empty word no gate takes the label and the twist: the entry of the identity of the input port at `(ρ, h, s)`,
followed by the entries of the child. -/
def stripSHL (f i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (_off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f with
  | .table l s₀ t =>
      match stripOf l (portWordAt ws s₀) (portWordAt ws t) with
      | some W =>
          if W = [] then P.compE (idLEL ((portWordAt ws s₀).map X.letterOf) ρ h s) (xC c)
          else PortNest.stripEL (fun a _ => far a) (fun a _ => dualL a) nextPort (fun Q => Q) lift P gateEL idEL xC
            (topCL code act inProgram outP C (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) (permLift (outP i₂) ρ))
            ((((AL.den sv).drop W.length).take ((AL.den sv).length - W.length - W.length)).map Sigma.fst) W
            ((portWordAt ws s₀).map X.letterOf) ((AL.den sv).take W.length)
            ((AL.den sv).drop ((AL.den sv).length - W.length)).reverse ρ h s c
      | none => none
  | _ => none

end HandleL

section SpecL

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {inProgram outP : CExpr R₀.signature → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {X : CompressedExpansion R₀.signature} {wp : CExpr R₀.signature → List ℕ}
  {OA : SelAlg R} {O : ℕ → OA.Sel} {Q : CExpr R₀.signature → OA.Sel → Prop}
  {AL : LiftSelAlg R₀.letters readers R.Perms H (T.moveSel readers hreaders)} {P : ProbeTables M hsize Λ val}
  {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
  {stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters))}
  {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
  {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers}

/-- **The strip handle at the lifts represents the probe row at the lifts of a word subdivision** Lemma 14.37,
Lemmas 13.25, 13.27, 14.24 and 14.37: the specification `ProbeHypsL.stripRep` of the probe evaluator at the lifts of
the letters for `stripSHL`, at the probe rows of the values at the lifts in typed coordinates, with the bound `K` of
the
ports, when the strip coupons expand to the read gates of their words (the empty word included) at input ports of
the class `portOK` of their words, the crossing of each letter keeps the class of the rest of the word and the length
of
the port (`hport`), the gates carry consistent labels of top label `1` with the value of their fixed labels, the gate
entries, the entries of the identities of the ports of length at most `K` and the identity entries are correct at every
lift, label and twist, the nested subdivision of every strip at a port of the class of its word of length at most `K`,
at the labels of its child, is nested at the lifts with the banks of its levels, and the probe rows of the children at
the ports of length at most `K` are in the bank. -/
theorem stripSHL_rep (ML : MultLines M hsize) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (K : ℕ) (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms readers (gate a Q')) (closeL localL stripL : ℕ → Bool)
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htopL : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hwb : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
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
    (hgateE : ∀ a Q' ρ h s ℓg, Q'.length ≤ K →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q') ℓg →
      P.LRepresents (gateEL a Q' ρ h s) (T.word ([far a] ++ (nextPort a Q' ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (nextPort a Q' ++ [dualL a])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q' ρ * s) ρ (gate a Q') ℓg h s)))
    (hidLE : ∀ Q' ρ h s, Q'.length ≤ K → P.LRepresents (idLEL Q' ρ h s) (T.word Q' (leftLift T.σ Q' ρ))
      (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ Q' ρ * s) ρ (Expr.id Q') 1 h s)))
    (hidE : ∀ (x : Σ a : Fin R₀.letters, Fin (readers a)) (t : R.Perms) (g ρ : H) (c : Fin M.blocks),
      P.Represents (idEL x t g ρ c)
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ [x.1] ρ * g) ρ (Expr.id [x.1]) 1 t g)
          (T.selWord readers hreaders [x] (leftLift T.σ [x.1] ρ)) (T.letters_selWord readers hreaders [x] _ rfl) c))
    (hbankS : ∀ (W Q' : List (Fin R₀.letters)) {Y : List (Fin R₀.letters)}
      (eC : Expr R₀.signature (innerPort nextPort W Q') Y) (ℓC : Expr.Labels R.Perms readers eC) (ρ : H),
      portOK W Q' → Q'.length ≤ K →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (W.map dualL).reverse ρ)
        eC ℓC →
      PortNest.NestedL (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ
        (PortNest.LevelBankL (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ
          (fun tw l => T.selWord readers hreaders tw l)
          (fun ρ {u v} e ℓ h s tv ev c => ML.mrow
            (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
            (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c) P)
        W Q' eC ℓC ρ (nestStrip far dualL nextPort gate W Q' eC) (nestLabL far dualL nextPort gate gl W Q' eC ℓC))
    (hbankC : ∀ (Q' : List (Fin R₀.letters)) {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature Q' Y)
      (ℓC : Expr.Labels R.Perms readers eC) (ρ : H), Q'.length ≤ K →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ eC ℓC →
      ∀ (h : R.Perms) (s : H) (tv : List (Σ a : Fin R₀.letters, Fin (readers a))) (ev : tv.map Sigma.fst = Y),
      (∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ Y ρ), M.isLine x.1) → ∀ c : Fin M.blocks,
        InLinesP P.rep (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ Q' ρ * s) ρ eC ℓC h s)
          (T.selWord readers hreaders tv (leftLift T.σ Y ρ)) (T.letters_selWord readers hreaders tv _ ev) c)) :
    ∀ f i₁ C i₂ : CExpr R₀.signature, isLocalC closeL localL f = false →
    isStripC stripL (.comp f (.tensor i₁ (.tensor C i₂))) = true →
    StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.comp f (.tensor i₁ (.tensor C i₂))) = some (E, ps) → E.1.length ≤ K →
    ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
    Agrees code hrL E.2.2 ℓ ps y → OracleFits wp OA O Q (.comp f (.tensor i₁ (.tensor C i₂))) off →
    Agrees code hrL E.2.2 ℓ (wordCoords ws X wp (.comp f (.tensor i₁ (.tensor C i₂))))
      (oracleTurns hr OA O (.comp f (.tensor i₁ (.tensor C i₂))) off) →
    ∀ (h : R.Perms) (s : H) (sv : AL.Sel) (svw : List (Σ a : Fin R₀.letters, Fin (readers a))), AL.den sv = svw →
    ∀ (ev : svw.map Sigma.fst = E.2.1),
    (∀ x ∈ T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ), M.isLine x.1) →
    ∀ (su : List (Σ a : Fin R₀.letters, Fin (readers a))), su.map Sigma.fst = E.1 →
    svw = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) su) →
    ∀ (col : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    (∀ {EC : Σ u v, OExpr R₀.signature u v} {psC : List ℕ}, CExpr.expandVars X ws C = some (EC, psC) →
      EC.1.length ≤ K → ∀ (ℓC : Expr.Labels R.Perms readers EC.2.2),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (permLift (outP i₂) ρ) EC.2.2 ℓC →
      Agrees code hrL EC.2.2 ℓC psC (((y.drop (nVars f)).drop (nVars i₁)).take (nVars C)) →
      OracleFits wp OA O Q C (off + nWord f + nWord i₁) →
      Agrees code hrL EC.2.2 ℓC (wordCoords ws X wp C) (oracleTurns hr OA O C (off + nWord f + nWord i₁)) →
      ∀ (svC : List (Σ a : Fin R₀.letters, Fin (readers a))),
        AL.den (AL.take (outLenC ws C) (AL.drop (outLenC ws i₁) sv)) = svC →
      ∀ (evC : svC.map Sigma.fst = EC.2.1),
        (∀ x ∈ T.selWord readers hreaders svC (leftLift T.σ EC.2.1 (permLift (outP i₂) ρ)), M.isLine x.1) →
      ∀ (suC : List (Σ a : Fin R₀.letters, Fin (readers a))), suC.map Sigma.fst = EC.1 →
      svC = T.outSelL readers hreaders couponOutL (permLift (outP i₂) ρ) EC.2.2 ℓC
        (T.moveSel readers hreaders 1 (leftLift T.σ EC.1 (permLift (outP i₂) ρ)) suC) →
      ∀ c₁ : Fin M.blocks, P.Represents (xC c₁)
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ EC.1 (permLift (outP i₂) ρ) * 1)
          (permLift (outP i₂) ρ) EC.2.2 ℓC 1 1)
          (T.selWord readers hreaders svC (leftLift T.σ EC.2.1 (permLift (outP i₂) ρ)))
          (T.letters_selWord readers hreaders svC _ evC) c₁)) →
    P.Represents (stripSHL code act inProgram outP ws X AL P T.σ far dualL nextPort stripOf gateEL idEL idLEL
        f i₁ C i₂ y off ρ h s sv col xC)
      (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ E.1 ρ * s) ρ E.2.2 ℓ h s)
        (T.selWord readers hreaders svw (leftLift T.σ E.2.1 ρ)) (T.letters_selWord readers hreaders svw _ ev) col) := by
  intro f i₁ C i₂ hloc hst hsw E ps hE hK ρ ℓ y off hc hy hfit hw h s sv svw hsv ev hl su hsu hgh col xC hxC
  have SL := liftedSelLaws_lift (laws := laws) (A := A) (act := act) T readers hreaders mat couponOutL
    couponLetters
  have PR := T.liftedProbeRules_lift readers hreaders mat ML hA hT
  cases f with
  | table l s₀ t =>
    cases i₁ with
    | identity a₁ =>
      cases i₂ with
      | identity a₂ =>
        have hl₀ : stripL l = true := hst
        -- the expansions of the arms
        obtain ⟨u, v, w, eF, eG, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
        obtain ⟨hyG, hwG⟩ := arms_comp_facts hwb hf ℓ y off hy hfit hw
        obtain ⟨u₁, v₁, u₂, v₂, eI₁, eR, pi₁, pR, hi₁, hRx, hG, rfl⟩ := expandVars_tensor_inv hg
        cases hG
        obtain ⟨-, hyR, -, hwR⟩ := arms_tensor_facts hwb hi₁ ℓ.2.2 _ _ hyG hfit.2 hwG
        obtain ⟨uC, vC, u₄, v₄, eC, eI₂, pC, pi₂, hC, hi₂, hRx', rfl⟩ := expandVars_tensor_inv hRx
        cases hRx'
        obtain ⟨hyC, -, hwC, -⟩ := arms_tensor_facts hwb hC ℓ.2.2.2.2 _ _ hyR hfit.2.2 hwR
        have hoi₂ := houtP (.identity a₂) hi₂
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hi₁ hi₂
        obtain ⟨hI₁, rfl⟩ := hi₁
        cases hI₁
        obtain ⟨hI₂, rfl⟩ := hi₂
        cases hI₂
        dsimp only at hoi₂
        -- the strip coupon
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
        obtain ⟨e, hXe, hTE, rfl⟩ := hf
        obtain ⟨hu, hTE'⟩ := Sigma.mk.inj_iff.mp hTE
        subst hu
        obtain ⟨hvs, heF⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hTE')
        obtain ⟨W, hSW, hv, rfl⟩ := hX l _ _ e hl₀ hXe
        -- the outer words are the far and dual words
        have hok := hportX l _ _ _ W hl₀ hXe hSW
        have hin := (innerPort_portOK nextPort portOK hport W _ hok).2
        obtain ⟨ht, hlen12⟩ := hsw
        have hv' : W.map far ++ (innerPort nextPort W ((portWordAt ws s₀).map X.letterOf) ++ (W.map dualL).reverse) =
            (portWordAt ws a₁).map X.letterOf ++
              ((portWordAt ws s₀).map X.letterOf ++ (portWordAt ws a₂).map X.letterOf) := by
          rw [hv, ht]
          simp only [List.map_append]
        have hlv := congrArg List.length hv'
        simp only [List.length_append, List.length_map, List.length_reverse] at hlv hin
        obtain ⟨hw₁, hrest⟩ := List.append_inj hv'.symm (by simp only [List.length_map]; omega)
        obtain ⟨-, hw₂⟩ := List.append_inj hrest (by simp only [List.length_map]; omega)
        generalize hA₁ : (portWordAt ws a₁).map X.letterOf = W₁ at *
        generalize hA₂ : (portWordAt ws a₂).map X.letterOf = W₂ at *
        subst hw₁ hw₂
        -- the inner port and the read gate
        have huC : uC = innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀)) := by
          have e1 := hv.trans hvs
          exact (List.append_cancel_right (List.append_cancel_left e1)).symm
        subst huC
        have heF' : eF = readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀)) :=
          eq_of_heq (heF.symm.trans (heq_castTarget_self hv _))
        subst heF'
        -- the child at its right lift: the left lift of the reversed dual word
        have hρC : permLift (outP (.identity a₂)) ρ = leftLift T.σ (W.map dualL).reverse ρ := by
          rw [hoi₂]
          rfl
        rw [hρC] at hxC
        have hcC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
            (leftLift T.σ (W.map dualL).reverse ρ) eC ℓ.2.2.2.2.2.1 := hc.2.1.2.1.1
        have htC := topCL_spec code act inProgram outP ws hrL SL hinP houtP htopL C hC _ ℓ.2.2.2.2.2.1 _ hcC hyC
        have h1 : ℓ.2.2.2.2.2.2 = 1 := hc.2.1.2.1.2.1
        -- the selected words
        have hlet : svw.map Sigma.fst = W.map far ++ (vC ++ (W.map dualL).reverse) := ev
        have hlen : svw.length = W.length + (vC.length + W.length) := by
          have := congrArg List.length hlet
          simpa using this
        have hlenW : (portWordAt ws a₁).length = W.length := by
          have := congrArg List.length hA₁
          simpa using this
        have hlenC : outLenC ws C = vC.length := (outLenC_spec X ws C hC).symm
        have hsvC : AL.den (AL.take (outLenC ws C) (AL.drop (outLenC ws (CExpr.identity (S := R₀.signature) a₁)) sv)) =
            (svw.drop W.length).take vC.length := by
          rw [AL.den_take, AL.den_drop, hsv, hlenC]
          simp only [outLenC, hlenW]
        have evC : ((svw.drop W.length).take vC.length).map Sigma.fst = vC := by
          rw [List.map_take, List.map_drop, hlet, List.drop_left' (by simp), List.take_left' rfl]
        have evD : ((svw.drop W.length).drop vC.length).map Sigma.fst = (W.map dualL).reverse := by
          rw [List.map_drop, List.map_drop, hlet, List.drop_left' (by simp), List.drop_left' rfl]
        have evF : (svw.take W.length).map Sigma.fst = W.map far := by
          rw [List.map_take, hlet, List.take_left' (by simp)]
        have hsplit : svw = svw.take W.length ++
            ((svw.drop W.length).take vC.length ++ (svw.drop W.length).drop vC.length) := by
          rw [List.take_append_drop, List.take_append_drop]
        -- the line letters of the child
        have hl' : ∀ x ∈ T.selWord readers hreaders (svw.take W.length ++
            ((svw.drop W.length).take vC.length ++ (svw.drop W.length).drop vC.length))
              (leftLift T.σ (W.map far ++ (vC ++ (W.map dualL).reverse)) ρ), M.isLine x.1 := by
          rw [← hsplit]
          exact hl
        rw [PR.tySel_tensorOut (svw.take W.length) _ (v := W.map far) (v' := vC ++ (W.map dualL).reverse) evF ρ,
          PR.tySel_tensorOut ((svw.drop W.length).take vC.length) _ (v := vC) (v' := (W.map dualL).reverse) evC ρ]
          at hl'
        have hlC : ∀ x ∈ T.selWord readers hreaders ((svw.drop W.length).take vC.length)
            (leftLift T.σ vC (leftLift T.σ (W.map dualL).reverse ρ)), M.isLine x.1 :=
          fun x hx => hl' x (List.mem_append_right _ (List.mem_append_left _ hx))
        -- the input selected word of the child
        have htu : (T.moveSel readers hreaders h (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ) su).map
            Sigma.fst = List.map X.letterOf (portWordAt ws s₀) :=
          (T.letters_moveSel readers hreaders h _ su).trans hsu
        have hmid := outSelL_child SL (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀))) eC ρ
          ℓ h1 _ htu
        rw [← hgh, List.length_map] at hmid
        have hsuC : (((T.outSelL readers hreaders couponOutL ρ
            (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀))) ℓ.2.1
              (T.moveSel readers hreaders h (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ) su)).drop
                W.length).take (innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀))).length).map
                  Sigma.fst = innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀)) := by
          rw [List.map_take, List.map_drop, SL.letters_outSel _ _ _ _ htu, List.drop_left' (by simp),
            List.take_left' rfl]
        have hKC : (innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀))).length ≤ K := by
          rw [(innerPort_portOK nextPort portOK hport W _ hok).2]
          exact hK
        have hxC' := fun c₁ => hxC (EC := ⟨_, _, eC⟩) hC hKC ℓ.2.2.2.2.2.1 hcC hyC hfit.2.2.1 hwC
          _ hsvC evC hlC _ hsuC hmid c₁
        -- the readers are absorbed at the output selected word
        have ev₁ : (T.selWord readers hreaders svw
            (leftLift T.σ (W.map far ++ (vC ++ (W.map dualL).reverse)) ρ)).letters =
            T.word (W.map far ++ (vC ++ (W.map dualL).reverse))
              (leftLift T.σ (W.map far ++ (vC ++ (W.map dualL).reverse)) ρ) :=
          T.letters_selWord readers hreaders svw _ hlet
        have hlift : leftLift T.σ (W.map far ++ (vC ++ (W.map dualL).reverse)) ρ =
            leftLift T.σ (stripOut far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀)) vC) ρ := by
          rw [stripOut_eq]
        have ev₂ : (T.selWord readers hreaders svw
            (leftLift T.σ (W.map far ++ (vC ++ (W.map dualL).reverse)) ρ)).letters =
            T.word (stripOut far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀)) vC)
              (leftLift T.σ (stripOut far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀)) vC) ρ) := by
          rw [stripOut_eq]
          exact ev₁
        have key := T.mrow_readStrip_eq_nest_of_sel laws ML far dualL nextPort gate gl couponOutL hA hT hR couponLetters
          hgl hgate htop W (List.map X.letterOf (portWordAt ws s₀)) eC ρ
          (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ * s) ℓ hc h s _ htu
          (T.selWord readers hreaders svw _) (by rw [hgh]) ev₁ ev₂ col
        -- the nested subdivision at the lifts and its letter updates
        have hcN := T.nestLabL_consistent laws far dualL nextPort gate gl hA hgl htop W _ eC ρ ℓ.2.2.2.2.2.1 hcC
        have hN := hbankS W (List.map X.letterOf (portWordAt ws s₀)) eC ℓ.2.2.2.2.2.1 ρ hok hK hcC
        have hB : PortNest.nestBottom (fun a _ => dualL a) nextPort T.σ W (List.map X.letterOf (portWordAt ws s₀)) ρ =
            leftLift T.σ (W.map dualL).reverse ρ := by
          rw [PortNest.nestBottom_eq, lettersAt_const]
        have hsvw : svw = PortNest.stripSelT (svw.take W.length) (svw.drop (svw.length - W.length)).reverse
            ((svw.drop W.length).take vC.length) := by
          rw [PortNest.stripSelT_eq _ _ _ (by simp; omega), List.reverse_reverse,
            show svw.length - W.length = W.length + vC.length by omega, ← List.drop_drop,
            List.take_append_drop, List.take_append_drop]
        have hfs : (svw.take W.length).map Sigma.fst = PortNest.lettersAt nextPort (fun a _ => far a) W
            (List.map X.letterOf (portWordAt ws s₀)) := by
          rw [lettersAt_const]
          exact evF
        have hds : ((svw.drop (svw.length - W.length)).reverse).map Sigma.fst =
            PortNest.lettersAt nextPort (fun a _ => dualL a) W (List.map X.letterOf (portWordAt ws s₀)) := by
          rw [lettersAt_const, List.map_reverse, List.map_drop, hlet, hlen,
            show W.length + (vC.length + W.length) - W.length = (W.map far ++ vC).length by simp; omega,
            ← List.append_assoc, List.drop_left' rfl, List.reverse_reverse]
        have ev₃ : svw.map Sigma.fst = stripOut far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀)) vC := by
          rw [stripOut_eq]
          exact hlet
        have hl₃ : ∀ x ∈ T.selWord readers hreaders svw
            (leftLift T.σ (stripOut far dualL nextPort W (List.map X.letterOf (portWordAt ws s₀)) vC) ρ),
            M.isLine x.1 := by
          rw [← hlift]
          exact hl
        have hY : ((svw.drop W.length).take (svw.length - W.length - W.length)).map Sigma.fst = vC := by
          rw [show svw.length - W.length - W.length = vC.length by omega]
          exact evC
        by_cases hW0 : W = []
        · -- the empty word: the identity of the input port at `(ρ, h, s)`, then the child at the label and twist `1`
          subst hW0
          have hρ0 : leftLift T.σ (List.map dualL ([] : List (Fin R₀.letters))).reverse ρ = ρ := by simp
          have hE0 : List.map far ([] : List (Fin R₀.letters)) ++ (vC ++ (List.map dualL []).reverse) = vC := by simp
          have evC0 : svw.map Sigma.fst = vC := hlet.trans hE0
          have hl0 : ∀ x ∈ T.selWord readers hreaders svw (leftLift T.σ vC ρ), M.isLine x.1 := by
            rw [← hE0]
            exact hl
          have hcC0 : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ eC ℓ.2.2.2.2.2.1 := by
            simpa using hcC
          have hsel : T.selWord readers hreaders svw (leftLift T.σ vC ρ) =
              T.selWord readers hreaders svw
                (leftLift T.σ
                  (List.map far ([] : List (Fin R₀.letters)) ++ (vC ++ (List.map dualL []).reverse)) ρ) := by
            rw [hE0]
          have ev₄ : (T.selWord readers hreaders svw (leftLift T.σ
              (List.map far ([] : List (Fin R₀.letters)) ++ (vC ++ (List.map dualL []).reverse)) ρ)).letters =
              T.word vC (leftLift T.σ vC ρ) :=
            (T.letters_selWord readers hreaders svw _ hlet).trans (by rw [hE0])
          have key0 : ML.mrow (T.typedVal laws mat A readers hreaders
              (leftLift T.σ (List.map X.letterOf (portWordAt ws s₀)) ρ * s) ρ _ ℓ h s)
              (T.selWord readers hreaders svw (leftLift T.σ
                (List.map far ([] : List (Fin R₀.letters)) ++ (vC ++ (List.map dualL []).reverse)) ρ)) ev₁ col =
              ML.mrow (T.typedVal laws mat A readers hreaders
                (leftLift T.σ (innerPort nextPort [] (List.map X.letterOf (portWordAt ws s₀))) ρ * s) ρ eC
                ℓ.2.2.2.2.2.1 h s)
              (T.selWord readers hreaders svw (leftLift T.σ
                (List.map far ([] : List (Fin R₀.letters)) ++ (vC ++ (List.map dualL []).reverse)) ρ)) ev₄ col := key
          have hx := hxC' col
          dsimp only at hx
          rw [hρ0] at hx
          rw [ML.mrow_congr_sel _ (show T.selWord readers hreaders
              ((svw.drop ([] : List (Fin R₀.letters)).length).take vC.length) (leftLift T.σ vC ρ) =
                T.selWord readers hreaders svw (leftLift T.σ (List.map far ([] : List (Fin R₀.letters)) ++
                  (vC ++ (List.map dualL []).reverse)) ρ) by
              rw [List.length_nil, List.drop_zero, List.take_of_length_le (le_of_eq (by simpa using hlen)), hsel]) _
            ev₄] at hx
          have hb := hbankC _ eC ℓ.2.2.2.2.2.1 ρ hKC hcC0 h s svw evC0 hl0 col
          rw [T.mrow_typedVal_split ML hA ρ eC ℓ.2.2.2.2.2.1 h s, ML.mrow_congr_sel _ hsel _ ev₄] at hb
          simp only [stripSHL, hSW, ↓reduceIte]
          rw [key0, T.mrow_typedVal_split ML hA ρ eC ℓ.2.2.2.2.2.1 h s]
          exact P.compE_spec (hidLE (innerPort nextPort [] (List.map X.letterOf (portWordAt ws s₀))) ρ h s hKC) hx hb
        · have hspec := PortNest.stripEL_spec (fun a _ => far a) (fun a _ => dualL a) nextPort gate T.σ _ _ P gateEL
            idEL xC PR K portOK
            (fun a W' Q' hOK hQ => ⟨(hport a W' Q' hOK).1, by rw [(hport a W' Q' hOK).2]; exact hQ⟩)
            (fun t => by rw [RecordDatum.act_one_right laws hA]) (fun g => RecordDatum.one_act laws hA g)
            (fun _ _ _ hg => hg) (A := fun _ => True) (fun a _ Q' ρ' ℓg hcg => htop ρ' a Q' ℓg hcg)
            (fun a _ Q' ρ' h' s' ℓg hQ hcg => hgateE a Q' ρ' h' s' ℓg hQ hcg) hidE
            ((svw.drop W.length).take vC.length) evC hN hok (fun _ _ => trivial) hK
            (by rw [hB]; exact hxC') hcN (svw.take W.length) (svw.drop (svw.length - W.length)).reverse hfs hds svw
            hsvw ev₃ hl₃ h s (fun hW => absurd hW hW0) col
          simp only [stripSHL, hSW]
          rw [ite_eq_right hW0, hsv, hρC, htC, hY, key,
            ML.mrow_congr_sel _ (congrArg (T.selWord readers hreaders svw) hlift) _
              (T.letters_selWord readers hreaders svw _ ev₃) col]
          exact hspec
      | _ => simp [isStripC] at hst
    | _ => simp [isStripC] at hst
  | _ => simp [isStripC] at hst

end SpecL

/-- **The expansion of a word subdivision** (Lemmas 14.34 and 14.37): a strip node `f ; (i₁ ⊗ (C ⊗ i₂))` whose outer
identities are on its far and dual words, expanding to `E`, has a strip coupon on a word `W` (`stripOf … = some W`) at
an input port of the class of `W`, its outer identities on the far word and the reversed dual word of `W`, its child
`C` expanding on the inner port, and `E` is the read gate of `W` followed by the identities of the far word and of the
reversed dual word around the expansion of the child; so the labels of the child are those inside the labels of `E`
(`ℓ.2.2.2.2.2.1`), and the output lengths of the first outer identity and of the child are those of `W` and of the
output word of the child. -/
theorem stripNode_facts {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature}
    {ws : SymPlGH.Record.Direct.WordProgram}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R₀.letters))}
    (portOK : List (Fin R₀.letters) → List (Fin R₀.letters) → Prop)
    (hport : ∀ a W Q', portOK (a :: W) Q' → portOK W (nextPort a Q') ∧ (nextPort a Q').length = Q'.length)
    (far dualL : Fin R₀.letters → Fin R₀.letters)
    (gate : ∀ (a : Fin R₀.letters) (Q' : List (Fin R₀.letters)),
      Expr R₀.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (stripL : ℕ → Bool)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    {l : ℕ} {s₀ t a₁ a₂ : ℕ × Bool} {C : CExpr R₀.signature} (hl₀ : stripL l = true)
    (hsw : StripWords ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))))
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l s₀ t) (.tensor (.identity a₁) (.tensor C (.identity a₂)))) =
      some (E, ps)) :
    ∃ (W vC : List (Fin R₀.letters))
      (eC : OExpr R₀.signature (innerPort nextPort W ((portWordAt ws s₀).map X.letterOf)) vC) (psC : List ℕ),
      stripOf l (portWordAt ws s₀) (portWordAt ws t) = some W ∧ CExpr.expandVars X ws C = some (⟨_, _, eC⟩, psC) ∧
      portOK W ((portWordAt ws s₀).map X.letterOf) ∧ (portWordAt ws a₁).map X.letterOf = W.map far ∧
      (portWordAt ws a₂).map X.letterOf = (W.map dualL).reverse ∧
      outLenC ws (CExpr.identity (S := R₀.signature) a₁) = W.length ∧ outLenC ws C = vC.length ∧
      E = ⟨(portWordAt ws s₀).map X.letterOf, W.map far ++ (vC ++ (W.map dualL).reverse),
        Expr.comp (readFold far dualL nextPort gate W ((portWordAt ws s₀).map X.letterOf))
          (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))⟩ := by
  obtain ⟨u, v, w, eF, eG, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
  obtain ⟨u₁, v₁, u₂, v₂, eI₁, eR, pi₁, pR, hi₁, hRx, hG, rfl⟩ := expandVars_tensor_inv hg
  cases hG
  obtain ⟨uC, vC, u₄, v₄, eC, eI₂, pC, pi₂, hC, hi₂, hRx', rfl⟩ := expandVars_tensor_inv hRx
  cases hRx'
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hi₁ hi₂
  obtain ⟨hI₁, rfl⟩ := hi₁
  cases hI₁
  obtain ⟨hI₂, rfl⟩ := hi₂
  cases hI₂
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨e, hXe, hTE, rfl⟩ := hf
  obtain ⟨hu, hTE'⟩ := Sigma.mk.inj_iff.mp hTE
  subst hu
  obtain ⟨hvs, heF⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hTE')
  obtain ⟨W, hSW, hv, rfl⟩ := hX l _ _ e hl₀ hXe
  have hok := hportX l _ _ _ W hl₀ hXe hSW
  have hin := (innerPort_portOK nextPort portOK hport W _ hok).2
  obtain ⟨ht, hlen12⟩ := hsw
  have hv' : W.map far ++ (innerPort nextPort W ((portWordAt ws s₀).map X.letterOf) ++ (W.map dualL).reverse) =
      (portWordAt ws a₁).map X.letterOf ++
        ((portWordAt ws s₀).map X.letterOf ++ (portWordAt ws a₂).map X.letterOf) := by
    rw [hv, ht]
    simp only [List.map_append]
  have hlv := congrArg List.length hv'
  simp only [List.length_append, List.length_map, List.length_reverse] at hlv hin
  obtain ⟨hw₁, hrest⟩ := List.append_inj hv'.symm (by simp only [List.length_map]; omega)
  obtain ⟨-, hw₂⟩ := List.append_inj hrest (by simp only [List.length_map]; omega)
  have hlenW : outLenC ws (CExpr.identity (S := R₀.signature) a₁) = W.length := by
    have := congrArg List.length hw₁
    simpa [outLenC] using this
  have hlenC : outLenC ws C = vC.length := (outLenC_spec X ws C hC).symm
  generalize hA₁ : (portWordAt ws a₁).map X.letterOf = W₁ at *
  generalize hA₂ : (portWordAt ws a₂).map X.letterOf = W₂ at *
  subst hw₁ hw₂
  have huC : uC = innerPort nextPort W (List.map X.letterOf (portWordAt ws s₀)) := by
    have e1 := hv.trans hvs
    exact (List.append_cancel_right (List.append_cancel_left e1)).symm
  subst huC
  have heF' : eF = readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s₀)) :=
    eq_of_heq (heF.symm.trans (heq_castTarget_self hv _))
  subst heF'
  exact ⟨W, vC, eC, pC, hSW, hC, hok, rfl, rfl, hlenW, hlenC, rfl⟩

/-! ## The strip handle over the datum at the trivial lifts -/

section Trivial

/-- **The selected words of the datum at the trivial lifts**: the selected words of `A`, moved by a label at the
trivial lift as the typed selected words of the trivial lifts are (`moveSel_trivial`). -/
def SelAlg.trivLift (A : SelAlg R) :
    LiftSelAlg R.letters R.readerCount R.Perms Unit
      (R.trivialLetters.moveSel R.readerCount RecordDatum.trivialLetters_readerCount) where
  Sel := A.Sel
  den := A.den
  lit := A.lit
  den_lit := A.den_lit
  take := A.take
  den_take := A.den_take
  drop := A.drop
  den_drop := A.den_drop
  cat := A.cat
  den_cat := A.den_cat
  move := fun h _ σ => A.move h σ
  den_move := fun h l σ => (A.den_move h σ).trans (RecordDatum.moveSel_trivial h l (A.den σ)).symm

/-- The local matrices of a matrix read on equal words are its local matrices. -/
theorem MultLines.lmatM_castWords {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u u₂ v v₂ : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    ML.lmatM (MultLines.castWords hu hv V) = ML.lmatM V := by
  subst hu hv
  rfl

/-- **At the trivial lifts the local matrices in typed coordinates are the local matrices of the datum.** -/
theorem lmat_eq_lmatM_trivial (ML : MultLines M hsize) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) :
    ML.lmat e ℓ h = ML.lmatM (R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1) R.readerCount
      RecordDatum.trivialLetters_readerCount () () e ℓ h ()) := by
  rw [typedVal_trivial laws e ℓ h, ML.lmatM_castWords, ML.lmat_eq_lmatM]

/-- **The leaves of a compressed expansion with forced lists have the top label `1`** at their consistent labellings
(Lemma 14.34): the readers, the identities and the reader layers by consistency, the table coupons,
the cups and the caps
by their forced expansions. -/
theorem topLabel_leaf_of_forced {X : CompressedExpansion R.signature} {ws : SymPlGH.Record.Direct.WordProgram}
    (forced : X.ForcedLists R laws) :
    ∀ c : CExpr R.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ ℓ : Expr.Labels R.Perms R.readerCount E.2.2,
        R.ConsistentNode laws E.2.2 ℓ → Expr.top E.2.2 ℓ = 1
  | .occ k, _, hk, _, _, _, _, _ => absurd rfl (hk k)
  | .read a, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact hc
  | .table l s t, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      rw [← R.topLabel_eq_top]
      exact SymPlGH.Record.Direct.forcedR_topLabel e (forced.table _ _ _ e he) ℓ hc
  | .identity w, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact hc
  | .cup w, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      rw [← R.topLabel_eq_top]
      exact SymPlGH.Record.Direct.forcedR_topLabel e (forced.cup _ e he) ℓ hc
  | .cap w, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      rw [← R.topLabel_eq_top]
      exact SymPlGH.Record.Direct.forcedR_topLabel e (forced.cap _ e he) ℓ hc
  | .select ls, _, _, E, ps, hE, ℓ, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [← R.topLabel_eq_top]
      exact SymPlGH.Record.Direct.readsOn_topLabel ls ℓ hc
  | .comp _ _, h, _, _, _, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _, _, _, _ => h.elim

end Trivial

section TrivialBank

/-- **At the trivial lifts the probe rows at the lifts are the probe rows of the datum**, in the form read by the
probe evaluator at the lifts (the typed input word at `(left lift) · s`, the typed output selected word at its left
lift). -/
theorem prow_eq_mrowT_trivial (ML : MultLines M hsize) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (ρ s : Unit) (sv : SelWord R)
    (ev : sv.map Sigma.fst = v) (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = ML.mrow (R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1) R.readerCount
        RecordDatum.trivialLetters_readerCount (leftLift R.trivialLetters.σ u ρ * s) ρ e ℓ h s)
      (R.trivialLetters.selWord R.readerCount RecordDatum.trivialLetters_readerCount sv
        (leftLift R.trivialLetters.σ v ρ))
      (R.trivialLetters.letters_selWord R.readerCount RecordDatum.trivialLetters_readerCount sv _ ev) c := by
  rw [prow_eq_mrow_trivial laws ML e ℓ h sv ev (ev.trans (RecordDatum.trivialLetters_word v _).symm) c]
  exact ML.mrow_congr_sel _ (RecordDatum.selWord_trivial sv _).symm _ _ c

variable (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val) (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)),
    Expr R.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
  (gl : ∀ a Q', Expr.Labels R.Perms R.readerCount (gate a Q'))

/-- **The bank of the levels over the datum makes the subdivision nested at the trivial lifts with banked levels**
(`StripBank`, `PortNest.LevelBankL`), at the labels of the subdivision built from those of a consistent child. -/
theorem nestedL_trivial_of_stripBank (hgl : ∀ a Q', R.ConsistentNode laws (gate a Q') (gl a Q'))
    (hgl1 : ∀ a Q', R.topLabel (gate a Q') (gl a Q') = 1) :
    ∀ (W Q' : List (Fin R.letters)) {Y : List (Fin R.letters)} (eC : Expr R.signature (innerPort nextPort W Q') Y)
      (ℓC : Expr.Labels R.Perms R.readerCount eC), R.ConsistentNode laws eC ℓC →
      StripBank far dualL nextPort gate ML P W Q' eC ℓC →
      PortNest.NestedL (fun a _ => far a) (fun a _ => dualL a) nextPort gate R.trivialLetters.σ
        (PortNest.LevelBankL (fun a _ => far a) (fun a _ => dualL a) nextPort gate R.trivialLetters.σ
          (fun tw l => R.trivialLetters.selWord R.readerCount RecordDatum.trivialLetters_readerCount tw l)
          (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1)
              R.readerCount RecordDatum.trivialLetters_readerCount (leftLift R.trivialLetters.σ u ρ * s) ρ e ℓ h s)
            (R.trivialLetters.selWord R.readerCount RecordDatum.trivialLetters_readerCount tv
              (leftLift R.trivialLetters.σ v ρ))
            (R.trivialLetters.letters_selWord R.readerCount RecordDatum.trivialLetters_readerCount tv _ ev) c) P)
        W Q' eC ℓC () (nestStrip far dualL nextPort gate W Q' eC) (nestLabL far dualL nextPort gate gl W Q' eC ℓC)
  | [], Q', _, eC, ℓC, _, _ => PortNest.NestedL.nil Q' eC ℓC ()
  | a :: W, Q', _, eC, ℓC, hcC, hbank => by
      have hlab := nestLab_eq_nestLabL far dualL nextPort gate gl hgl1 (a :: W) Q' eC ℓC
      obtain ⟨hb1, hb2, hb3⟩ := hbank.1 _ (nestLab_consistent far dualL nextPort gate gl hgl (a :: W) Q' eC ℓC hcC)
        (nestCLab_nestLab far dualL nextPort gate gl (a :: W) Q' eC ℓC)
      rw [hlab] at hb1 hb2 hb3
      have hbk : PortNest.LevelBankL (fun a _ => far a) (fun a _ => dualL a) nextPort gate R.trivialLetters.σ
          (fun tw l => R.trivialLetters.selWord R.readerCount RecordDatum.trivialLetters_readerCount tw l)
          (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1)
              R.readerCount RecordDatum.trivialLetters_readerCount (leftLift R.trivialLetters.σ u ρ * s) ρ e ℓ h s)
            (R.trivialLetters.selWord R.readerCount RecordDatum.trivialLetters_readerCount tv
              (leftLift R.trivialLetters.σ v ρ))
            (R.trivialLetters.letters_selWord R.readerCount RecordDatum.trivialLetters_readerCount tv _ ev) c) P
          () a Q' (nestStrip far dualL nextPort gate W (nextPort a Q') eC)
          (nestLabL far dualL nextPort gate gl (a :: W) Q' eC ℓC) := by
        refine ⟨fun h s tv ev hl c => ?_, fun tv ev hl c => ?_, fun tv ev hl c => ?_⟩
        · have hbx := hb1 h tv ev (by dsimp only at hl; rwa [RecordDatum.selWord_trivial] at hl) c
          exact Eq.mp (congrArg (InLinesP P.rep) (prow_eq_mrowT_trivial ML
            (PortNest.stripLevel (fun a _ => far a) (fun a _ => dualL a) nextPort gate a Q'
              (nestStrip far dualL nextPort gate W (nextPort a Q') eC))
            (nestLabL far dualL nextPort gate gl (a :: W) Q' eC ℓC) h () s tv ev c)) hbx
        · have hbx := hb2 tv ev (by dsimp only at hl; rwa [RecordDatum.selWord_trivial] at hl) c
          rw [prow_eq_mrowT_trivial ML _ _ 1 () 1 tv _ c] at hbx
          exact hbx
        · have hbx := hb3 tv ev (by dsimp only at hl; rwa [RecordDatum.selWord_trivial] at hl) c
          rw [prow_eq_mrowT_trivial ML _ _ 1 () 1 tv _ c] at hbx
          exact hbx
      exact PortNest.NestedL.cons a W Q' eC ℓC () _ _
        (nestedL_trivial_of_stripBank hgl hgl1 W (nextPort a Q') eC ℓC hcC hbank.2) hbk

end TrivialBank

section SpecRT

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {X : CompressedExpansion R.signature} {wp : CExpr R.signature → List ℕ}
  {A : SelAlg R} {P : ProbeTables M hsize Λ val} {O : ℕ → A.Sel} {Q : CExpr R.signature → A.Sel → Prop}
  {nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)}
  {stripOf : ℕ → SymPlGH.Record.Direct.Word → SymPlGH.Record.Direct.Word → Option (List (Fin R.letters))}
  {gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
  {idLE : List (Fin R.letters) → R.Perms → P.LEntry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The strip handle over the datum is the strip handle at the trivial lifts** at a word subdivision, at every
output selected word read from an input selected word (Lemmas 14.34 and 14.37): the far selections of the oracle value
moved by the top label of the child, and its dual selections, are the ends of the output selected word
(`outSel_readComp`, `outSel_readsOn_of_agrees`), and the letter updates at the trivial lifts are the letter updates
(`PortNest.stripEL_unit`, `topCL_oneLift`). -/
theorem stripSH_eq_stripSHL (portOK : List (Fin R.letters) → List (Fin R.letters) → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → portOK W (nextPort a Q) ∧ (nextPort a Q).length = Q.length)
    (far dualL : Fin R.letters → Fin R.letters)
    (gate : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)),
      Expr R.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (closeL localL stripL : ℕ → Bool)
    (forced : X.ForcedLists R laws)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hwb : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hQl : ∀ l s t W σ, stripL l = true → stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
      Q (.table l s t) σ → (A.den σ).letters = W.map far ++ (W.map dualL).reverse)
    (hgR : ∀ a Q', readSlots (gate a Q') = []) :
    ∀ f i₁ C i₂ : CExpr R.signature, isLocalC closeL localL f = false →
    isStripC stripL (.comp f (.tensor i₁ (.tensor C i₂))) = true →
    StripWords ws (.comp f (.tensor i₁ (.tensor C i₂))) → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.comp f (.tensor i₁ (.tensor C i₂))) = some (E, ps) →
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d)) (off : ℕ),
    R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
    OracleFits wp A O Q (.comp f (.tensor i₁ (.tensor C i₂))) off →
    Agrees code hr E.2.2 ℓ (wordCoords ws X wp (.comp f (.tensor i₁ (.tensor C i₂))))
      (oracleTurns hr A O (.comp f (.tensor i₁ (.tensor C i₂))) off) →
    ∀ (h : R.Perms) (sv : A.Sel) (svw : SelWord R), A.den sv = svw →
    ∀ (su : SelWord R), su.letters = E.1 →
    svw = outSel couponOut E.2.2 ℓ (SelWord.move h su) → ∀ (col : Fin M.blocks) (xC : Fin M.blocks → P.Entry),
    stripSH code ws X A P O nextPort stripOf gateE idE idLE f i₁ C i₂ y off h sv col xC =
      stripSHL code (fun _ g => g) (fun _ => ()) (fun _ => ()) ws X A.trivLift P (fun _ => (1 : Unit)) far dualL
        nextPort stripOf (fun a Q' _ h _ => gateE a Q' h) (fun x t _ _ c => idE x t c) (fun Q' _ h _ => idLE Q' h)
        f i₁ C i₂ y off () h () sv col xC := by
  intro f i₁ C i₂ hloc hst hsw E ps hE ℓ y off hc hy hfit hw h sv svw hsv su hsu hgh col xC
  cases f with
  | table l s t =>
    cases i₁ with
    | identity a₁ =>
      cases i₂ with
      | identity a₂ =>
        have hl₀ : stripL l = true := hst
        -- the expansions of the arms
        obtain ⟨u, v, w, eF, eG, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
        have hw' := hw
        simp only [wordCoords, arityC_eq ws hf, oracleTurns] at hw'
        obtain ⟨hwF, -⟩ := agrees_wordCoords_arms code hr hwb hf (.tensor (.identity a₁) (.tensor C (.identity a₂)))
          off hfit.1 _ hw'
        obtain ⟨hyG, hwG⟩ := arms_comp_facts hwb hf ℓ y off hy hfit hw
        obtain ⟨u₁, v₁, u₂, v₂, eI₁, eR, pi₁, pR, hi₁, hR, hG, rfl⟩ := expandVars_tensor_inv hg
        cases hG
        obtain ⟨-, hyR, -, hwR⟩ := arms_tensor_facts hwb hi₁ ℓ.2.2 _ _ hyG hfit.2 hwG
        obtain ⟨uC, vC, u₄, v₄, eC, eI₂, pC, pi₂, hC, hi₂, hR', rfl⟩ := expandVars_tensor_inv hR
        cases hR'
        obtain ⟨hyC, -, hwC, -⟩ := arms_tensor_facts hwb hC ℓ.2.2.2.2 _ _ hyR hfit.2.2 hwR
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hi₁ hi₂
        obtain ⟨hI₁, rfl⟩ := hi₁
        cases hI₁
        obtain ⟨hI₂, rfl⟩ := hi₂
        cases hI₂
        -- the strip coupon
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
        obtain ⟨e, hXe, hTE, rfl⟩ := hf
        obtain ⟨hu, hTE'⟩ := Sigma.mk.inj_iff.mp hTE
        subst hu
        obtain ⟨hvs, heF⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hTE')
        have hwpe := hwp l s t e hXe
        obtain ⟨W, hSW, hv, rfl⟩ := hX l _ _ e hl₀ hXe
        -- the outer words are the far and dual words
        have hok := hportX l _ _ _ W hl₀ hXe hSW
        have hin := (innerPort_portOK nextPort portOK hport W _ hok).2
        obtain ⟨ht, hlen12⟩ := hsw
        have hv' : W.map far ++ (innerPort nextPort W ((portWordAt ws s).map X.letterOf) ++ (W.map dualL).reverse) =
            (portWordAt ws a₁).map X.letterOf ++
              ((portWordAt ws s).map X.letterOf ++ (portWordAt ws a₂).map X.letterOf) := by
          rw [hv, ht]
          simp only [List.map_append]
        have hlv := congrArg List.length hv'
        simp only [List.length_append, List.length_map, List.length_reverse] at hlv hin
        obtain ⟨hw₁, hrest⟩ := List.append_inj hv'.symm (by simp only [List.length_map]; omega)
        obtain ⟨-, hw₂⟩ := List.append_inj hrest (by simp only [List.length_map]; omega)
        generalize hA₁ : (portWordAt ws a₁).map X.letterOf = W₁ at *
        generalize hA₂ : (portWordAt ws a₂).map X.letterOf = W₂ at *
        subst hw₁ hw₂
        -- the inner port and the read gate
        have huC : uC = innerPort nextPort W (List.map X.letterOf (portWordAt ws s)) := by
          have e1 := hv.trans hvs
          exact (List.append_cancel_right (List.append_cancel_left e1)).symm
        subst huC
        have heF' : eF = readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s)) :=
          eq_of_heq (heF.symm.trans (heq_castTarget_self hv _))
        subst heF'
        -- the top label of the child, read off the tuple
        have hcC : R.ConsistentNode laws eC ℓ.2.2.2.2.2.1 := hc.2.1.2.1.1
        have htC := topC_spec code hr ws forced C hC ℓ.2.2.2.2.2.1 _ hcC hyC
        have hT_eq : R.topLabel (Expr.tensor eC (Expr.id (W.map dualL).reverse)) ℓ.2.2.2.2 =
            R.topLabel eC ℓ.2.2.2.2.2.1 := by
          change ℓ.2.2.2.2.1 = _
          rw [hc.2.1.2.1.2.2, forced_topLabel (Expr.id (W.map dualL).reverse) trivial _ hc.2.1.2.1.2.1, mul_one]
        -- the reader slots are the slots of the oracle value
        have hgR' : readSlots (castTarget (stripOut_eq far dualL nextPort W (List.map X.letterOf (portWordAt ws s))
            (innerPort nextPort W (List.map X.letterOf (portWordAt ws s))))
              (gateFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s)))) = [] := by
          rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
        have hwF' : Agrees code hr (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s))) ℓ.2.1
            (readSlots (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s))))
            (selTurns hr (A.den (O off))) := by
          have h0 : wordCoords ws X wp (.table l s t) =
              readSlots (readFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s))) := by
            change wp (.table l s t) = _
            rw [hwpe, readSlots_castTarget]
          rw [← h0]
          exact hwF
        obtain ⟨hR₁, hR₃⟩ := agrees_readComp_readers code hr _ hgR' ℓ.2.1 _ hwF'
        have hOl := hQl l s t W (O off) hl₀ hSW hfit.1.2
        have hT : ∀ n, selTurns hr ((A.den (O off)).take n) = (selTurns hr (A.den (O off))).take n ∧
            selTurns hr ((A.den (O off)).drop n) = (selTurns hr (A.den (O off))).drop n := fun n =>
          ⟨by unfold selTurns; rw [List.map_take], by unfold selTurns; rw [List.map_drop]⟩
        have hO₁ : outSel couponOut (readsOn (W.map far)) ℓ.2.1.2.2.2.1 [] = (A.den (O off)).take (W.map far).length :=
          outSel_readsOn_of_agrees couponOut code hr _ _ _
            (by rw [SelWord.letters_take, hOl]; exact List.take_left' rfl) (by rw [(hT _).1]; exact hR₁)
        have hO₃ : outSel couponOut (readsOn (W.map dualL).reverse) ℓ.2.1.2.2.2.2.2.2 [] =
            (A.den (O off)).drop (W.map far).length :=
          outSel_readsOn_of_agrees couponOut code hr _ _ _
            (by rw [SelWord.letters_drop, hOl]; exact List.drop_left' rfl) (by rw [(hT _).2]; exact hR₃)
        -- the output selected word carries the slots of the oracle value at its ends
        have hm : (SelWord.move h su).letters = List.map X.letterOf (portWordAt ws s) := by
          rw [SelWord.letters_move]
          exact hsu
        have hshape := hgh.trans (outSel_readComp couponOut couponLetters (castTarget (stripOut_eq far dualL nextPort W
          (List.map X.letterOf (portWordAt ws s)) (innerPort nextPort W (List.map X.letterOf (portWordAt ws s))))
            (gateFold far dualL nextPort gate W (List.map X.letterOf (portWordAt ws s)))) eC ℓ hc _ hm)
        rw [hO₁, hO₃, hT_eq] at hshape
        simp only [List.length_map] at hshape
        have hOlen : (A.den (O off)).length = W.length + W.length := by
          have := congrArg List.length hOl
          simpa [SelWord.letters] using this
        have hTlen : (SelWord.move (R.topLabel eC ℓ.2.2.2.2.2.1) ((A.den (O off)).take W.length)).length =
            W.length := by
          rw [length_move_sel, List.length_take, hOlen]
          exact Nat.min_eq_left (Nat.le_add_right _ _)
        have hDlen : ((A.den (O off)).drop W.length).length = W.length := by
          rw [List.length_drop, hOlen]
          omega
        obtain ⟨hfsO, hdsO⟩ := ends_of_append _ _ _ W.length hTlen hDlen
        rw [← hshape] at hfsO hdsO
        -- the handle at the selections of the output selected word
        have hsvL : A.trivLift.den sv = svw := hsv
        simp only [stripSH, stripSHL, hSW]
        by_cases hW0 : W = []
        · simp only [hW0, ↓reduceIte]
        · rw [ite_eq_right hW0, ite_eq_right hW0, PortNest.stripEL_unit, topCL_oneLift, htC, hsvL, ← hfsO, ← hdsO]
      | _ => simp [isStripC] at hst
    | _ => simp [isStripC] at hst
  | _ => simp [isStripC] at hst


/-- **The strip handle represents the probe row of a word subdivision** (Lemma 14.37): the specification
`ProbeHyps.stripRep` for `stripSH` with the bound `K` of the ports, when the strip coupons expand to the read gates of
their words (the empty word included) at input ports of the class `portOK` of their words (`portOK W Q`: the
port `Q` before the letters of `W` pass it), the word coordinates of the table nodes are the slots of their readers,
the
oracle values at the strip coupons have the far and dual letters, the crossing of each letter keeps the class of the
rest of the word and the length of the port (`hport`), the gates carry no reader and are natural with canonical terms
and labels, the gate entries and the entries of the identities of the ports at the ports of length at most `K` and the
identity entries are correct, and the levels of every subdivision at a port of the class of its word of length at most
`K`, and the rows of the children at the ports of length at most `K`, are in the bank. The outer identities of the
subdivision are on its far and dual words: its target word is its source word between them (`StripWords`). -/
theorem stripSH_rep (ML : MultLines M hsize) (K : ℕ) (portOK : List (Fin R.letters) → List (Fin R.letters) → Prop)
    (hport : ∀ a W Q, portOK (a :: W) Q → portOK W (nextPort a Q) ∧ (nextPort a Q).length = Q.length)
    (far dualL : Fin R.letters → Fin R.letters)
    (gate : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)),
      Expr R.signature Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (GT : ∀ (a : Fin R.letters) (Q' : List (Fin R.letters)), R.OMap Q' ([far a] ++ (nextPort a Q' ++ [dualL a])))
    (gl : ∀ a Q', Expr.Labels R.Perms R.readerCount (gate a Q')) (closeL localL stripL : ℕ → Bool)
    (forced : X.ForcedLists R laws)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hwb : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (hX : ∀ l us vs e, stripL l = true → X.table l us vs = some e → ∃ W, stripOf l us vs = some W ∧
      ∃ hv : W.map far ++ (innerPort nextPort W (us.map X.letterOf) ++ (W.map dualL).reverse) = vs.map X.letterOf,
        e = castTarget hv (readFold far dualL nextPort gate W (us.map X.letterOf)))
    (hportX : ∀ l us vs e W, stripL l = true → X.table l us vs = some e → stripOf l us vs = some W →
      portOK W (us.map X.letterOf))
    (hQl : ∀ l s t W σ, stripL l = true → stripOf l (portWordAt ws s) (portWordAt ws t) = some W →
      Q (.table l s t) σ → (A.den σ).letters = W.map far ++ (W.map dualL).reverse)
    (hgR : ∀ a Q', readSlots (gate a Q') = [])
    (hgate : ∀ a Q' (ℓ : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓ →
      R.termOf laws (gate a Q') ℓ = GT a Q')
    (hgl : ∀ a Q', R.ConsistentNode laws (gate a Q') (gl a Q'))
    (htop : ∀ a Q' (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q')), R.ConsistentNode laws (gate a Q') ℓg →
      R.topLabel (gate a Q') ℓg = 1)
    (hgateE : ∀ a Q' h (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q')), Q'.length ≤ K →
      R.ConsistentNode laws (gate a Q') ℓg →
      P.LRepresents (gateE a Q' h) ([far a] ++ (nextPort a Q' ++ [dualL a])) (ML.lmat (gate a Q') ℓg h))
    (hidLE : ∀ (Q' : List (Fin R.letters)) (h : R.Perms), Q'.length ≤ K →
      P.LRepresents (idLE Q' h) Q' (ML.lmat (Expr.id Q') 1 h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (_hfar : ∀ a, M.isLine (far a)) (_hdual : ∀ a, M.isLine (dualL a))
    (hbankS : ∀ (W Q' : List (Fin R.letters)) {Y : List (Fin R.letters)}
      (eC : Expr R.signature (innerPort nextPort W Q') Y) (ℓC : Expr.Labels R.Perms R.readerCount eC),
      portOK W Q' → Q'.length ≤ K → R.ConsistentNode laws eC ℓC → StripBank far dualL nextPort gate ML P W Q' eC ℓC)
    (hbankC : ∀ (Q' : List (Fin R.letters)) {Y : List (Fin R.letters)} (eC : Expr R.signature Q' Y)
      (ℓC : Expr.Labels R.Perms R.readerCount eC), Q'.length ≤ K → R.ConsistentNode laws eC ℓC →
      ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = Y), (∀ s ∈ sv, M.isLine s.1) →
      ∀ c : Fin M.blocks, InLinesP P.rep (ML.prow eC ℓC h sv ev c)) :
    ∀ f i₁ C i₂ : CExpr R.signature, isLocalC closeL localL f = false →
    isStripC stripL (.comp f (.tensor i₁ (.tensor C i₂))) = true →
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
    P.Represents (stripSH code ws X A P O nextPort stripOf gateE idE idLE f i₁ C i₂ y off h sv col xC)
      (ML.prow E.2.2 ℓ h svw ev col) := by
  intro f i₁ C i₂ hloc hst hsw E ps hE hK ℓ y off hc hy hfit hw h sv svw hsv ev hl su hsu hgh col xC hxC
  rw [stripSH_eq_stripSHL portOK hport far dualL gate closeL localL stripL forced couponLetters hwb hwp hX hportX hQl
      hgR f i₁ C i₂ hloc hst hsw hE ℓ y off hc hy hfit hw h sv svw hsv su hsu hgh col xC,
    prow_eq_mrowT_trivial ML E.2.2 ℓ h () () svw ev col]
  refine stripSHL_rep (R₀ := R) R.trivialLetters (mat := R.signatureMat) (A := fun _ => 1) (act := fun _ g => g)
    (readers := R.readerCount) (hreaders := RecordDatum.trivialLetters_readerCount) (code := code) (hr := hr)
    (hrL := hr) (inProgram := fun _ => ()) (outP := fun _ => ()) (ws := ws) (X := X) (wp := wp) (OA := A) (O := O)
    (Q := Q) (AL := A.trivLift) (P := P) (nextPort := nextPort) (stripOf := stripOf)
    (gateEL := fun a Q' _ h _ => gateE a Q' h) (idEL := fun x t _ _ c => idE x t c)
    (idLEL := fun Q' _ h _ => idLE Q' h) (couponOutL := fun _ => couponOut) ML (twistLaws_one R)
    (twistsLetters_trivial (R := R) laws) (twistsReaders_trivial (R := R)) (fun _ => couponLetters) K portOK hport
    far dualL gate gl closeL localL stripL (fun _ {_E _ps} _ => rfl) (fun _ {_E _ps} _ => rfl) ?_ hwb hX hportX
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f i₁ C i₂ hloc hst hsw hE hK () ℓ y off ((R.consistentNode_iff_lift laws _ ℓ).mp hc) hy
    hfit hw h () sv svw hsv ev ?_ su hsu ?_ col xC ?_
  · intro c hlc hk E' ps' hE' _ ℓ' hc'
    exact topLabel_leaf_of_forced forced c hlc hk hE' ℓ' ((R.consistentNode_iff_lift laws _ ℓ').mpr hc')
  · rintro ⟨⟩ a Q' ℓg hcg
    have h₁ : R.unitOf laws (gate a Q') ℓg = R.unitOf laws (gate a Q') (gl a Q') := by
      show atUnit (R.regAlgebra laws) (R.termOf laws (gate a Q') ℓg) =
        atUnit (R.regAlgebra laws) (R.termOf laws (gate a Q') (gl a Q'))
      rw [hgate a Q' ℓg ((R.consistentNode_iff_lift laws _ _).mpr hcg), hgate a Q' (gl a Q') (hgl a Q')]
    rw [R.unitOf_eq_unitL_trivial laws, R.unitOf_eq_unitL_trivial laws] at h₁
    exact h₁
  · rintro ⟨⟩ a Q'
    exact (R.consistentNode_iff_lift laws _ _).mp (hgl a Q')
  · rintro ⟨⟩ a Q' ℓg hcg
    rw [← R.topLabel_eq_top]
    exact htop a Q' ℓg ((R.consistentNode_iff_lift laws _ _).mpr hcg)
  · rintro a Q' ⟨⟩ h' ⟨⟩ ℓg hQ hcg
    have key := hgateE a Q' h' ℓg hQ ((R.consistentNode_iff_lift laws _ _).mpr hcg)
    rw [lmat_eq_lmatM_trivial ML] at key
    exact (congrArg (fun w => P.LRepresents (gateE a Q' h') w _) (RecordDatum.trivialLetters_word _ _)).mpr key
  · rintro Q' ⟨⟩ h' ⟨⟩ hQ
    have key := hidLE Q' h' hQ
    rw [lmat_eq_lmatM_trivial ML] at key
    exact (congrArg (fun w => P.LRepresents (idLE Q' h') w _) (RecordDatum.trivialLetters_word _ _)).mpr key
  · intro x t g ρ c
    exact Eq.mp (congrArg (P.Represents (idE x t c)) (prow_eq_mrowT_trivial ML (Expr.id [x.1]) 1 t ρ g [x] rfl c))
      (hidE x t c)
  · intro W Q' Y eC ℓC _ hp hQ hcC
    exact nestedL_trivial_of_stripBank ML P far dualL nextPort gate gl hgl (fun a Q' => htop a Q' (gl a Q') (hgl a Q'))
      W Q' eC ℓC ((R.consistentNode_iff_lift laws eC ℓC).mpr hcC)
      (hbankS W Q' eC ℓC hp hQ ((R.consistentNode_iff_lift laws eC ℓC).mpr hcC))
  · intro Q' Y eC ℓC ρ hQ hcC h' s tv ev' hlv c
    exact Eq.mp (congrArg (InLinesP P.rep) (prow_eq_mrowT_trivial ML eC ℓC h' ρ s tv ev' c))
      (hbankC Q' eC ℓC hQ ((R.consistentNode_iff_lift laws eC ℓC).mpr hcC) h' tv ev'
        (fun z hz => hlv z (by rw [RecordDatum.selWord_trivial]; exact hz)) c)
  · exact fun z hz => hl z (by rwa [RecordDatum.selWord_trivial] at hz)
  · rw [outSelL_trivial, RecordDatum.moveSel_trivial]
    exact hgh
  · intro EC psC hEC hKC ℓC hcC hyC hfitC hwC svC hsvC evC hlC suC hsuC hghC c₁
    have hghC' : svC = outSel couponOut EC.2.2 ℓC (SelWord.move 1 suC) := by
      rw [outSelL_trivial, RecordDatum.moveSel_trivial] at hghC
      exact hghC
    exact Eq.mp (congrArg (P.Represents (xC c₁)) (prow_eq_mrowT_trivial ML EC.2.2 ℓC 1 _ 1 svC evC c₁))
      (hxC hEC hKC ℓC ((R.consistentNode_iff_lift laws _ ℓC).mpr hcC) hyC hfitC hwC svC hsvC evC
        (fun z hz => hlC z (by rw [RecordDatum.selWord_trivial]; exact hz)) suC hsuC hghC' c₁)

end SpecRT

end SymPlGH.Evaluation.Odd.Record
