module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCups
public import SymPlGH.Evaluation.Odd.Record.TransportDirRows
public import SymPlGH.Evaluation.Odd.Record.RowsUntwisted

/-!
# The supports of the transports of the walk through the directions of their bent strips

Lemma 14.36 (at a node with bounded local legs the support is the union, over the readings at its
bounded local legs and occurrences and the nonzero directions of its children that the table sends to a
nonzero row, of the set where the local readings take these values and the direction fibres of the children at the
columns so fixed; and the direction fibres), Lemma 14.37 (a transport is the bent strip of its travelling word with the
incoming current restricted at its own position, a bounded operation; the bank of directions).

A transport of the walk is a node with a fixed local map whose child is its bent strip: its row at a
column is the read-off at the slot of its old current of the row of the bent strip, a multiple of a representative
of the bank. At the lifts this is
the row of the typed image, the transport read of the states through the typed travelling word
(`fullRowOfL_transport_ne_zero_iff`, through `WordLines.fullRowOf_transportReadS_ne_zero_iff`); at a table node of the
walk the row does not vanish exactly when that read-off does not (`rowNZ_transport_iff`), that is, when the direction of
the bent strip at the column is a representative that the read table sends to a line (`rowNZ_transport_dir_iff`). So
the support of a transport at a reached column is the union over the slots of the old current and the representatives
of the tuples at which the old current has the slot, the bent strip has the representative as its direction at the
column, and the read table sends the slot and the representative to a nonzero row (`RowVisit.suppAt_transport_dir_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Rows

open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced trW unbendCap foldWord foldDual transportReadS
  transportFoldS portWordAt)

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {lo' : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [lo' (dualLetter a), lo' a] []}
  {co : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The row at the lifts of a transport node is the read-off at its old current of the probe row of its bent
strip** (Lemmas 14.37, 14.36 and 13.25): at the twist `1`, at a consistent labelling, when the
typed image of the expansion is the transport read of the states through the typed travelling word, the output at the
lifts is the output of the typed image on the typed input (`hsel`), and the transport read has the laws of
`WordLines.fullRowOf_transportReadS_ne_zero_iff`: the typed input followed by the mirror of its travelling part and the
typed output, read off at the typed old current `s`. -/
theorem fullRowOfL_transport_ne_zero_iff (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (hact : ∀ g, act 1 g = g) (I : T.CouponImage mat) (ρ : H) {u v : List (Fin n)} (e : OExpr S u v)
    (hU : Expr.Untwisted T.σ e)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (co k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y)
      (SymPlGH.Record.Direct.cupRep 1))
    (caps : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y)
      (SymPlGH.Record.Direct.capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (hDL : M.DualLinesAt lo') (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hcount : ∀ y ∈ Y, R.readerCount (lo' (dualLetter y)) = R.readerCount (lo' y))
    (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hrc : W.ReadCapRows hsize co lo' letterCap (WordNode.dualWord Y))
    (hcapE : (⟨_, _, SymPlGH.Record.Direct.wordCap lo' letterCap (WordNode.dualWord Y)⟩ :
      Σ u v, OExpr R.signature u v) = ⟨_, _, unbendCap lo tr capG Y N⟩)
    (hE : (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, transportReadS lo cl tr tp tin tout Y N⟩)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (tu : TSel readers) (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)).letters =
      v)
    (hsel : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ) =
      outSel co (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
        (T.selWord readers hreaders (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ)))
    (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    (hs : (T.selWord readers hreaders tu (leftLift T.σ u ρ)).drop Y.length = [s]) (es : SelWord.letters [s] = [cl N])
    (eνs : SelWord.letters (mirSel lo' Y ((T.selWord readers hreaders tu (leftLift T.σ u ρ)).take Y.length) ++
      T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ)) =
      PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 tu _ eu ev col ≠ 0 ↔
      M.readRow hsize [s] es col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
        (mirSel lo' Y ((T.selWord readers hreaders tu (leftLift T.σ u ρ)).take Y.length) ++
          T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
            (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ)) eνs col) ≠ 0 := by
  have hu : T.word u (leftLift T.σ u ρ) = foldWord lo tr Y N ++ [cl N] := congrArg Sigma.fst hE
  have hv : T.word v (leftLift T.σ v ρ) = cl (trW tr Y N) :: foldWord lo tr Y N :=
    congrArg (fun x : Σ u v, OExpr R.signature u v => x.2.1) hE
  have eu₁ : (T.selWord readers hreaders tu (leftLift T.σ u ρ)).letters = foldWord lo tr Y N ++ [cl N] :=
    (T.letters_selWord readers hreaders tu _ eu).trans hu
  have ev₁ : (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ)).letters =
        cl (trW tr Y N) :: foldWord lo tr Y N :=
    (T.letters_selWord readers hreaders _ _ ev).trans hv
  rw [W.fullRowOfL_typedImage T readers hreaders hsize hA I ρ e hU ℓ 1 tu _ eu ev col]
  obtain ⟨ℓ', -, hcons', hout', hrow'⟩ :=
    exists_labels_of_sigma (laws := laws) hE (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
  rw [hrow' W 1 _ _ _ _ eu₁ ev₁ col]
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA.one act hact ρ e hU ℓ).mp hc
  have hsv : R.posOf (T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ)) 0 = ℓ'.2.2.2.1.2.2.2.val := by
    rw [hsel, hout', posOf_outSel_transportReadS_zero]
  exact W.fullRowOf_transportReadS_ne_zero_iff ML couponLetters hFcup hFcap natural cups caps hcapT hdual hDL Y N hY
    hcount hlF hcupY hrc hcapE ℓ' (hcons'.mp hcT) _ _ eu₁ ev₁ hsv s hs es eνs ℓ₀ hc₀ col

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **The row of a transport node of the walk at a column does not vanish exactly when the read-off at its old current
of the probe row of its bent strip does not** (Lemmas 14.37 and 14.36): at a table node whose expansion
is a transport read, when a consistent labelling agreeing with the turns exists, the output at every such labelling is
`tv` and is the output of the typed image on the typed input, under the laws of `fullRowOfL_transport_ne_zero_iff`. -/
theorem rowNZ_transport_iff (ML : MultLines M hsize) (hA : TwistLaws R A act) (hact : ∀ g, act 1 g = g)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (I : T.CouponImage mat) (ρ : H) (l : ℕ) (p q : ℕ × Bool)
    (e : OExpr S ((portWordAt ws p).map X.letterOf) ((portWordAt ws q).map X.letterOf))
    (hX : X.table l (portWordAt ws p) (portWordAt ws q) = some e) (hU : Expr.Untwisted T.σ e)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (co k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y)
      (SymPlGH.Record.Direct.cupRep 1))
    (caps : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y)
      (SymPlGH.Record.Direct.capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (hDL : M.DualLinesAt lo') (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hcount : ∀ y ∈ Y, R.readerCount (lo' (dualLetter y)) = R.readerCount (lo' y))
    (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hrc : W.ReadCapRows hsize co lo' letterCap (WordNode.dualWord Y))
    (hcapE : (⟨_, _, SymPlGH.Record.Direct.wordCap lo' letterCap (WordNode.dualWord Y)⟩ :
      Σ u v, OExpr R.signature u v) = ⟨_, _, unbendCap lo tr capG Y N⟩)
    (hE : (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, transportReadS lo cl tr tp tin tout Y N⟩)
    (y τ : List (Fin d)) (tu tv : TSel readers) (hy : y = []) (hlet : tu.letters = (portWordAt ws p).map X.letterOf)
    (hlab : ∃ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ ∧
        Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ)
    (hout : ∀ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ →
      T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu) = tv)
    (hsel : ∀ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ →
      T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ) =
        outSel co (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
          (T.selWord readers hreaders
            (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu)
            (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)))
    (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    (hs : (T.selWord readers hreaders tu (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).drop Y.length = [s])
    (es : SelWord.letters [s] = [cl N])
    (eνs : SelWord.letters (mirSel lo' Y ((T.selWord readers hreaders tu
        (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
      T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) =
      PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.table l p q) y τ tu col ↔
      M.readRow hsize [s] es col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
        (mirSel lo' Y ((T.selWord readers hreaders tu
          (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
          T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) eνs col) ≠ 0 := by
  subst hy
  have key : ∀ ℓ : Expr.Labels R.Perms readers e,
      ∀ hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ,
      Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ →
      ∀ ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu)).letters =
          (portWordAt ws q).map X.letterOf,
      (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 tu _ hlet ev col ≠ 0 ↔
        M.readRow hsize [s] es col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
          (mirSel lo' Y ((T.selWord readers hreaders tu
            (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
            T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) eνs col) ≠ 0) := by
    intro ℓ hc hτ ev
    have hv := hout ℓ hc hτ
    have hsl := hsel ℓ hc hτ
    subst hv
    exact fullRowOfL_transport_ne_zero_iff W T readers hreaders mat A act couponOutL hsize ML hA hact I ρ e hU
      couponLetters hFcup hFcap natural cups caps hcapT hdual hDL Y N hY hcount hlF hcupY hrc hcapE hE ℓ hc tu hlet
      ev hsl s hs es eνs ℓ₀ hc₀ col
  constructor
  · rintro ⟨E, ps, hE', ℓ, eu, ev, hc, -, hτ, hne⟩
    simp only [CExpr.expandVars, hX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE'
    obtain ⟨rfl, rfl⟩ := hE'
    exact (key ℓ hc hτ ev).mp hne
  · intro hne
    obtain ⟨ℓ, hc, hτ⟩ := hlab
    have ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu)).letters =
          (portWordAt ws q).map X.letterOf :=
      T.letters_outSelL hcl ρ e ℓ _ ((T.letters_moveSel readers hreaders _ _ _).trans hlet)
    exact ⟨⟨_, _, e⟩, [], by simp [CExpr.expandVars, hX], ℓ, hlet, ev, hc, List.Forall₂.nil, hτ,
      (key ℓ hc hτ ev).mpr hne⟩

/-- **The row of a transport node of the walk in the direction form** (Lemma 14.36 over the bent strip;
Lemma 14.37): nonzero at a column exactly when the direction of the bent strip there is a representative that the read
table sends, at the typed old current, to a line, when the direction `dir` names the representative of the probe row
of the bent strip in the bank, and the read-offs of the representatives are in the lines of the row evaluator. -/
theorem rowNZ_transport_dir_iff {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P : ProbeTables M hsize Λ val}
    {Te : EvenTables M hsize Λ val} (Rd : ReadTables P Te) (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (hact : ∀ g, act 1 g = g)
    (hcl : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k → (couponOutL ρ k g tu).letters = S.output k)
    (I : T.CouponImage mat) (ρ : H) (l : ℕ) (p q : ℕ × Bool)
    (e : OExpr S ((portWordAt ws p).map X.letterOf) ((portWordAt ws q).map X.letterOf))
    (hX : X.table l (portWordAt ws p) (portWordAt ws q) = some e) (hU : Expr.Untwisted T.σ e)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (co k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y)
      (SymPlGH.Record.Direct.cupRep 1))
    (caps : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y)
      (SymPlGH.Record.Direct.capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (hDL : M.DualLinesAt lo') (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hcount : ∀ y ∈ Y, R.readerCount (lo' (dualLetter y)) = R.readerCount (lo' y))
    (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hrc : W.ReadCapRows hsize co lo' letterCap (WordNode.dualWord Y))
    (hcapE : (⟨_, _, SymPlGH.Record.Direct.wordCap lo' letterCap (WordNode.dualWord Y)⟩ :
      Σ u v, OExpr R.signature u v) = ⟨_, _, unbendCap lo tr capG Y N⟩)
    (hE : (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, transportReadS lo cl tr tp tin tout Y N⟩)
    (y τ : List (Fin d)) (tu tv : TSel readers) (hy : y = []) (hlet : tu.letters = (portWordAt ws p).map X.letterOf)
    (hlab : ∃ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ ∧
        Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ)
    (hout : ∀ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ →
      T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu) = tv)
    (hsel : ∀ ℓ : Expr.Labels R.Perms readers e,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      Agrees code hrL e ℓ (wordCoords ws X wp (.table l p q)) τ →
      T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ) =
        outSel co (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
          (T.selWord readers hreaders
            (T.moveSel readers hreaders 1 (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ) tu)
            (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)))
    (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    (hs : (T.selWord readers hreaders tu (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).drop Y.length = [s])
    (es : SelWord.letters [s] = [cl N])
    (eνs : SelWord.letters (mirSel lo' Y ((T.selWord readers hreaders tu
        (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
      T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) =
      PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N
        [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks)
    (dir : Fin (P.n + 1))
    (hdir : ∀ r : Fin P.n, dir = r.castSucc ↔ ∃ μ : L.K, μ ≠ 0 ∧
      ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
        (mirSel lo' Y ((T.selWord readers hreaders tu
          (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
          T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) eνs col = μ • P.rep r)
    (hbank : InLinesP P.rep (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
        (mirSel lo' Y ((T.selWord readers hreaders tu
          (leftLift T.σ ((portWordAt ws p).map X.letterOf) ρ)).take Y.length) ++
          T.selWord readers hreaders tv (leftLift T.σ ((portWordAt ws q).map X.letterOf) ρ)) eνs col))
    (hreadT : ∀ r : Fin P.n, InLines Te.rep (M.readRow hsize [s] rfl col (P.rep r))) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.table l p q) y τ tu col ↔
      ∃ r : Fin P.n, dir = r.castSucc ∧ ∃ x, Rd.rd s col r = some (some x) := by
  rw [rowNZ_transport_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ML hA hact hcl I ρ l p q e
    hX hU couponLetters hFcup hFcap natural cups caps hcapT hdual hDL Y N hY hcount hlF hcupY hrc hcapE hE y τ tu tv
    hy hlet hlab hout hsel s hs es eνs ℓ₀ hc₀ col, Rd.readRow_ne_zero_iff s es col hbank hreadT]
  exact exists_congr fun r => and_congr_left' (hdir r).symm

end Rows

section Transport

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

end RowVisit

end Transport

end SymPlGH.Evaluation.Odd.Record
