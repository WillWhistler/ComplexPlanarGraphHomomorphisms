module

public import SymPlGH.Even.Direct.Route.RouteOccHandle
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Even.EvenRouteCircleCuts
public import SymPlGH.Even.Direct.ExprSigmaFacts

/-!
# The handle of the readers of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters (Section 13).

The walk at the lifts reads a reader, a layer of readers and an occurrence read at its output (`IsReaderBlock`) as one
block, at the label and the twist `1`, on its input moved by its label at the left lift of the input word. A reader and
a layer of readers are untwisted (`untwisted_readsOn`), so at a right lift they are expressions of the typed datum, the
typed image of their expansion (`LiftedLetters.typedImage`), and their column is the column of the evaluator of the
typed datum on the typed image, at the typed labels read off the tuple, on the selected word of the input at its left
lift (`readsColL`, `selColL`), with the leaf function of the typed datum. An occurrence read at its output is one row
(Section 14): its coupon need not keep the selected parts, so its row is not the composite of the rows of the coupon
and of the layer, and its column is the entry of the table of the occurrences read at their output (`occReadTableL`) at
the labels read off the tuple (`occReadLabelL`), an entry representing the row of the composite at the label and the
twist `1`. Such entries exist where the rows are in the lines and the ledger pays their coefficients (`occReadScales`,
finitely many and nonzero, `occReadRep_of_scales`). The handle of the readers (`routeRdH`) is this column on the untyped
selected word of the input.

The column and the output of a block depend only on its tokens, the part of the tuple of its variables, the right lift
and the untyped selected word of its input (`rdKeyProgram`). The blocks of at most `mV` variables with inputs of at most `mR`
letters give finitely many keys (`rdKeys`), so the column and the output are fixed tables on these keys
(`routeRdP`, `routeRdOP`), read through the parse of the tokens (`CExpr.parse_tokens`). At the root token of a block of
the expression of the environment these programs compute the handle (`routeRdP_run`) and the output of the block
(`routeRdOP_run`), the output being an explicit selected word typed from the left lift of the output word of the block
(`outOL_reader`, `rdLiftAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef occKeyLBits slotLBits listsUpTo mem_listsUpTo noneCol)

/-! ## The occurrences read at their output -/

section OccReadExpr

variable {n : ℕ} {S : CouponSignature n}

/-- **The expansion of an occurrence read at its output** (Lemma 14.37): the coupon followed by the layer of the
readers of its output word. -/
def occReadExpr (k : Fin S.coupons) (ls : List (Fin n)) (hv : ls = S.output k) : OExpr S (S.input k) ls :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) (castSource hv (readsOn ls))

/-- The labels of an expression as labels of the expression retyped at its source. -/
def castSourceLabels {G : Type} (readers : Fin n → ℕ) {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers (castSource h e) := by
  subst h
  exact id

end OccReadExpr

section OccReadLabels

variable {L : ExactFieldPresentation} {RT : RecordDatum L} (R₀ : RecordDatum L) (d : ℕ)
  (readers : Fin R₀.letters → ℕ) (code : RT.Perms ↪ Fin d)

/-- **The labels of an occurrence read at its output read off the part of the tuple of its variables**: the label of
the coupon decoded from the first variable, at the coupon and at the root, and the labels of the layer at the slots of
the other variables (`readsLabelsL`). -/
def occReadLabelL (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ys : List (Fin d)) :
    Option (SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv)) :=
  match (ys.head?).bind (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code),
      readsLabelsL R₀.signature RT.Perms readers ls (ys.drop 1) with
  | some g, some ℓr => some (show SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers
      (occReadExpr (S := R₀.signature) k ls hv) from (g, (g, castSourceLabels readers hv (readsOn ls) ℓr)))
  | _, _ => none

end OccReadLabels

section OccReadTable

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
    occROK k ls hv ℓ ρ tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
      (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))

open Classical in
/-- **The table of the occurrences read at their output at the lifts** (Lemma 14.37, the occurrence factors; the
occurrence and the readers of its output are one row): at a key whose input selected word is on the input word of the
coupon, whose output is on the output word and where the condition `occROK` holds, an entry representing the row of
the composite at the label and the twist `1`. -/
def occReadTableL (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) : Tb.Entry :=
  if eu : tu.map Sigma.fst = R₀.signature.input k then
    if ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls then
      if hok : occROK k ls hv ℓ ρ tu then (hrepR k ls hv ℓ ρ tu col eu ev hok).choose else none
    else none
  else none

/-- The entry of the table of the occurrences read at their output represents the row of the composite. -/
theorem occReadTableL_rep (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters))
    (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls)
    (hok : occROK k ls hv ℓ ρ tu) :
    Tb.Represents (occReadTableL Tb R₀ T readers hreaders couponOutL rowL occROK hrepR k ls hv ℓ ρ tu col)
      (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu)
        eu ev col) := by
  have e : occReadTableL Tb R₀ T readers hreaders couponOutL rowL occROK hrepR k ls hv ℓ ρ tu col =
      (hrepR k ls hv ℓ ρ tu col eu ev hok).choose := by
    simp [occReadTableL, eu, ev, hok]
  rw [e]
  exact (hrepR k ls hv ℓ ρ tu col eu ev hok).choose_spec

end OccReadTable

/-! ## The coefficients of the rows of the occurrences read at their output -/

section OccReadScales

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws} {n : ℕ}
  {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  (rowL : H → ∀ {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)

/-- **The rows of the occurrences read at their output at every key** at the label and the twist `1`: at every
coupon, labelling, right lift and column, and at every pair of selected words over the input word of the coupon and
its output word. -/
def occReadRows : Set M.FullRow :=
  ⋃ (k : Fin S.coupons)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := S) k (S.output k) rfl))
    (ρ : H) (u : {u : List (Σ a : Fin n, Fin (readers a)) // u.map Sigma.fst = S.input k})
    (v : {v : List (Σ a : Fin n, Fin (readers a)) // v.map Sigma.fst = S.output k}) (j : Fin M.blocks),
    {rowL ρ (occReadExpr k (S.output k) rfl) ℓ 1 1 u.val v.val u.property v.property j}

/-- The row of an occurrence read at its output at a key is one of the rows of `occReadRows`. -/
theorem mem_occReadRows (k : Fin S.coupons) (ls : List (Fin n)) (hv : ls = S.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := S) k ls hv)) (ρ : H)
    (tu tv : List (Σ a : Fin n, Fin (readers a))) (eu : tu.map Sigma.fst = S.input k) (ev : tv.map Sigma.fst = ls)
    (j : Fin M.blocks) :
    rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu tv eu ev j ∈ occReadRows rowL := by
  subst hv
  simp only [occReadRows, Set.mem_iUnion]
  exact ⟨k, ℓ, ρ, ⟨tu, eu⟩, ⟨tv, ev⟩, j, rfl⟩

/-- **The rows of the occurrences read at their output are finitely many** over a finite group of lifts. -/
theorem occReadRows_finite [Finite H] : (occReadRows rowL).Finite := by
  unfold occReadRows
  refine Set.finite_iUnion fun k => ?_
  have := selections_finite (readers := readers) (S.input k)
  have := selections_finite (readers := readers) (S.output k)
  repeat' (apply Set.finite_iUnion; intro)
  exact Set.finite_singleton _

/-- **The coefficients of the rows of the occurrences read at their output** against the representatives `rep`: the
nonzero `c` with a row of `occReadRows` equal to `c` times a representative. These are the scalars the ledger pays for
the table of the occurrences read at their output. -/
def occReadScales {m : ℕ} (rep : Fin m → M.FullRow) : Set L.K :=
  {c | c ≠ 0 ∧ ∃ x ∈ occReadRows rowL, ∃ r, x = c • rep r}

end OccReadScales

section OccReadRep

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)

/-- **The rows of the occurrences read at their output are represented by entries when the ledger pays their
coefficients** (the hypothesis `hrepR`): where the rows are in the lines (`inLines_fullRowOfL` at the composite, which
keeps the selected parts by `keepsSelL_comp_reads`) and the ledger values contain the coefficients `occReadScales`. -/
theorem occReadRep_of_scales
    (hpay : ∀ c ∈ occReadScales rowL Tb.rep, ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c)
    (hlines : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      occROK k ls hv ℓ ρ tu →
      InLines Tb.rep (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col)) :
    ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
      (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
      (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
      occROK k ls hv ℓ ρ tu →
      ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
        (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col) :=
  fun k ls hv ℓ ρ tu col eu ev hok =>
    EvenProg.exists_represents_of_inLines Tb (hlines k ls hv ℓ ρ tu col eu ev hok) fun c r hc e =>
      hpay c ⟨hc, _, mem_occReadRows rowL k ls hv ℓ ρ tu _ eu ev col, r, e⟩

end OccReadRep

/-! ## The columns and the outputs of the readers -/

section Values

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
    occROK k ls hv ℓ ρ tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
      (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (code : RT.Perms ↪ Fin d)

/-- **The column at the lifts of an untwisted expression at a right lift** (Lemma 13.25): the column of the evaluator
of the typed datum, with its leaf function, on the typed image of the expression at the typed labels, at the label
`1`, on the selected word of the input at the left lift of the input word. -/
def readsColL (ρ : H) {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ e)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e) (tu : TSel readers) (col : Fin M.blocks) :
    Tb.Entry :=
  Tb.evalE couponOut carries leaf (LiftedLetters.typedImage Im ρ e hU)
    (LiftedLetters.typedLabel Im readers hreaders ρ e hU ℓ) 1 (T.selWord readers hreaders tu (leftLift T.σ u ρ)) col

/-- **The column of a layer of readers at a right lift**: at the labels of its slots read off the tuple
(`readsLabelsL`), the column at the lifts of its expansion; no entry where a slot is not a reader. -/
def selColL (ls : List (Fin R₀.letters)) (ys : List (Fin d)) (ρ : H) (tu : TSel readers) :
    Fin M.blocks → Tb.Entry :=
  match readsLabelsL R₀.signature RT.Perms readers ls ys with
  | some ℓ =>
      readsColL Tb R₀ T readers hreaders couponOut carries leaf Im ρ (readsOn ls) (untwisted_readsOn T.σ ls) ℓ tu
  | none => noneCol Tb

/-- **The column of a block read by the readers at a right lift** (Lemma 14.37): a reader at
the slot of its variable, a layer of readers at the slots of its variables, an occurrence read at its output by the
entry of the table of the occurrences read at their output at the labels read off the tuple; no entry at any other
block. -/
def rdHVal : CExpr R₀.signature → List (Fin d) → H → TSel readers → Fin M.blocks → Tb.Entry
  | .read a, ys, ρ, tu =>
      match ys.head? with
      | some t =>
          if ht : t.val < readers a then
            readsColL Tb R₀ T readers hreaders couponOut carries leaf Im ρ
              (SymPlGH.Evaluation.Odd.Record.Expr.read a) trivial ((1 : RT.Perms), ⟨t.val, ht⟩) tu
          else noneCol Tb
      | none => noneCol Tb
  | .select ls, ys, ρ, tu => selColL Tb R₀ d T readers hreaders couponOut carries leaf Im ls ys ρ tu
  | .comp (.occ k) (.select ls), ys, ρ, tu => fun col =>
      if hv : ls = R₀.signature.output k then
        match occReadLabelL R₀ d readers code k ls hv ys with
        | some ℓ => occReadTableL Tb R₀ T readers hreaders couponOutL rowL occROK hrepR k ls hv ℓ ρ tu col
        | none => none
      else none
  | _, _, _, _ => noneCol Tb

/-- **The output of a block read by the readers at a right lift**: the slot of the variable of a reader, the output
selection of a layer of readers at the slots of its variables, the output selection of the layer of an occurrence read
at its output on the output selection of its coupon at the label of its variable. -/
def rdOutW : CExpr R₀.signature → List (Fin d) → H → TSel readers → TSel readers
  | .read a, ys, _, _ =>
      match ys.head? with
      | some t => if ht : t.val < readers a then [⟨a, ⟨t.val, ht⟩⟩] else []
      | none => []
  | .select ls, ys, ρ, tu =>
      match readsLabelsL R₀.signature RT.Perms readers ls ys with
      | some ℓ => T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tu
      | none => []
  | .comp (.occ k) (.select ls), ys, ρ, tu =>
      match readsLabelsL R₀.signature RT.Perms readers ls (ys.drop 1) with
      | some ℓ => T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ
          (couponOutL ρ k (((ys.head?).bind (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code)).getD 1) tu)
      | none => []
  | _, _, _, _ => []

end Values

/-! ## The keys of the blocks read by the readers -/

section Keys

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (readers : Fin R₀.letters → ℕ) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- The encoding of a key of a block read by the readers: its tokens, the part of the tuple of its variables, the
right lift and the untyped selected word of its input. -/
abbrev rdKeyBits : BitEncoding (List CToken × List (Fin d) × H × TSel readers) :=
  prodBitEncoding (listBitEncoding ctokenBits) (prodBitEncoding (listBitEncoding (finBitEncoding d))
    (prodBitEncoding (liftBits H) (listBitEncoding (slotLBits R₀.letters readers))))

/-- **The key of a block read by the readers at a frame**: the tokens of the subterm at the position, the part of the
tuple of its variables, the right lift of the state and the untyped selected word of the input, read by single-letter
cuts up to `mR` letters. -/
def rdKeyProgram (mR : ℕ) : Program (EL × FRL) (List CToken × List (Fin d) × H × TSel readers) FBL
    (rdKeyBits R₀ d readers (H := H)) :=
  let e : Program (EL × FRL) EL FBL (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let fr : Program (EL × FRL) FRL FBL (wgFrBits (liftStBits RT H) (aToksBits RT H)) := projectSecond _ _
  let p : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp fr)
  let yv : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) FBL
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr)))
  let st : Program _ (LiftSt H RT.Perms) FBL (liftStBits RT H) := (projectFirst _ _).comp sx
  let xs : Program _ (List (Tok RT × (H × H))) FBL (aToksBits RT H) := (projectSecond _ _).comp sx
  let toks : Program _ (List CToken) FBL (listBitEncoding ctokenBits) :=
    (EvenProg.sliceELP Tb LB Gl R₀ H d).comp (e.fanout p)
  let ys : Program _ (List (Fin d)) FBL (listBitEncoding (finBitEncoding d)) :=
    (EvenProg.ysELP Tb LB Gl R₀ H d).comp (e.fanout (p.fanout yv))
  let ρ : Program _ H FBL (liftBits H) := (projectFirst _ _).comp st
  let tu : Program _ (TSel readers) FBL (listBitEncoding (slotLBits R₀.letters readers)) :=
    (tdDenLP Tb LB Gl R₀ d readers un hun (slotLBits R₀.letters readers) mR).comp (e.fanout xs)
  toks.fanout (ys.fanout (ρ.fanout tu))

omit [Group H] in
/-- Running the reader key program returns the slice and readings of the visit. -/
theorem rdKeyProgram_run (mR : ℕ) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (rdKeyProgram Tb LB Gl R₀ d readers un hun mR).run (e, (t, p, yv, off, st, xs)) =
      ((EvenProg.sliceELP Tb LB Gl R₀ H d).run (e, p), (EvenProg.ysELP Tb LB Gl R₀ H d).run (e, (p, yv)), st.1,
        (tdDenLP Tb LB Gl R₀ d readers un hun (slotLBits R₀.letters readers) mR).run (e, xs)) := by
  simp only [rdKeyProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- **The blocks read by the readers of at most `mV` variables**: the readers, the layers of readers and the
occurrences read at their output, with layers of at most `mV` letters. -/
def rdBlocks (mV : ℕ) : List (CExpr R₀.signature) :=
  (List.finRange R₀.letters).map CExpr.read ++ (listsUpTo (List.finRange R₀.letters) mV).map CExpr.select ++
    (List.finRange R₀.signature.coupons).flatMap fun k =>
      (listsUpTo (List.finRange R₀.letters) mV).map fun ls => CExpr.comp (.occ k) (.select ls)

/-- **The keys of the blocks read by the readers**: the tokens of a block of `rdBlocks`, a part of a tuple of at most
`mV` variables, a right lift and an input of at most `mR` letters. -/
def rdKeys (mV mR : ℕ) : List (List CToken × List (Fin d) × H × TSel readers) :=
  (rdBlocks R₀ mV).flatMap fun s => (listsUpTo (List.finRange d) mV).flatMap fun ys =>
    (Finset.univ : Finset H).toList.flatMap fun ρ =>
      (listsUpTo (Finset.univ : Finset (Σ a : Fin R₀.letters, Fin (readers a))).toList mR).map fun tu =>
        (s.tokens, ys, ρ, tu)

/-- **A block read by the readers of at most `mV` variables is among `rdBlocks`.** -/
theorem mem_rdBlocks (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
    {mV : ℕ} {s : CExpr R₀.signature} (hs : IsReaderBlock carriesC isIslandC s) (hnv : nVars s ≤ mV) :
    s ∈ rdBlocks R₀ mV := by
  unfold rdBlocks
  cases s with
  | read a => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
  | select ls =>
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ls, ?_, rfl⟩))
      refine mem_listsUpTo _ mV ls ?_ (fun a _ => List.mem_finRange a)
      simpa [nVars, CExpr.varKinds] using hnv
  | comp f g =>
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hs.2
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨ls, ?_, rfl⟩⟩)
      refine mem_listsUpTo _ mV ls ?_ (fun a _ => List.mem_finRange a)
      have : nVars (CExpr.comp (CExpr.occ (S := R₀.signature) k) (CExpr.select ls)) = ls.length + 1 := by
        simp [nVars, CExpr.varKinds]
      omega
  | occ _ => exact hs.elim
  | table _ _ _ => exact hs.elim
  | identity _ => exact hs.elim
  | cup _ => exact hs.elim
  | cap _ => exact hs.elim
  | tensor _ _ => exact hs.elim

omit [Group H] [DecidableEq H] in
/-- **The key of a block read by the readers is among the keys**, at a part of the tuple of its variables and an
input of at most `mR` letters. -/
theorem mem_rdKeys (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool)
    {mV mR : ℕ} {s : CExpr R₀.signature} (hs : IsReaderBlock carriesC isIslandC s) (hnv : nVars s ≤ mV)
    (ys : List (Fin d)) (hys : ys.length ≤ nVars s) (ρ : H) (tu : TSel readers) (htu : tu.length ≤ mR) :
    (s.tokens, ys, ρ, tu) ∈ rdKeys R₀ d readers (H := H) mV mR := by
  unfold rdKeys
  refine List.mem_flatMap.mpr ⟨s, mem_rdBlocks R₀ carriesC isIslandC hs hnv, List.mem_flatMap.mpr ⟨ys,
    mem_listsUpTo _ mV ys (by omega) (fun a _ => List.mem_finRange a), List.mem_flatMap.mpr ⟨ρ, by simp,
      List.mem_map.mpr ⟨tu, mem_listsUpTo _ mR tu htu (fun a _ => by simp), rfl⟩⟩⟩⟩

end Keys

/-! ## The programs of the readers -/

section Programs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
    occROK k ls hv ℓ ρ tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
      (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (code : RT.Perms ↪ Fin d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- The column of a block read by the readers at a key, read through the parse of its tokens. -/
def rdColAt (x : List CToken × List (Fin d) × H × TSel readers) : Fin M.blocks → Tb.Entry :=
  match CExpr.parse (S := R₀.signature) x.1 with
  | some s => rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code s x.2.1
      x.2.2.1 x.2.2.2
  | none => noneCol Tb

/-- The output word of a block read by the readers: the letter of a reader, the word of a layer of readers and of the
layer of an occurrence read at its output. -/
def rdOutWord : CExpr R₀.signature → List (Fin R₀.letters)
  | .read a => [a]
  | .select ls => ls
  | .comp (.occ _) (.select ls) => ls
  | _ => []

/-- The left lift of the output word of a block read by the readers at a key, read through the parse of its tokens. -/
def rdLiftAt (x : List CToken × List (Fin d) × H × TSel readers) : H :=
  match CExpr.parse (S := R₀.signature) x.1 with
  | some s => leftLift T.σ (rdOutWord R₀ s) x.2.2.1
  | none => 1

/-- The output of a block read by the readers at a key, read through the parse of its tokens. -/
def rdOutAt (x : List CToken × List (Fin d) × H × TSel readers) : TSel readers :=
  match CExpr.parse (S := R₀.signature) x.1 with
  | some s => rdOutW R₀ d T readers hreaders couponOutL code s x.2.1 x.2.2.1 x.2.2.2
  | none => []

/-- **The program of the readers** (Lemma 14.37): the column of the block read by the readers at the key of
the frame, a fixed table on the keys of the blocks of at most `mV` variables with inputs of at most `mR` letters. -/
def routeRdP (mV mR : ℕ) : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (fixedFiniteValueTableProgram (rdKeyBits R₀ d readers (H := H)) (colBits Tb LB) (rdKeys R₀ d readers mV mR)
    (rdColAt Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code)
    (noneCol Tb)).comp (rdKeyProgram Tb LB Gl R₀ d readers un hun mR)

/-- The table of the outputs of the blocks read by the readers. -/
abbrev rdOutTabProgram (mV mR : ℕ) : Program (List CToken × List (Fin d) × H × TSel readers) (TSel readers)
    (rdKeyBits R₀ d readers (H := H)) (listBitEncoding (slotLBits R₀.letters readers)) :=
  fixedFiniteValueTableProgram (rdKeyBits R₀ d readers (H := H)) (listBitEncoding (slotLBits R₀.letters readers))
    (rdKeys R₀ d readers mV mR) (rdOutAt R₀ d T readers hreaders couponOutL code) []

/-- The table of the left lifts of the output words of the blocks read by the readers. -/
abbrev rdLiftTabProgram (mV mR : ℕ) : Program (List CToken × List (Fin d) × H × TSel readers) H
    (rdKeyBits R₀ d readers (H := H)) (liftBits H) :=
  fixedFiniteValueTableProgram (rdKeyBits R₀ d readers (H := H)) (liftBits H) (rdKeys R₀ d readers mV mR)
    (rdLiftAt R₀ d T readers) 1

/-- **The output program of the readers**: the explicit output of the block read by the readers at the key of the
frame, a fixed table on the keys, typed from the left lift of the output word of the block (`selWordLP`) and annotated
at the table of the environment. -/
def routeRdOP (mV mR : ℕ) : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  let tv : Program (EL × FRL) (TSel readers) FBL (listBitEncoding (slotLBits R₀.letters readers)) :=
    (rdOutTabProgram R₀ d T readers hreaders couponOutL code mV mR).comp (rdKeyProgram Tb LB Gl R₀ d readers un hun mR)
  let lOut : Program (EL × FRL) H FBL (liftBits H) :=
    (rdLiftTabProgram R₀ d T readers mV mR).comp (rdKeyProgram Tb LB Gl R₀ d readers un hun mR)
  let sw : Program (EL × FRL) (SelWord RT) FBL EvenProg.swBits :=
    (selWordLP R₀ T readers hreaders).comp (tv.fanout lOut)
  let tab : Program (EL × FRL) (List (H × H)) FBL (liftTableBits H) :=
    (EvenProg.elTabProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)
  EvenProg.singleProgram ((annTokProgram T un).comp ((EvenProg.mkTok (constant _ NB 0) sw (constant _ NB 0)
    (constant _ EvenProg.permsBits default) (constant _ BB false)).fanout tab))

/-- Running the reader output program returns the annotated tokens of the reader. -/
theorem routeRdOP_run (mV mR : ℕ) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms)
    (xs : List (Tok RT × (H × H))) :
    (routeRdOP Tb LB Gl R₀ d T readers hreaders un hun couponOutL code mV mR).run (e, (t, p, yv, off, st, xs)) =
      [annTok T un e.2.1.2 (EvenProg.litTok (T.selWord readers hreaders
        ((rdOutTabProgram R₀ d T readers hreaders couponOutL code mV mR).run
          ((rdKeyProgram Tb LB Gl R₀ d readers un hun mR).run (e, (t, p, yv, off, st, xs))))
        ((rdLiftTabProgram R₀ d T readers mV mR).run
          ((rdKeyProgram Tb LB Gl R₀ d readers un hun mR).run (e, (t, p, yv, off, st, xs))))))] := by
  simp only [routeRdOP, EvenProg.singleProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    constant_run, EvenProg.mkTok_run, annTokProgram_run, EvenProg.elTabProgram_run, selWordLP_run]
  rfl

/-- **The handle of the readers at the lifts at the typed datum** (Lemma 14.37): the column of the block
read by the readers at the right lift on the untyped selected word of its input. -/
def routeRdH (s : CExpr R₀.signature) (y : List (Fin d)) (_off : ℕ) (ρ : H) (τ : (AL).Sel) (col : Fin M.blocks) :
    Tb.Entry :=
  rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code s y ρ ((AL).den τ) col

omit [DecidableEq H] in
/-- A move keeps the length of the untyped selected word of a typed term. -/
theorem length_den_move (g : RT.Perms) (l : H) (σ : (AL).Sel) :
    ((AL).den ((AL).move g l σ)).length = ((AL).den σ).length := by
  rw [(AL).den_move]
  have h := T.letters_moveSel readers hreaders g l ((AL).den σ)
  simpa [TSel.letters] using congrArg List.length h

/-- **The key of a block at its root token** of the expression of the environment: its tokens, the part of the tuple of
its variables, the right lift of the state and the untyped selected word of the input, on an input of at most `mR`
letters. -/
theorem rdKeyProgram_root (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (mR : ℕ) {s : CExpr R₀.signature} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 s q v) (t off : ℕ)
    (st : LiftSt H RT.Perms) (τ : (AL).Sel) (hlen : ((AL).den τ).length ≤ mR) :
    (rdKeyProgram Tb LB Gl R₀ d readers un hun mR).run
        (e, (t, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 τ.1)) =
      (s.tokens, EvenProg.yseg y v s, st.1, (AL).den τ) := by
  have hden : (DecoSel.den P D τ.1).length ≤ mR := by
    have h1 : ((AL).den τ).length = (DecoSel.den P D τ.1).length := by
      show (untypeSel readers un hun (DecoSel.den P D τ.1)).length = _
      simp [untypeSel]
    omega
  rw [rdKeyProgram_run, tdDenLP_run Tb LB Gl R₀ d T readers un hun hks P D lens vals e hctx hfits hsl e.2.1.2 τ.1 τ.2 mR
    hden]
  subst he
  rw [EvenProg.sliceELP_root (laws := laws) c P₀ y b hs, EvenProg.ysELP_root (laws := laws) c P₀ y b hs]
  rfl

/-- The part of the tuple of the variables of a subterm has at most as many variables as the subterm. -/
theorem length_yseg_le {α : Type} (y : List α) (v : ℕ) (s : CExpr R₀.signature) :
    (EvenProg.yseg y v s).length ≤ nVars s :=
  List.length_take_le _ _

/-- **At the root token of a block read by the readers the program of the readers computes the handle of the
readers** (Lemma 14.37; the hypothesis `hrdC` of `tdEntryP_run_td` at the moved input): on the environment
of the expression, whose base holds the context of the typed program with its slot data, at a block of at most `mV`
variables and an input of at most `mR` letters. -/
theorem routeRdP_run (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (mV mR : ℕ)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : EvenProg.SubAt c 0 0 s q v) (hrb : IsReaderBlock carriesC isIslandC s)
    (hnv : nVars s ≤ mV) (t off : ℕ) (st : LiftSt H RT.Perms) (τ : (AL).Sel) (hlen : ((AL).den τ).length ≤ mR) :
    (routeRdP Tb LB Gl R₀ d T readers hreaders un hun couponOut carries leaf Im couponOutL rowL occROK hrepR code mV
        mR).run (e, (t, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 τ.1)) =
      fun col => routeRdH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf Im couponOutL
        rowL occROK hrepR code s (EvenProg.yseg y v s) off st.1 τ col := by
  simp only [routeRdP, Program.comp_run]
  rw [rdKeyProgram_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons code X letterP letter_run code₀ c P₀
    y b e he hctx hfits hsl hks mR hs t off st τ hlen,
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_rdKeys R₀ d readers carriesC isIslandC hrb hnv _
      (length_yseg_le R₀ y v s) st.1 _ hlen)]
  simp only [rdColAt, CExpr.parse_tokens]
  rfl

omit [DecidableEq H] in
/-- **The output of a block read by the readers is explicit** (Lemma 14.37): the output handle `tdHoutL` at a reader
and at a layer of readers, and at an occurrence read at its output the output of its layer on the output of the
occurrence, are the explicit selected words `rdOutW` on the untyped selected word of the input, typed from the left
lift of the output word of the block. -/
theorem outOL_reader (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
    (Or Ir : ℕ → DecoSel RT RT.Perms) (inProgram outP : CExpr R₀.signature → H)
    (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) {s : CExpr R₀.signature}
    (hrb : IsReaderBlock carriesC isIslandC s) (ys : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel) :
    outOL code act inProgram outP ws (AL) (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀
        table₀ ws couponOut cl tr trLabel hr couponOutL code Or Ir) s ys off ρ τ =
      litAt T readers hreaders un hun act P D hunlo hS hcons (leftLift T.σ (rdOutWord R₀ s) ρ)
        (rdOutW R₀ d T readers hreaders couponOutL code s ys ρ ((AL).den τ)) := by
  cases s with
  | read a =>
      show tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir (.read a) ys off ρ τ = _
      cases hy : ys.head? with
      | none =>
          simp only [tdHoutL, rdOutW, hy]
          rfl
      | some t =>
          by_cases ht : t.val < readers a
          · simp only [tdHoutL, rdOutW, rdOutWord, hy, ht, ↓reduceDIte]
          · simp only [tdHoutL, rdOutW, hy, ht, ↓reduceDIte]
            rfl
  | select ls =>
      show tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir (.select ls) ys off ρ τ = _
      cases hℓ : readsLabelsL R₀.signature RT.Perms readers ls ys with
      | none =>
          simp only [tdHoutL, rdOutW, hℓ]
          rfl
      | some ℓ => simp only [tdHoutL, rdOutW, rdOutWord, hℓ]
  | comp f g =>
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hrb.2
      have hn : nVars (CExpr.occ (S := R₀.signature) k) = 1 := by simp [nVars, CExpr.varKinds]
      have hh : (ys.take 1).head? = ys.head? := by
        rw [List.head?_take]
        simp
      show tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀ ws couponOut cl tr
          trLabel hr couponOutL code Or Ir (.select ls) (ys.drop (nVars (CExpr.occ (S := R₀.signature) k)))
          (off + nWord (CExpr.occ (S := R₀.signature) k)) ρ
          (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀ ws couponOut cl tr
            trLabel hr couponOutL code Or Ir (.occ k) (ys.take (nVars (CExpr.occ (S := R₀.signature) k))) off ρ τ) = _
      rw [hn]
      cases hℓ : readsLabelsL R₀.signature RT.Perms readers ls (ys.drop 1) with
      | none =>
          simp only [tdHoutL, rdOutW, hℓ]
          rfl
      | some ℓ =>
          simp only [tdHoutL, rdOutW, rdOutWord, hℓ, hh,
            den_litAt T readers hreaders un hun act P D hunlo hS hcons]
  | occ _ => exact hrb.elim
  | table _ _ _ => exact hrb.elim
  | identity _ => exact hrb.elim
  | cup _ => exact hrb.elim
  | cap _ => exact hrb.elim
  | tensor _ _ => exact hrb.elim

/-- **At the root token of a block read by the readers the output program of the readers computes its output**
(Lemma 14.37; the hypothesis `hrdO` of `tdEntryP_run_td` at the moved input), annotated at the table of the
environment: on the environment of the expression, whose base holds the context of the typed program with its slot
data, at a block of at most `mV` variables and an input of at most `mR` letters. -/
theorem routeRdOP_root (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (lo₀ : Letter → Fin R₀.letters) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
    (Or Ir : ℕ → DecoSel RT RT.Perms) (carriesC : Fin R₀.signature.coupons → Bool)
    (isIslandC : CExpr R₀.signature → Bool) (mV mR : ℕ) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : EvenProg.SubAt c 0 0 s q v) (hrb : IsReaderBlock carriesC isIslandC s) (hnv : nVars s ≤ mV) (t off : ℕ)
    (st : LiftSt H RT.Perms) (τ : (AL).Sel) (hlen : ((AL).den τ).length ≤ mR) :
    (routeRdOP Tb LB Gl R₀ d T readers hreaders un hun couponOutL code mV mR).run
        (e, (t, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 τ.1)) =
      encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
        (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (AL)
        (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀ (eraseDecorated P₀)
          couponOut cl tr trLabel hr couponOutL code Or Ir) s (EvenProg.yseg y v s) off st.1 τ).1 := by
  rw [routeRdOP_run, rdKeyProgram_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons code X letterP
    letter_run code₀ c P₀ y b e he hctx hfits hsl hks mR hs t off st τ hlen, rdOutTabProgram,
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_rdKeys R₀ d readers carriesC isIslandC hrb hnv _
      (length_yseg_le R₀ y v s) st.1 _ hlen), rdLiftTabProgram,
    fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_rdKeys R₀ d readers carriesC isIslandC hrb hnv _
      (length_yseg_le R₀ y v s) st.1 _ hlen),
    outOL_reader R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut Im couponOutL code lo₀ table₀
      (eraseDecorated P₀) cl tr trLabel hr Or Ir _ _ carriesC isIslandC hrb]
  simp only [rdOutAt, rdLiftAt, CExpr.parse_tokens]
  rfl

/-- **At the root token of a leaf read by the readers the output program of the readers computes its output handle**
(the hypothesis `hrdO'` of `tdEntryP_run_td`): at a reader and at a layer of readers the output of the block is its
output handle. -/
theorem routeRdOP_leaf (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    (c : CExpr R₀.signature) (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl)
    (e : WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lens, vals))
    (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (lo₀ : Letter → Fin R₀.letters) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
    (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
    (Or Ir : ℕ → DecoSel RT RT.Perms) (carriesC : Fin R₀.signature.coupons → Bool)
    (isIslandC : CExpr R₀.signature → Bool) (mV mR : ℕ) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : EvenProg.SubAt c 0 0 s q v) (hl : IsLeafC s) (hrb : IsReaderBlock carriesC isIslandC s)
    (hnv : nVars s ≤ mV) (t off : ℕ) (st : LiftSt H RT.Perms) (τ : (AL).Sel) (hlen : ((AL).den τ).length ≤ mR) :
    (routeRdOP Tb LB Gl R₀ d T readers hreaders un hun couponOutL code mV mR).run
        (e, (t, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 τ.1)) =
      encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D hunlo hS hcons Im lo₀ table₀
        (eraseDecorated P₀) couponOut cl tr trLabel hr couponOutL code Or Ir s (EvenProg.yseg y v s) off st.1 τ).1 := by
  rw [routeRdOP_root Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut Im couponOutL code X
    letterP letter_run code₀ c P₀ y b e he hctx hfits hsl hks lo₀ table₀ cl tr trLabel hr Or Ir carriesC isIslandC
    mV mR hs hrb hnv t off st τ hlen]
  cases s with
  | comp _ _ => exact hl.elim
  | tensor _ _ => exact hl.elim
  | _ => rfl

/-! ### The three equations of the readers in the form of the walk -/

end Programs

/-! ## The layers of readers of the compressed expressions of the route -/

section Layers

variable {n : ℕ} {S : CouponSignature n}

/-- **The longest input or output word of a coupon.** -/
def couponArity (S : CouponSignature n) : ℕ :=
  (List.finRange S.coupons).foldr (fun k m => max m (max (S.input k).length (S.output k).length)) 0

/-- The input length of a coupon of the list is at most the coupon arity of the list. -/
theorem le_couponArity_of_mem (S : CouponSignature n) :
    ∀ (ks : List (Fin S.coupons)) (k : Fin S.coupons), k ∈ ks →
      (S.input k).length ≤ ks.foldr (fun k m => max m (max (S.input k).length (S.output k).length)) 0 ∧
        (S.output k).length ≤ ks.foldr (fun k m => max m (max (S.input k).length (S.output k).length)) 0
  | [], _, h => absurd h List.not_mem_nil
  | k' :: ks, k, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := le_couponArity_of_mem S ks k h
        omega

/-- Every input and output word of a coupon has at most `couponArity` letters. -/
theorem le_couponArity (k : Fin S.coupons) :
    (S.input k).length ≤ couponArity S ∧ (S.output k).length ≤ couponArity S :=
  le_couponArity_of_mem S _ k (List.mem_finRange k)

/-- **Every layer of readers of a compressed expression has at most `m` letters.** -/
def CExpr.LayersLE (m : ℕ) : CExpr S → Prop
  | .select ls => ls.length ≤ m
  | .comp f g => CExpr.LayersLE m f ∧ CExpr.LayersLE m g
  | .tensor f g => CExpr.LayersLE m f ∧ CExpr.LayersLE m g
  | _ => True

variable {m : ℕ}

/-- A subterm of an expression with short layers has short layers. -/
theorem layersLE_of_subAt {c : CExpr S} {q v : ℕ} {s : CExpr S} {q' v' : ℕ} (h : EvenProg.SubAt c q v s q' v')
    (hc : c.LayersLE m) : s.LayersLE m := by
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih.1
  | compR _ ih => exact ih.2
  | tens_l _ ih => exact ih.1
  | tens_r _ ih => exact ih.2

/-- **A block read by the readers with short layers has at most `m + 1` variables.** -/
theorem nVars_le_of_layersLE (carriesC : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) {s : CExpr S}
    (hrb : IsReaderBlock carriesC isIslandC s) (hs : s.LayersLE m) : nVars s ≤ m + 1 := by
  cases s with
  | read a => simp [nVars, CExpr.varKinds]
  | select ls =>
      have h : ls.length ≤ m := hs
      simp only [nVars, CExpr.varKinds, List.length_map]
      omega
  | comp f g =>
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hrb.2
      have h : ls.length ≤ m := hs.2
      simp only [nVars, CExpr.varKinds, List.length_append, List.length_singleton, List.length_map]
      omega
  | occ _ => exact hrb.elim
  | table _ _ _ => exact hrb.elim
  | identity _ => exact hrb.elim
  | cup _ => exact hrb.elim
  | cap _ => exact hrb.elim
  | tensor _ _ => exact hrb.elim

/-- An identity row has bounded layers. -/
theorem layersLE_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool), (idRow (S := S) e0 addr row).LayersLE m
  | [] => trivial
  | _ :: row => ⟨trivial, layersLE_idRow e0 addr row⟩

/-- Rotating keeps the layers bounded. -/
theorem layersLE_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : c.LayersLE m) : (rotNode e0 addr p row c).LayersLE m :=
  ⟨⟨trivial, ⟨⟨trivial, hc⟩, trivial⟩⟩, ⟨⟨trivial, layersLE_idRow e0 addr row⟩, trivial⟩⟩

/-- Iterated rotation keeps the layers bounded. -/
theorem layersLE_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), x.2.LayersLE m → (rotK e0 addr k x).2.LayersLE m
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h => layersLE_rotK e0 addr k _ (layersLE_rotNode e0 addr p row h)

/-- Capping keeps the layers bounded. -/
theorem layersLE_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : c.LayersLE m) : (capNode e0 addr p' row c).LayersLE m :=
  ⟨hc, ⟨trivial, layersLE_idRow e0 addr row⟩⟩

/-- Fusion keeps the layers bounded. -/
theorem layersLE_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × CExpr S}
    (hx : x.2.LayersLE m) (hy : y.2.LayersLE m) : (fuseNodes e0 addr e b x y).2.LayersLE m := by
  unfold fuseNodes
  exact layersLE_capNode e0 addr _ _ (layersLE_rotK e0 addr _ _
    ⟨layersLE_rotK e0 addr _ _ hx, layersLE_rotK e0 addr _ _ hy⟩)

/-- Capping a loop keeps the layers bounded. -/
theorem layersLE_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × CExpr S}
    (hx : x.2.LayersLE m) : (capLoop e0 addr e b x).2.LayersLE m := by
  unfold capLoop
  exact layersLE_capNode e0 addr _ _ (layersLE_rotK e0 addr _ _ hx)

/-- An elimination step keeps the layers bounded. -/
theorem layersLE_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {L : List (List (ℕ × Bool) × CExpr S)}
    (hL : ∀ z ∈ L, z.2.LayersLE m) : ∀ z ∈ elimStep e0 addr L, z.2.LayersLE m := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    have perm := (fuseSplit_spec hs).1
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact layersLE_fuseNodes e0 addr _ _ (hL x (perm.symm.subset List.mem_cons_self))
        (hL y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      have perm := (capSplit_spec hs).1
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact layersLE_capLoop e0 addr _ _ (hL x (perm.symm.subset List.mem_cons_self))
      · exact hL z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact hL

/-- Elimination keeps the layers bounded. -/
theorem layersLE_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (L : List (List (ℕ × Bool) × CExpr S)), (∀ z ∈ L, z.2.LayersLE m) →
      ∀ z ∈ eliminate e0 addr k L, z.2.LayersLE m
  | 0, _, hL => hL
  | k + 1, _, hL => layersLE_eliminate e0 addr k _ (layersLE_elimStep e0 addr hL)

/-- Closing the nodes keeps the layers bounded. -/
theorem layersLE_closeNodes (e0 : ℕ) :
    ∀ L : List (List (ℕ × Bool) × CExpr S), (∀ z ∈ L, z.2.LayersLE m) → (closeNodes e0 L).LayersLE m
  | [], _ => trivial
  | x :: rest, hL => ⟨hL x List.mem_cons_self, layersLE_closeNodes e0 rest fun z hz => hL z (List.mem_cons_of_mem _ hz)⟩

/-- A read layer over a piece with bounded layers has bounded layers. -/
theorem layersLE_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : piece.LayersLE m) :
    ∀ row : List (ℕ × Bool), (readLayer e0 addr q0 piece row).LayersLE m
  | [] => trivial
  | q :: row => by
      refine ⟨?_, layersLE_readLayer e0 addr q0 hp row⟩
      by_cases h : q = q0
      · simp only [h, ↓reduceIte]
        exact hp
      · simp only [h, ↓reduceIte]
        trivial

/-- A read piece has bounded layers. -/
theorem layersLE_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    (readPiece (S := S) a u).LayersLE m :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- Adding reads keeps the layers bounded. -/
theorem layersLE_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), c.LayersLE m →
      (withReads letter endOf e0 addr row pieces c).LayersLE m
  | [], _, hc => hc
  | st :: rest, c, hc => by
      unfold withReads
      rw [List.foldl_cons]
      by_cases hp : readPort endOf st ∈ row
      · rw [ite_eq_left hp]
        exact layersLE_withReads letter endOf e0 addr row rest _
          ⟨hc, layersLE_readLayer e0 addr _ (layersLE_readPiece _ _) row⟩
      · rw [ite_eq_right hp]
        exact layersLE_withReads letter endOf e0 addr row rest c hc

/-- A cut cap has bounded layers. -/
theorem layersLE_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (cutCap (S := S) letter A ts).LayersLE m
  | [] => trivial
  | _ :: ts => ⟨⟨trivial, layersLE_readPiece _ _⟩, layersLE_cutCap letter A ts⟩

/-- A tensor of expressions with bounded layers has bounded layers. -/
theorem layersLE_tensorList : ∀ (cs : List (CExpr S)) (r : CExpr S), (∀ c ∈ cs, c.LayersLE m) →
    tensorList cs = some r → r.LayersLE m
  | [], _, _, h => by simp [tensorList] at h
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList] at h
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hc c List.mem_cons_self,
        layersLE_tensorList (c' :: cs) r' (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hr'⟩

/-- A fresh piece has bounded layers. -/
theorem layersLE_freshPiece (rl : Letter → Fin n) (ws : WordProgram) (fresh : Bool) (c : ℕ) :
    (freshPiece (S := S) rl ws fresh c).LayersLE m := by
  unfold freshPiece
  split
  · exact ⟨trivial, trivial⟩
  · trivial

/-- Fresh pieces have bounded layers. -/
theorem layersLE_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fl : List Bool) (ps : List ℕ), ∀ x ∈ List.zipWith (freshPiece (S := S) rl ws) fl ps, x.LayersLE m
  | [], _, _, hx => by simp at hx
  | _ :: _, [], _, hx => by simp at hx
  | b :: fl, c :: ps, x, hx => by
      rw [List.zipWith_cons_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact layersLE_freshPiece rl ws b c
      · exact layersLE_zipWith_freshPiece rl ws fl ps x hx

/-- **A table of list `1` with the readers of its fresh outputs has layers of at most `m` letters.** -/
theorem layersLE_tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    (tableExpr NT ws l s t).LayersLE m := by
  unfold tableExpr
  split
  · rename_i r hr
    refine ⟨trivial, ?_⟩
    unfold freshReadOf at hr
    split at hr
    · exact layersLE_tensorList _ r (layersLE_zipWith_freshPiece NT.readLetter ws _ _) hr
    · exact absurd hr (by simp)
  · trivial

/-- **The readers of the read inputs of a table have layers of at most `m` letters.** -/
theorem layersLE_inReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : ri.LayersLE m := by
  unfold inReadOf at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact layersLE_tensorList _ ri (layersLE_zipWith_freshPiece NT.readLetter ws _ _) h
    · exact absurd h (by simp)

/-- **A coupon of a recipe has layers of at most `m` letters** when every input and output word of a coupon has: a
table with the readers of its read inputs and its fresh outputs, an occurrence with the layers of its input and output
words (all but the last output letter at a decoder). -/
theorem layersLE_couponExpr (hm : couponArity S ≤ m) (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    (couponExpr NT ws l s t).LayersLE m := by
  have hk : ∀ k : Fin S.coupons, (S.input k).length ≤ m ∧ (S.output k).length ≤ m := fun k =>
    ⟨(le_couponArity k).1.trans hm, (le_couponArity k).2.trans hm⟩
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      exact ⟨layersLE_inReadOf hri, layersLE_tableExpr NT ws l s t⟩
    · exact layersLE_tableExpr NT ws l s t
  · split
    · rename_i k _
      split
      · have h1 : (S.output k).dropLast.length ≤ m := by
          rw [List.length_dropLast]
          have := (hk k).2
          omega
        exact ⟨(hk k).1, ⟨trivial, ⟨h1, trivial⟩⟩⟩
      · exact ⟨(hk k).1, ⟨trivial, (hk k).2⟩⟩
    · trivial

/-- The translated recipe with cuts has bounded layers when its coupons and caps do. -/
theorem layersLE_translateRecipeCut (ra : ℕ → ℕ) {couponOf : ℕ → ℕ → ℕ → CExpr S} {capOf : ℕ → CExpr S}
    (hco : ∀ l s t, (couponOf l s t).LayersLE m) (hca : ∀ w, (capOf w).LayersLE m) :
    ∀ r : SymPlGH.Record.Direct.Expr, (translateRecipeCut ra couponOf capOf r).LayersLE m
  | .coupon _ _ _ => hco _ _ _
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap _ => hca _
  | .comp f g => ⟨layersLE_translateRecipeCut ra hco hca f, layersLE_translateRecipeCut ra hco hca g⟩
  | .tensor f g => ⟨layersLE_translateRecipeCut ra hco hca f, layersLE_translateRecipeCut ra hco hca g⟩

/-- **A node of a state has layers of at most `m` letters** (Lemma 14.34), when every input and output word of
a coupon has and the nodes of list `1` have: a coupon node of list `1`, an occurrence with the layers of its words, an
owner through its recipe. -/
theorem layersLE_nodeExpr {K : Type} [Field K] [StarRing K] (hm : couponArity S ≤ m) (NT : NodeTables S)
    (hNT : ∀ ws addr l row, (NT.listOneNode ws addr l row).LayersLE m) (T : ReplayTable K) (ws₀ ws : WordProgram)
    (addr ra : ℕ → ℕ) (v : MacroVertex) : (nodeExpr NT T ws₀ ws addr ra v).LayersLE m := by
  unfold nodeExpr
  split
  · rename_i l _
    split
    · exact hNT _ _ _ _
    · split
      · rename_i k _
        exact ⟨(le_couponArity k).1.trans hm, ⟨trivial, (le_couponArity k).2.trans hm⟩⟩
      · trivial
  · rename_i recipe _
    rw [← translateRecipeCut_plain ra (couponExpr NT ws) recipe]
    exact layersLE_translateRecipeCut ra (capOf := fun w => .cap (ra w, false)) (layersLE_couponExpr hm NT ws)
      (fun _ => trivial) recipe

/-- **A node with the compiled caps of the cuts and the readers of its strand starts has layers of at most `m`
letters**, when the compiled caps have. -/
theorem layersLE_nodeExprReadsC {K : Type} [Field K] [StarRing K] (hm : couponArity S ≤ m)
    (X : CompressedExpansion S) (NT : NodeTables S) (hNT : ∀ ws addr l row, (NT.listOneNode ws addr l row).LayersLE m)
    (T : ReplayTable K) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
    (capOf : MacroState → ℕ → CExpr S) (p : MacroState) (hcap : ∀ w, (capOf p w).LayersLE m) (v : MacroVertex) :
    (nodeExprReadsC X NT T progOf addrOf raOf capOf p v).LayersLE m := by
  unfold nodeExprReadsC
  refine layersLE_withReads _ _ _ _ _ _ _ ?_
  unfold nodeExprC
  split
  · exact layersLE_nodeExpr hm NT hNT T _ _ _ _ v
  · exact layersLE_translateRecipeCut _ (layersLE_couponExpr hm NT _) hcap _

/-- **The compressed expression of a state with the readers at the cuts has layers of at most `m` letters**
(Lemma 14.34): the elimination composes the nodes with cups, caps and identities only, every layer of a node
is the input or the output word of a coupon (all but the last output letter at a decoder), and the readers of the
strand starts and of the cuts are single readers. -/
theorem layersLE_compressReplayC {K : Type} [Field K] [StarRing K] (hm : couponArity S ≤ m)
    (X : CompressedExpansion S) (NT : NodeTables S) (hNT : ∀ ws addr l row, (NT.listOneNode ws addr l row).LayersLE m)
    (T : ReplayTable K) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
    (capOf : MacroState → ℕ → CExpr S) (p : MacroState) (hcap : ∀ w, (capOf p w).LayersLE m) :
    (compressReplayC X NT T progOf addrOf raOf capOf p).LayersLE m := by
  unfold compressReplayC
  refine layersLE_closeNodes _ _ (layersLE_eliminate _ _ _ _ ?_)
  intro z hz
  unfold drawingNodes at hz
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hz
  exact layersLE_nodeExprReadsC hm X NT hNT T progOf addrOf raOf capOf p hcap v

end Layers

end SymPlGH.Record.Direct
