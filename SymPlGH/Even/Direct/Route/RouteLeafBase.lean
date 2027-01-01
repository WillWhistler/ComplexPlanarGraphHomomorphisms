module

public import SymPlGH.Even.Direct.Route.RouteLeafPrograms
public import SymPlGH.Even.Direct.RecordSelectLayers
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.TransportRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalExpr
public import SymPlGH.Evaluation.Odd.Record.RowsLineSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOccLifted

/-!
# The leaves of the evaluator of the typed datum other than the identities

For Lemma 14.37: for every node of kind F the value of its local multilinear map is `0` or `c v'`, with the
coefficients among the generators of the ledger.

The leaves of the evaluator of a datum are its coupons carrying positions, its readers, its identities and its
occurrences read at their output by a layer of readers (`Expr.IsLeaf`). The identities are read letter by letter
(`EvenProg.leafWithId`); every other leaf is an entry chosen to represent its row (`routeLeafBase`), which exists where
the row is in the lines and the ledger pays its coefficient.

The coefficients are finitely many. A row sees its expression only through its value at the unit (`trueRow`;
`fullRowOf_congr_unit`). A layer of readers of any shape has its input word as its output word (`isReads_words`), the
label `1` at its root (`topLabel_reads`) and, at consistent labels, the transported readers at the slots of its output
as its term (`termOf_reads`). So an occurrence read at its output has the value at the unit of the occurrence read by
the layer of the readers of its output word at the same slots (`unitOf_occRead_canon`), and every row of a leaf other
than an identity is a row of a coupon, of a reader or of an occurrence read by the layer of its output word
(`row_mem_leafRows`), finitely many rows (`leafRows`, `leafRows_finite`). Their coefficients against the representatives
(`leafScales`) are finitely many and nonzero (`leafScales_finite`). On every ledger paying them the chosen entries
represent the rows of the leaves (`routeLeafBase_rep`), and the leaves with the identities represent theirs
(`routeLeaf_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Layers of readers of any shape -/

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A layer of readers has its input word as its output word.** -/
theorem isReads_words : ∀ {u v : List (Fin R.letters)} (g : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.IsReads g → u = v
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => by rw [isReads_words f h.1, isReads_words g h.2]

variable (laws : R.Laws)

/-- **At consistent labels a layer of readers has the label `1` at its root.** -/
theorem topLabel_reads : ∀ {u v : List (Fin R.letters)} (g : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.IsReads g →
    ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount g, R.ConsistentNode laws g ℓ →
      R.topLabel g ℓ = 1
  | _, _, .coupon _, h, _, _ => h.elim
  | _, _, .id _, _, _, hc => hc
  | _, _, .read _, _, _, hc => hc
  | _, _, .comp _ _, h, _, _ => h.elim
  | _, _, .tensor f g, h, ℓ, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, topLabel_reads f h.1 ℓ.2.1 hc.1, topLabel_reads g h.2 ℓ.2.2 hc.2.1, mul_one]

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **The term of a layer of readers at consistent labels is the transported readers at the slots of its output**
(`RecordDatum.oreadsAt`), on any input of its input word. -/
theorem termOf_reads : ∀ {u v : List (Fin R.letters)} (g : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.IsReads g →
    ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount g, R.ConsistentNode laws g ℓ →
      ∀ sm : SelWord R, sm.letters = u →
        HEq (R.termOf laws g ℓ) (RecordDatum.oreadsAt laws u (R.posOf (outSel couponOut g ℓ sm)))
  | _, _, .coupon _, h, _, _, _, _ => h.elim
  | _, _, .comp _ _, h, _, _, _, _ => h.elim
  | _, _, .id w, h, g, hc, _, _ => by
      have hw : w = [] := h
      subst hw
      refine heq_of_eq ?_
      rw [RecordDatum.termOf_id_of laws [] g hc, RecordDatum.oreadsAt_nil]
  | _, _, .read a, _, ℓ, hc, _, _ => by
      refine heq_of_eq ?_
      rw [termOf_read_of a ℓ hc]
      refine RecordDatum.oreadsAt_congr laws [a] fun k hk => ?_
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      rfl
  | _, _, .tensor (u := u₁) (v := v₁) (u' := u₂) (v' := v₂) f g, h, ℓ, hc, sm, hm => by
      have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (sm.take u₁.length)).letters = u₁ := by
        rw [SelWord.letters_move, SelWord.letters_take, hm, List.take_left' rfl]
      have e₂ : SelWord.letters (sm.drop u₁.length) = u₂ := by
        rw [SelWord.letters_drop, hm, List.drop_left' rfl]
      have IHf := termOf_reads f h.1 ℓ.2.1 hc.1 _ e₁
      have IHg := termOf_reads g h.2 ℓ.2.2 hc.2.1 _ e₂
      have h₁ := isReads_words f h.1
      have h₂ := isReads_words g h.2
      subst h₁ h₂
      replace IHf := eq_of_heq IHf
      replace IHg := eq_of_heq IHg
      refine heq_of_eq ?_
      rw [RecordDatum.termOf_tensor_of laws f g ℓ hc, IHf, IHg, ← RecordDatum.oreadsAt_append,
        posOf_outSel_tensor couponLetters f g ℓ sm hm]

/-- The slots of the labels of a layer of readers built from a selected word are the positions of the word. -/
theorem readsPos_readsLabelsOf : ∀ (ls : List (Fin R.letters)) (s : SelWord R) (hs : SelWord.letters s = ls),
    R.Agree ls (readsPos ls (RecordDatum.readsLabelsOf ls s hs)) (R.posOf s)
  | [], _, _ => fun _ hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, [], hs => absurd hs (by simp [SelWord.letters])
  | a :: ls, t :: s, hs => by
      have hs' : t.1 :: SelWord.letters s = a :: ls := hs
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
          exact readsPos_readsLabelsOf ls s (List.cons.inj hs').2 k (by simpa using hk)

include couponLetters in
/-- **An occurrence read at its output by a layer of any shape has the value at the unit of the occurrence read by the
layer of the readers of its output word**, at the labels with the same slots (`readsLabelsOf` of the output of the
layer), at consistent labels. -/
theorem unitOf_occRead_canon (k : Fin R.signature.coupons)
    (g : SymPlGH.Evaluation.Odd.Record.Expr R.signature (R.signature.output k) (R.signature.output k))
    (hg : SymPlGH.Evaluation.Odd.Record.Expr.IsReads g)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g))
    (hc : R.ConsistentNode laws
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) ℓ)
    (sm : SelWord R) (hm : sm.letters = R.signature.output k) :
    R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) ℓ =
      R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
        (readsOn (S := R.signature) (R.signature.output k)))
        (show SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
            (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
              (readsOn (S := R.signature) (R.signature.output k))) from
          (ℓ.1, (ℓ.2.1, RecordDatum.readsLabelsOf (R.signature.output k) (outSel couponOut g ℓ.2.2 sm)
            (letters_outSel couponLetters g ℓ.2.2 sm hm)))) := by
  have hs := letters_outSel couponLetters g ℓ.2.2 sm hm
  have hcr := RecordDatum.consistent_readsLabelsOf laws (R.signature.output k) (outSel couponOut g ℓ.2.2 sm) hs
  have htop : ℓ.1 = R.topLabel (readsOn (S := R.signature) (R.signature.output k))
      (RecordDatum.readsLabelsOf (R.signature.output k) (outSel couponOut g ℓ.2.2 sm) hs) *
        R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k) ℓ.2.1 := by
    rw [hc.2.2, topLabel_reads laws g hg ℓ.2.2 hc.2.1, readsOn_topLabel _ _ hcr]
  have hc' : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)
      (readsOn (S := R.signature) (R.signature.output k)))
      (show SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
          (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
            (readsOn (S := R.signature) (R.signature.output k))) from
        (ℓ.1, (ℓ.2.1, RecordDatum.readsLabelsOf (R.signature.output k) (outSel couponOut g ℓ.2.2 sm) hs))) :=
    ⟨hc.1, hcr, htop⟩
  rw [R.unitOf_comp laws _ _ ℓ hc, R.unitOf_comp laws _ _ _ hc']
  congr 1
  change atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) =
    atUnit (R.regAlgebra laws) (R.termOf laws (readsOn (S := R.signature) (R.signature.output k)) _)
  rw [eq_of_heq (termOf_reads laws couponLetters g hg ℓ.2.2 hc.2.1 sm hm),
    RecordDatum.termOf_readsOn_of laws _ _ hcr, RecordDatum.atUnit_oreadsAt, RecordDatum.atUnit_oreadsAt]
  exact RecordDatum.selAt_congr laws _ (fun j hj => (readsPos_readsLabelsOf _ _ hs j hj).symm)

end Reads

/-! ## The rows of the leaves -/

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) (hsize : ∀ b, 0 < M.size b)

/-- **A row sees its expression only through its value at the unit.** -/
theorem fullRowOf_congr_unit {u v : List (Fin R.letters)} (e e' : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e)
    (ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e')
    (he : R.unitOf laws e ℓ = R.unitOf laws e' ℓ') (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e' ℓ' h su sv eu ev c := by
  funext q
  unfold WordLines.fullRowOf WordLines.trueRow
  rw [he]

/-- **The rows of the coupons, the readers and the occurrences read by the layers of their output words** at every
label, twist, pair of selected words on their words and column. -/
def leafRows : Set M.FullRow :=
  (⋃ (k : Fin R.signature.coupons)
      (g : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)) (h : R.Perms)
      (su : {su : SelWord R // su.letters = R.signature.input k})
      (sv : {sv : SelWord R // sv.letters = R.signature.output k}) (c : Fin M.blocks),
      {W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h su.1 sv.1 su.2 sv.2 c}) ∪
  (⋃ (a : Fin R.letters)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
        (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R.signature) a)) (h : R.Perms)
      (su : {su : SelWord R // su.letters = [a]}) (sv : {sv : SelWord R // sv.letters = [a]}) (c : Fin M.blocks),
      {W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ h su.1 sv.1 su.2 sv.2 c}) ∪
  (⋃ (k : Fin R.signature.coupons)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
        (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
          (readsOn (S := R.signature) (R.signature.output k)))) (h : R.Perms)
      (su : {su : SelWord R // su.letters = R.signature.input k})
      (sv : {sv : SelWord R // sv.letters = R.signature.output k}) (c : Fin M.blocks),
      {W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
        (readsOn (S := R.signature) (R.signature.output k))) ℓ h su.1 sv.1 su.2 sv.2 c})

/-- **The rows of the coupons, the readers and the occurrences read by the layers of their output words are finitely
many.** -/
theorem leafRows_finite : (leafRows W hsize).Finite := by
  unfold leafRows
  refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_
  · refine Set.finite_iUnion fun k => ?_
    have := selections_finite (readers := R.readerCount) (R.signature.input k)
    have := selections_finite (readers := R.readerCount) (R.signature.output k)
    repeat' (apply Set.finite_iUnion; intro)
    exact Set.finite_singleton _
  · refine Set.finite_iUnion fun a => ?_
    have := selections_finite (readers := R.readerCount) [a]
    repeat' (apply Set.finite_iUnion; intro)
    exact Set.finite_singleton _
  · refine Set.finite_iUnion fun k => ?_
    have := selections_finite (readers := R.readerCount) (R.signature.input k)
    have := selections_finite (readers := R.readerCount) (R.signature.output k)
    repeat' (apply Set.finite_iUnion; intro)
    exact Set.finite_singleton _

/-- **The coefficients of the rows of the leaves** against the representatives `rep`: the nonzero `c` with a row of
`leafRows` equal to `c` times a representative. These are the scalars the ledger pays for the leaves of the typed datum
other than the identities. -/
def leafScales {m : ℕ} (rep : Fin m → M.FullRow) : Set L.K :=
  {c | c ≠ 0 ∧ ∃ x ∈ leafRows W hsize, ∃ r, x = c • rep r}

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **The row of a leaf other than an identity is a row of `leafRows`**, at consistent labels: a coupon and a reader
directly, an occurrence read at its output by a layer of any shape as the occurrence read by the layer of its output
word at the same slots (`unitOf_occRead_canon`). -/
theorem row_mem_leafRows : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks), EvenProg.isIdExpr e = false →
    e.IsLeaf carries → R.ConsistentNode laws e ℓ → W.fullRowOf hsize e ℓ h su sv eu ev c ∈ leafRows W hsize
  | _, _, .coupon k, g, h, su, sv, eu, ev, c, _, _, _ => by
      refine Or.inl (Or.inl ?_)
      simp only [Set.mem_iUnion]
      exact ⟨k, g, h, ⟨su, eu⟩, ⟨sv, ev⟩, c, rfl⟩
  | _, _, .read a, ℓ, h, su, sv, eu, ev, c, _, _, _ => by
      refine Or.inl (Or.inr ?_)
      simp only [Set.mem_iUnion]
      exact ⟨a, ℓ, h, ⟨su, eu⟩, ⟨sv, ev⟩, c, rfl⟩
  | _, _, .id _, _, _, _, _, _, _, _, hid, _, _ => absurd hid (by simp [EvenProg.isIdExpr])
  | _, _, .tensor _ _, _, _, _, _, _, _, _, _, hl, _ => hl.elim
  | _, _, .comp f g, ℓ, h, su, sv, eu, ev, c, _, hl, hc => by
      obtain ⟨ho, hr⟩ := hl
      cases f with
      | coupon k =>
          have hw := isReads_words g hr
          subst hw
          have hm := couponLetters k ℓ.2.1 (SelWord.move h su) (by rw [SelWord.letters_move, eu])
          rw [fullRowOf_congr_unit W hsize _ _ ℓ _ (unitOf_occRead_canon laws couponLetters k g hr ℓ hc _ hm)]
          refine Or.inr ?_
          simp only [Set.mem_iUnion]
          exact ⟨k, _, h, ⟨su, eu⟩, ⟨sv, ev⟩, c, rfl⟩
      | id _ => simp [SymPlGH.Evaluation.Odd.Record.Expr.occHead] at ho
      | read _ => simp [SymPlGH.Evaluation.Odd.Record.Expr.occHead] at ho
      | comp _ _ => simp [SymPlGH.Evaluation.Odd.Record.Expr.occHead] at ho
      | tensor _ _ => simp [SymPlGH.Evaluation.Odd.Record.Expr.occHead] at ho

end Rows

/-! ## The chosen entries of the leaves -/

section Base

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (W : WordLines M) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

open Classical in
/-- **The entry of a leaf other than an identity** (Lemma 14.37): where the input selected word is on the input word
and the output selection on the output word, an entry representing the row of the leaf at its output selection, if
there is one. -/
def routeLeafBase : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e → R.Perms → SelWord R → Fin M.blocks →
      Tb.Entry :=
  fun {u v} e ℓ h su c =>
    if eu : su.letters = u then
      if ev : (outSel couponOut e ℓ (SelWord.move h su)).letters = v then
        if hx : ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOf hsize e ℓ h su _ eu ev c) then hx.choose else none
      else none
    else none

variable {carries : Fin R.signature.coupons → Bool}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))

/-- A leaf keeps the selected parts at its nodes. -/
theorem selNodes_of_isLeaf : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    e.IsLeaf carries → SymPlGH.Evaluation.Odd.Record.Expr.SelNodes carries e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => Or.inl h
  | _, _, .tensor _ _, h => h.elim

include couponLetters couponSel hbankT in
/-- **On every ledger paying the coefficients of the leaves the chosen entries represent the rows of the leaves**
other than the identities (the hypothesis `hbase` of `EvenProg.leafWithId_rep`): the row is in the lines and its
coefficient is a value of the ledger. -/
theorem routeLeafBase_rep (hpay : ∀ c ∈ leafScales W hsize Tb.rep, ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c) :
    ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      EvenProg.isIdExpr e = false → e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (routeLeafBase Tb W couponOut e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c) := by
  intro u v e ℓ h su sv eu ev c hid hl hc hline hsv
  subst hsv
  have hks := keepsSel_of_selNodesL couponLetters couponSel e (selNodes_of_isLeaf e hl) hline
  have hin := hbankT e ℓ h su _ eu ev c hc hks hline rfl
  have hex : ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOf hsize e ℓ h su _ eu ev c) :=
    EvenProg.exists_represents_of_inLines Tb hin fun c' r hc' e' =>
      hpay c' ⟨hc', _, row_mem_leafRows W hsize couponLetters e ℓ h su _ eu ev c hid hl hc, r, e'⟩
  have e₀ : routeLeafBase Tb W couponOut e ℓ h su c = hex.choose := by
    simp only [routeLeafBase, eu, ev, hex, ↓reduceDIte]
  rw [e₀]
  exact hex.choose_spec

include couponLetters couponSel hbankT in
/-- **The leaves with the identities represent their rows at line expressions** on every ledger paying the
coefficients of the leaves (`EvenProg.leafWithId_rep` with `routeLeafBase`): the leaf hypothesis of the evaluator of
the typed datum at its output word. -/
theorem routeLeaf_rep (letR : R.Perms → (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin M.blocks → Tb.Entry)
    (nilR : R.Perms → Fin M.blocks → Tb.Entry)
    (hlet : ∀ (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks), M.isLine x.1 →
      Tb.Represents (letR h x c) (W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) (1 : R.Perms) h
        [x] (SelWord.move h [x]) rfl (SelWord.letters_move h [x]) c))
    (hnil : ∀ (h : R.Perms) (c : Fin M.blocks), Tb.Represents (nilR h c)
      (W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.id []) (1 : R.Perms) h [] [] rfl rfl c))
    (hpay : ∀ c ∈ leafScales W hsize Tb.rep, ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c) :
    ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (EvenProg.leafWithId Tb letR nilR (routeLeafBase Tb W couponOut) e ℓ h su c)
        (W.fullRowOf hsize e ℓ h su sv eu ev c) :=
  EvenProg.leafWithId_rep Tb W letR nilR (routeLeafBase Tb W couponOut) hbankT hlet hnil
    (routeLeafBase_rep Tb W couponOut couponLetters couponSel hbankT hpay)

end Base

end SymPlGH.Record.Direct
