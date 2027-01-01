module

public import SymPlGH.Even.Direct.RecordTextVariables
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.RowsExpr

/-!
# The record on the variables of the text is one term

Lemma 14.34 (every occurrence `f` of a completed local
map of kind F carries a variable `g_f`; gates, host passages, transports and junctions carry the
list 1. The list of a reference edge is the ordered product of the lists of the occurrences below
it; for `z = (x, g)` the record `F(z)` is the reading with the reader of every start at `x_τ` and the
slot reading of every occurrence `f` at `g_f`), Lemmas 14.24 and 14.34 (a
natural leaf carries only the identity list), Lemma 13.27.

The expansion of a compressed expression (`CExpr.expandVars`) is read on its selected labels: the
list of every occurrence and the slot of every reader. The coupons of the expanded words (the
tables of list `1`, the genuine cups and caps of words) are natural, and carry readers only in the
reader layers after their occurrences and genuine cups and caps (`CompressedExpansion.ForcedLists`,
`ForcedR`); every consistent top label of such an expansion is `1` (`forcedR_topLabel`). When they
carry no reader at all (`CompressedExpansion.StrictLists`):

* a consistent labelling of the expansion is determined by its selected labels
  (`consistentNode_unique`): every other label is `1` or a product of lists below it;
* every selected label of any labelling decodes to a value of the text
  (`selected_labelDecodes`);
* the record on the variables of the text (`compressedRecord`) is the text's `F(z)`
  (`textRecord`: the record with the selected labels fixed and all other labels summed) at the
  decoded assignment, and zero on tuples that decode to no assignment
  (`compressedRecord_eq_textRecord`);
* `F(z)` is the single term of the record at the consistent labelling extending `z`, and zero when
  there is none (`textRecord_eq_recordOf`, `textRecord_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- Casting the source does not change whether an expression is a read. -/
theorem isReads_castSource {u u' v : List (Fin n)} (h : u = u') (e : SymPlGH.Record.Direct.OExpr S u v) :
    Expr.IsReads (SymPlGH.Record.Direct.castSource h e) ↔ Expr.IsReads e := by
  subst h; rfl

/-- **A layer of readers is a reader layer.** -/
theorem isReads_readsOn : ∀ ls : List (Fin n), Expr.IsReads (SymPlGH.Record.Direct.readsOn (S := S) ls)
  | [] => rfl
  | _ :: w => (isReads_castSource _ _).mpr ⟨trivial, isReads_readsOn w⟩

/-- **A read layer**: a tensor product of readers and identities, some letters of a word read and the others passing
unread (the readers of the far and dual words of a word subdivision beside its inner port, Lemma 14.37). -/
def Expr.IsReadLayer : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => False
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp _ _ => False
  | _, _, .tensor f g => Expr.IsReadLayer f ∧ Expr.IsReadLayer g

/-- A reader layer is a read layer. -/
theorem isReadLayer_of_isReads : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IsReads e → Expr.IsReadLayer e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => ⟨isReadLayer_of_isReads f h.1, isReadLayer_of_isReads g h.2⟩

/-- A read selection is a read layer. -/
theorem isReadLayer_readsOn (ls : List (Fin n)) :
    Expr.IsReadLayer (SymPlGH.Record.Direct.readsOn (S := S) ls) :=
  isReadLayer_of_isReads _ (isReads_readsOn ls)

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **Expressions whose labels are forced** (Lemmas 14.24 and 14.34): every coupon is natural and
there is no reader. -/
def Forced : ∀ {u v : List (Fin R.letters)}, OExpr R.signature u v → Prop
  | _, _, .coupon k => R.NaturalCoupon laws k
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => Forced f ∧ Forced g
  | _, _, .tensor f g => Forced f ∧ Forced g

/-- **Expressions forced up to the reader layers of their occurrences** (Lemmas 14.24, 14.34 and 14.37):
every coupon is natural, and the readers occur only in a read layer (readers beside identities) directly after a
forced expression (a genuine cup, a coupon that does not carry positions or the gate of a word subdivision, read at
its output) or directly before one (a genuine cap read at its input). -/
def ForcedR : ∀ {u v : List (Fin R.letters)}, OExpr R.signature u v → Prop
  | _, _, .coupon k => R.NaturalCoupon laws k
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => (ForcedR f ∧ ForcedR g) ∨ (Forced R laws f ∧ Expr.IsReadLayer g) ∨
      (Expr.IsReadLayer f ∧ Forced R laws g)
  | _, _, .tensor f g => ForcedR f ∧ ForcedR g

/-- **The lists of the folds are forced up to reader layers** (Lemma 14.34: gates, host passages, transports
and junctions carry the list `1`; Lemma 14.34: a genuine cup is read at its output): the expansions
of the table coupons and of the genuine cups and caps of words have only natural coupons, and readers only in
reader layers after forced expressions. -/
structure CompressedExpansion.ForcedLists (X : CompressedExpansion R.signature) : Prop where
  table : ∀ l u v e, X.table l u v = some e → ForcedR R laws e
  cup : ∀ w e, X.cup w = some e → ForcedR R laws e
  cap : ∀ w e, X.cap w = some e → ForcedR R laws e

/-- **The lists of the folds are forced with no reader** (Lemma 14.34). Then the consistent labelling of an
expansion is determined by its selected labels (`consistentNode_unique`). -/
structure CompressedExpansion.StrictLists (X : CompressedExpansion R.signature) : Prop where
  table : ∀ l u v e, X.table l u v = some e → Forced R laws e
  cup : ∀ w e, X.cup w = some e → Forced R laws e
  cap : ∀ w e, X.cap w = some e → Forced R laws e

variable {R laws}

/-- A forced expression is forced with readers. -/
theorem forcedR_of_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Forced R laws e → ForcedR R laws e
  | _, _, .coupon _, h => h
  | _, _, .id _, h => h
  | _, _, .read _, h => h
  | _, _, .comp f g, h => Or.inl ⟨forcedR_of_forced f h.1, forcedR_of_forced g h.2⟩
  | _, _, .tensor f g, h => ⟨forcedR_of_forced f h.1, forcedR_of_forced g h.2⟩

/-- **On forced expressions every consistent top label is `1`.** -/
theorem forced_topLabel : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Forced R laws e → ∀ ℓ : Expr.Labels R.Perms R.readerCount e,
      R.ConsistentNode laws e ℓ → R.topLabel e ℓ = 1
  | _, _, .coupon _, hF, _, h => h hF
  | _, _, .id _, _, _, h => h
  | _, _, .read _, hF, _, _ => hF.elim
  | _, _, .comp f g, hF, ℓ, h => by
      change ℓ.1 = 1
      rw [h.2.2, forced_topLabel f hF.1 _ h.1, forced_topLabel g hF.2 _ h.2.1, mul_one]
  | _, _, .tensor f g, hF, ℓ, h => by
      change ℓ.1 = 1
      rw [h.2.2, forced_topLabel f hF.1 _ h.1, forced_topLabel g hF.2 _ h.2.1, mul_one]

/-- **On a read layer every consistent top label is `1`.** -/
theorem isReadLayer_topLabel : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Expr.IsReadLayer e → ∀ ℓ : Expr.Labels R.Perms R.readerCount e,
      R.ConsistentNode laws e ℓ → R.topLabel e ℓ = 1
  | _, _, .coupon _, hR, _, _ => hR.elim
  | _, _, .id _, _, _, h => h
  | _, _, .read _, _, _, h => h
  | _, _, .comp _ _, hR, _, _ => hR.elim
  | _, _, .tensor f g, hR, ℓ, h => by
      change ℓ.1 = 1
      rw [h.2.2, isReadLayer_topLabel f hR.1 _ h.1, isReadLayer_topLabel g hR.2 _ h.2.1, mul_one]

/-- **On expressions forced up to reader layers every consistent top label is `1`.** -/
theorem forcedR_topLabel : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    ForcedR R laws e → ∀ ℓ : Expr.Labels R.Perms R.readerCount e,
      R.ConsistentNode laws e ℓ → R.topLabel e ℓ = 1
  | _, _, .coupon _, hF, _, h => h hF
  | _, _, .id _, _, _, h => h
  | _, _, .read _, hF, _, _ => hF.elim
  | _, _, .comp f g, hF, ℓ, h => by
      change ℓ.1 = 1
      rcases hF with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · rw [h.2.2, forcedR_topLabel f hf _ h.1, forcedR_topLabel g hg _ h.2.1, mul_one]
      · rw [h.2.2, forced_topLabel f hf _ h.1, isReadLayer_topLabel g hg _ h.2.1, mul_one]
      · rw [h.2.2, isReadLayer_topLabel f hf _ h.1, forced_topLabel g hg _ h.2.1, mul_one]
  | _, _, .tensor f g, hF, ℓ, h => by
      change ℓ.1 = 1
      rw [h.2.2, forcedR_topLabel f hF.1 _ h.1, forcedR_topLabel g hF.2 _ h.2.1, mul_one]

/-- A forced expression has at most one consistent labelling. -/
theorem forced_unique : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Forced R laws e → ∀ ℓ ℓ' : Expr.Labels R.Perms R.readerCount e,
      R.ConsistentNode laws e ℓ → R.ConsistentNode laws e ℓ' → ℓ = ℓ'
  | _, _, .coupon _, hF, _, _, h, h' => (h hF).trans (h' hF).symm
  | _, _, .id _, _, _, _, h, h' => h.trans h'.symm
  | _, _, .read _, hF, _, _, _, _ => hF.elim
  | _, _, .comp f g, hF, ℓ, ℓ', h, h' => by
      obtain ⟨hf, hg, hk⟩ := h
      obtain ⟨hf', hg', hk'⟩ := h'
      have ef := forced_unique f hF.1 ℓ.2.1 ℓ'.2.1 hf hf'
      have eg := forced_unique g hF.2 ℓ.2.2 ℓ'.2.2 hg hg'
      change (ℓ.1, ℓ.2.1, ℓ.2.2) = (ℓ'.1, ℓ'.2.1, ℓ'.2.2)
      rw [hk, hk', ef, eg]
  | _, _, .tensor f g, hF, ℓ, ℓ', h, h' => by
      obtain ⟨hf, hg, hk⟩ := h
      obtain ⟨hf', hg', hk'⟩ := h'
      have ef := forced_unique f hF.1 ℓ.2.1 ℓ'.2.1 hf hf'
      have eg := forced_unique g hF.2 ℓ.2.2 ℓ'.2.2 hg hg'
      change (ℓ.1, ℓ.2.1, ℓ.2.2) = (ℓ'.1, ℓ'.2.1, ℓ'.2.2)
      rw [hk, hk', ef, eg]

section Lists

variable {α : Type}

/-- Reading at `p + 1` after a head and a left part gives the left entry. -/
theorem getElem?_cons_append_left (a : α) (A B : List α) {p : ℕ} (hp : p < A.length) :
    (a :: (A ++ B))[p + 1]? = A[p]? := by
  rw [List.getElem?_cons_succ, List.getElem?_append_left hp]

/-- Reading past a head and a left part gives the right entry. -/
theorem getElem?_cons_append_right (a : α) (A B : List α) (p : ℕ) :
    (a :: (A ++ B))[p + (1 + A.length)]? = B[p]? := by
  rw [show p + (1 + A.length) = (p + A.length) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega)]
  congr 1
  omega
/-- An index with an entry is below the length. -/
theorem lt_of_getElem?_eq_some {A : List α} {p : ℕ} {t : α} (h : A[p]? = some t) : p < A.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h


end Lists

/-- The marginal of the record on tuples, as a sum over the labels: for an expression over any signature, labelled in
any finite group with any reader counts (at the lifts of the letters, the labels of the typed datum and the reader
counts of the typed letters). -/
theorem marginal_tupleRecord {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] {readers : Fin n → ℕ} {d : ℕ}
    (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (e : OExpr S [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (Expr.arity e)) (F : Expr.Labels G readers e → L.K) (y : Fin m → Fin d) :
    marginal sel (Expr.tupleRecord code F) y =
      ∑ ℓ, if Expr.codeTuple code hr e ℓ ∘ sel = y then F ℓ else 0 := by
  classical
  have inj : Function.Injective (Expr.codeTuple code hr e) := by
    intro ℓ ℓ' h
    have h' := congrArg List.ofFn h
    rw [Expr.ofFn_codeTuple, Expr.ofFn_codeTuple] at h'
    have hl := Expr.decode_encode code hr e ℓ []
    rw [List.append_nil, h', ← List.append_nil (Expr.encode code hr e ℓ'), Expr.decode_encode] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.1.symm
  have value : ∀ ℓ, Expr.tupleRecord code F (Expr.codeTuple code hr e ℓ) = F ℓ := by
    intro ℓ
    simp only [Expr.tupleRecord, Expr.ofFn_codeTuple]
    have := Expr.decode_encode code hr e ℓ []
    rw [List.append_nil] at this
    rw [this]
  have zero : ∀ t, t ∉ Set.range (Expr.codeTuple code hr e) → Expr.tupleRecord code F t = 0 := by
    intro t ht
    unfold Expr.tupleRecord
    split
    · rename_i ℓ hd
      exfalso
      apply ht
      refine ⟨ℓ, ?_⟩
      apply List.ofFn_injective
      rw [Expr.ofFn_codeTuple]
      have := Expr.eq_encode_of_decode code hr e (List.ofFn t) ℓ [] hd
      rw [List.append_nil] at this
      rw [this]
    · rfl
  unfold marginal
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Expr.codeTuple code hr e)))
    (fun t _ ht => by
      rw [zero t (fun ⟨z, hz⟩ => ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩))]
      simp)]
  rw [Finset.sum_image (fun z _ z' _ h => inj h)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [value]

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
variable (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- A layer of readers carries the list `1` on consistent labels. -/
theorem readsOn_topLabel : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    R.ConsistentNode laws (readsOn ls) ℓ → R.topLabel (readsOn ls) ℓ = 1
  | [], _, h => h
  | a :: w, ℓ, h => by
      have h' : R.ConsistentNode laws
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read a)
            (readsOn (S := R.signature) w)) ℓ := h
      obtain ⟨h1, h2, h3⟩ := h'
      change ℓ.1 = 1
      rw [h3, readsOn_topLabel w ℓ.2.2 h2]
      change ℓ.2.1.1 * 1 = 1
      rw [h1, mul_one]

/-- The code of the labels of a layer of readers. -/
theorem encode_readsOn_cons (a : Fin R.letters) (w : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) (a :: w))) :
    Expr.encode code hr (readsOn (a :: w)) ℓ = code ℓ.1 :: (code ℓ.2.1.1 :: Expr.readerLetter hr ℓ.2.1.2 ::
      Expr.encode code hr (readsOn w) ℓ.2.2) := rfl

/-! ## The selected labels decode to values of the text -/

/-! ## The record on the variables of the text -/

variable {X ws}

/-- **A labelling of the expansion extends an assignment of the text**: its selected labels are the
labels of the assignment. -/
def ExtendsText {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (z : TextAssignment R c) : Prop :=
  Expr.codeTuple code hr e ℓ ∘ CExpr.selectOf X ws h =
    textEncode R code hr c z ∘ Fin.cast (CExpr.length_varKinds X ws c h).symm

variable (R laws) in
open Classical in
/-- **The record of the text at an assignment** (Lemma 14.34, `F(z)`): the record of the expansion
with the list of every occurrence and the slot of every reader fixed by `z`, and every other label
summed (the identity `∑_g π_g^* π_g = I` on every other edge, `∑_i Θ_i = I` at every other piece). -/
def textRecord {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (z : TextAssignment R c) : L.K :=
  ∑ ℓ, if ExtendsText code hr h ℓ z then R.recordOf laws e ℓ else 0

end SymPlGH.Record.Direct
