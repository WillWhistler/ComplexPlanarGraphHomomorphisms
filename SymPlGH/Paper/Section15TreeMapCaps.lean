module

public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Evaluation.Odd.Record.LetterCapInput
public import SymPlGH.Evaluation.Odd.Record.BendingTokens
public import SymPlGH.Evaluation.Odd.Record.BendingShape
public import SymPlGH.Evaluation.Odd.Record.CompileTokens
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Even.Direct.Compile.CompileDatum
public import SymPlGH.Even.Direct.Compile.CompileCupNatural
public import SymPlGH.Evaluation.Odd.Record.LegsX.CapReplaceRecord
public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepRule

/-!
# The caps of the string of a tree map (Section 15, Theorem 15.20)

Theorem 15.20 prints the zero test and the scalar of a tree map `u` from the tree of `u` with its tensors and labels.
The printers of the form of one entry read a closed expression: the tree map followed by a system of caps on its
word. When the duality of the letters is an involution, a word that carries a system of letter caps carries a canonical
one, read off the word alone by a reduced stack: reading the letters from the left, a letter whose dual is on the
top of the stack closes a cap with it, and is pushed otherwise.

* `capPush`, `capRun`: the reduced stack;
* `capRun_eq_nil_of_capsUse`: the stack of a word with a system of letter caps ends empty;
* `scanCaps`: the canonical system of letter caps of such a word, `scanCaps_capsUse`: it is made of letter caps;
* `scanTokN`, `tokens_scanCaps`: its token word, a function of the codes of the word;
* `oneLabels`, `encode_oneLabels`: the labels one of an expression without readers, coded as a constant word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)

section Stack

variable {α : Type} [DecidableEq α] (dual : α → α)

/-- **One step of the reduced stack** (top first): a letter whose dual is on top closes a cap with it. -/
def capPush : List α → α → List α
  | s :: st, b => if s = dual b then st else b :: s :: st
  | [], b => [b]

/-- **The reduced stack after a word.** -/
def capRun (st : List α) (w : List α) : List α := w.foldl (capPush dual) st

/-- A stack is reduced: no letter sits on its dual's dual position. -/
def StackReduced : List α → Prop
  | s :: t :: st => t ≠ dual s ∧ StackReduced (t :: st)
  | _ => True

variable {dual}

theorem stackReduced_tail : ∀ {s : α} {st : List α}, StackReduced dual (s :: st) → StackReduced dual st
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem stackReduced_capPush : ∀ {st : List α} (b : α), StackReduced dual st → StackReduced dual (capPush dual st b)
  | [], _, _ => trivial
  | s :: st, b, h => by
    by_cases hs : s = dual b
    · simp only [capPush, if_pos hs]
      exact stackReduced_tail h
    · simp only [capPush, if_neg hs]
      exact ⟨hs, h⟩

theorem stackReduced_capRun : ∀ (w : List α) {st : List α}, StackReduced dual st →
    StackReduced dual (capRun dual st w)
  | [], _, h => h
  | b :: w, _, h => stackReduced_capRun w (stackReduced_capPush b h)

/-- **An adjacent cap leaves a reduced stack unchanged**, the duality being an involution. -/
theorem capPush_capPush_dual (hdd : ∀ a, dual (dual a) = a) (a : α) :
    ∀ {st : List α}, StackReduced dual st → capPush dual (capPush dual st (dual a)) a = st
  | [], _ => by simp [capPush]
  | [s], _ => by
    by_cases hs : s = dual (dual a)
    · have hs' : s = a := by rw [hs, hdd]
      subst hs'
      simp only [capPush, if_pos hs]
    · simp only [capPush, if_neg hs]
      simp
  | s :: t :: st, h => by
    by_cases hs : s = dual (dual a)
    · have hs' : s = a := by rw [hs, hdd]
      subst hs'
      have ht : ¬ t = dual s := h.1
      simp only [capPush, if_pos hs, if_neg ht]
    · simp only [capPush, if_neg hs]
      simp

theorem capRun_append (st l r : List α) : capRun dual st (l ++ r) = capRun dual (capRun dual st l) r := by
  simp [capRun, List.foldl_append]

/-- **Deleting an adjacent cap does not change the reduced stack.** -/
theorem capRun_cancel (hdd : ∀ a, dual (dual a) = a) (a : α) (l r : List α) :
    capRun dual [] (l ++ [dual a, a] ++ r) = capRun dual [] (l ++ r) := by
  rw [capRun_append, capRun_append, capRun_append]
  have h : capRun dual (capRun dual [] l) [dual a, a] = capRun dual [] l :=
    capPush_capPush_dual hdd a (stackReduced_capRun l (st := []) trivial)
  rw [h]

end Stack

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

open SymPlGH.Record.Direct

/-- **The stack of a word with a system of letter caps ends empty.** -/
theorem capRun_eq_nil_of_capsUse (hdd : ∀ a, R.dual (R.dual a) = a) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : R.CapsUse R.IsLetterCap c) : capRun R.dual [] w = [] := by
  induction hc with
  | done => rfl
  | @cap l r k hk rest hkl _ ih =>
    obtain ⟨a, hin, -⟩ := R.isLetterCap_cap k hkl
    rw [hin, capRun_cancel hdd a l r]
    simpa using ih

/-- The type of the rest after a cap is the word with the cap removed. -/
theorem scanCaps_pop_eq (st r : List (Fin R.letters)) (b : Fin R.letters) (s : Fin R.letters) (hs : s = R.dual b) :
    st.reverse ++ R.signature.input (datumCap R b) ++ r = (s :: st).reverse ++ b :: r := by
  rw [datumCap_input, hs]
  simp

/-- **The canonical letter caps of a word**, closed from the reduced stack `st` (top first) and the unread letters. -/
def scanCaps : ∀ (st rest : List (Fin R.letters)), capRun R.dual st rest = [] →
    Expr R.signature (st.reverse ++ rest) []
  | st, [], h => castExpr (u := []) (by simp only [capRun, List.foldl_nil] at h; simp [h]) rfl (Expr.id [])
  | [], b :: r, h => castExpr (by simp) rfl (scanCaps [b] r h)
  | s :: st, b :: r, h =>
    if hs : s = R.dual b then
      castExpr (scanCaps_pop_eq R st r b s hs) rfl
        (Expr.comp (Expr.tensor (Expr.tensor (Expr.id st.reverse)
          ((datumCap_output R b) ▸ Expr.coupon (datumCap R b) :
            Expr R.signature (R.signature.input (datumCap R b)) [])) (Expr.id r))
          (castExpr (by simp) rfl
            (scanCaps st r (by simpa [capRun, capPush, hs] using h))))
    else castExpr (by simp) rfl
      (scanCaps (b :: s :: st) r (by simpa [capRun, capPush, hs] using h))

variable {R}

theorem CapsUse.castDom {P : Fin R.signature.coupons → Prop} {w w' : List (Fin R.letters)} (h : w = w')
    {c : Expr R.signature w []} (hc : R.CapsUse P c) : R.CapsUse P (castExpr h rfl c) := by
  subst h
  exact hc

/-- **The canonical caps are letter caps** (and any property of the caps of the letters). -/
theorem scanCaps_capsUse (P : Fin R.signature.coupons → Prop) (hP : ∀ b, P (datumCap R b)) :
    ∀ (st rest : List (Fin R.letters)) (h : capRun R.dual st rest = []), R.CapsUse P (scanCaps R st rest h)
  | st, [], h => by
    unfold scanCaps
    exact CapsUse.castDom _ SymPlGH.Evaluation.Odd.Record.RecordDatum.CapsUse.done
  | [], b :: r, h => by
    unfold scanCaps
    exact CapsUse.castDom _ (scanCaps_capsUse P hP [b] r h)
  | s :: st, b :: r, h => by
    unfold scanCaps
    split_ifs with hs
    · exact CapsUse.castDom _ (SymPlGH.Evaluation.Odd.Record.RecordDatum.CapsUse.cap (l := st.reverse) (r := r) (datumCap R b) (datumCap_output R b) _ (hP b)
        (CapsUse.castDom _ (scanCaps_capsUse P hP st r _)))
    · exact CapsUse.castDom _ (scanCaps_capsUse P hP (b :: s :: st) r _)

theorem isLetterCap_datumCap (b : Fin R.letters) : R.IsLetterCap (datumCap R b) := by
  unfold SymPlGH.Evaluation.Odd.Record.RecordDatum.IsLetterCap datumCap
  simp

/-- **The input with the canonical caps has natural letter caps.** -/
theorem letterCapInput_scanCaps (laws : R.Laws) (st rest : List (Fin R.letters)) (h : capRun R.dual st rest = []) :
    R.CapsUse R.IsLetterCap (scanCaps R st rest h) ∧ R.CapsUse (R.NaturalCoupon laws) (scanCaps R st rest h) :=
  ⟨scanCaps_capsUse _ isLetterCap_datumCap st rest h,
    scanCaps_capsUse _ (fun b => naturalCoupon_datumCap laws b) st rest h⟩

/-! ### The token word of the canonical caps -/

/-- The dual of a letter code (`0` past the letters). -/
def dualN (R : RecordDatum L) (a : ℕ) : ℕ := if h : a < R.letters then (R.dual ⟨a, h⟩).val else 0

theorem dualN_val (b : Fin R.letters) : dualN R b.val = (R.dual b).val := by
  simp [dualN, b.2]

/-- **The token word of the canonical caps** from the codes of the stack and of the unread letters. -/
def scanTokN (dl : ℕ → ℕ) (B : ℕ) : List ℕ → List ℕ → List ExprToken
  | _, [] => [(1, [])]
  | [], b :: r => scanTokN dl B [b] r
  | s :: st, b :: r =>
    if s = dl b then
      [(1, st.reverse), (0, [B + b]), (4, []), (1, r), (4, [])] ++ scanTokN dl B st r ++ [(3, [])]
    else scanTokN dl B (b :: s :: st) r

theorem tokens_scanCaps : ∀ (st rest : List (Fin R.letters)) (h : capRun R.dual st rest = []),
    (scanCaps R st rest h).tokens =
      scanTokN (dualN R) (R.coupons + R.letters) (st.map Fin.val) (rest.map Fin.val)
  | st, [], h => by
    unfold scanCaps
    rw [Bend.tokens_castExpr]
    rfl
  | [], b :: r, h => by
    unfold scanCaps
    rw [Bend.tokens_castExpr, tokens_scanCaps [b] r h]
    rfl
  | s :: st, b :: r, h => by
    unfold scanCaps
    by_cases hs : s = R.dual b
    · rw [dif_pos hs, Bend.tokens_castExpr]
      have hv : s.val = dualN R b.val := by rw [dualN_val, hs]
      simp only [List.map_cons, scanTokN, hv, if_true]
      simp only [Expr.tokens, Bend.tokens_castExpr, tokens_castCod, tokens_scanCaps st r]
      simp [datumCap, List.map_reverse]
    · rw [dif_neg hs, Bend.tokens_castExpr, tokens_scanCaps (b :: s :: st) r]
      have hv : s.val ≠ dualN R b.val := by
        rw [dualN_val]
        exact fun h' => hs (Fin.ext h')
      simp only [List.map_cons, scanTokN, hv, if_false]

end RecordDatum

/-! ### The labels one -/

section Ones

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

/-- An expression without readers. -/
def Expr.NoReads : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => True
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => Expr.NoReads f ∧ Expr.NoReads g
  | _, _, .tensor f g => Expr.NoReads f ∧ Expr.NoReads g

/-- **The labels one** of an expression without readers. -/
def oneLabels : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.NoReads e → Expr.Labels G readers e
  | _, _, .coupon _, _ => (1 : G)
  | _, _, .id _, _ => (1 : G)
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ((1 : G), oneLabels f h.1, oneLabels g h.2)
  | _, _, .tensor f g, h => ((1 : G), oneLabels f h.1, oneLabels g h.2)

variable {d : ℕ}

/-- **The code of the labels one** is the code of one at every label. -/
theorem encode_oneLabels (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (h : Expr.NoReads e),
      Expr.encode code hr e (oneLabels (G := G) (readers := readers) e h) = List.replicate e.arity (code 1)
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
    show code 1 :: (Expr.encode code hr f (oneLabels f h.1) ++ Expr.encode code hr g (oneLabels g h.2)) = _
    rw [encode_oneLabels code hr f h.1, encode_oneLabels code hr g h.2]
    simp only [Expr.arity]
    rw [show 1 + f.arity + g.arity = (f.arity + g.arity) + 1 by omega, List.replicate_succ, List.replicate_add]
  | _, _, .tensor f g, h => by
    show code 1 :: (Expr.encode code hr f (oneLabels f h.1) ++ Expr.encode code hr g (oneLabels g h.2)) = _
    rw [encode_oneLabels code hr f h.1, encode_oneLabels code hr g h.2]
    simp only [Expr.arity]
    rw [show 1 + f.arity + g.arity = (f.arity + g.arity) + 1 by omega, List.replicate_succ, List.replicate_add]

/-- An expression without readers has one label per token. -/
theorem arity_eq_length_tokens : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.NoReads e → e.arity = e.tokens.length
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
    simp only [Expr.arity, Expr.tokens, List.length_append, List.length_cons, List.length_nil,
      arity_eq_length_tokens f h.1, arity_eq_length_tokens g h.2]
    omega
  | _, _, .tensor f g, h => by
    simp only [Expr.arity, Expr.tokens, List.length_append, List.length_cons, List.length_nil,
      arity_eq_length_tokens f h.1, arity_eq_length_tokens g h.2]
    omega

theorem noReads_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    Expr.NoReads (castExpr hu hv e) ↔ Expr.NoReads e := by
  subst hu hv
  rfl

theorem noReads_castCod {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.NoReads (h ▸ e : Expr S u v') ↔ Expr.NoReads e := by
  subst h
  rfl

end Ones

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

open SymPlGH.Record.Direct

/-- **The canonical caps have no readers.** -/
theorem noReads_scanCaps : ∀ (st rest : List (Fin R.letters)) (h : capRun R.dual st rest = []),
    Expr.NoReads (scanCaps R st rest h)
  | st, [], h => by
    unfold scanCaps
    exact (noReads_castExpr _ _ _).2 trivial
  | [], b :: r, h => by
    unfold scanCaps
    exact (noReads_castExpr _ _ _).2 (noReads_scanCaps [b] r h)
  | s :: st, b :: r, h => by
    unfold scanCaps
    split_ifs with hs
    · refine (noReads_castExpr _ _ _).2 ⟨⟨⟨trivial, (noReads_castCod _ _).2 trivial⟩, trivial⟩,
        (noReads_castExpr _ _ _).2 (noReads_scanCaps st r _)⟩
    · exact (noReads_castExpr _ _ _).2 (noReads_scanCaps (b :: s :: st) r _)

/-- Setting the top label of the labels one keeps them. -/
theorem setTop_oneLabels {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : Expr.NoReads e) :
    R.setTop e (oneLabels e h) = oneLabels e h := by
  cases e <;> first | rfl | exact h.elim

end RecordDatum

end SymPlGH.Paper.EntryForm
