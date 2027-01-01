module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalSteps
public import SymPlGH.Evaluation.Odd.Record.RowsLineSel

/-!
# The ledger evaluator on labelled expressions

Lemma 14.37. The evaluator (`evalE`) computes an entry at every node, twist,
input selected word and column from the entries of the leaves (`leaf`), by the composite and tensor steps.
A composite whose first arm is an occurrence (a coupon that does not carry positions, `carries`) is
read at its output by a reader layer and is one leaf (Lemma 14.34: the output ports of an occurrence start
new strands with their own variables). The evaluator represents the full row of every node
(`evalE_spec_out`) of an expression all of whose coupons carry
positions or are so read (`Expr.SelNodes`), when the leaves represent their full rows at their output words on line
letters, every realised full row of a consistent node keeping the selected parts lies in the lines (the banks), the
coupons that carry positions with line outputs keep the selected parts (Lemmas 14.24, 14.36 and 14.37, `CouponSelL`),
the labels are consistent and every letter is a line letter. A leaf is read only at its output word,
so the representation of its full row is asked there only; the
form asking it at every output word (`evalE_spec`) follows, and the record is read at the root (`evalE_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- A leaf of an expression: a coupon carrying positions, an identity, a reader, or an occurrence read at
its output by a reader layer (Lemma 14.34). -/
def Expr.IsLeaf {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) :
    ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => carries k = true
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Expr.occHead carries f = true ∧ Expr.IsReads g
  | _, _, .tensor _ _ => False

/-- An occurrence at the head does not keep the selected parts by itself. -/
theorem Expr.not_selNodes_of_occHead {n : ℕ} {S : CouponSignature n} {carries : Fin S.coupons → Bool} :
    ∀ {u v : List (Fin n)} (f : Expr S u v), Expr.occHead carries f = true → ¬ Expr.SelNodes carries f
  | _, _, .coupon k, h, hs => by
      change (!carries k) = true at h
      change carries k = true at hs
      simp [hs] at h
  | _, _, .id _, h, _ => by simp [Expr.occHead] at h
  | _, _, .read _, h, _ => by simp [Expr.occHead] at h
  | _, _, .comp _ _, h, _ => by simp [Expr.occHead] at h
  | _, _, .tensor _ _, h, _ => by simp [Expr.occHead] at h

/-- Moving a selected word by `1` does nothing. -/
theorem SelWord.move_one : ∀ sw : SelWord R, SelWord.move 1 sw = sw
  | [] => rfl
  | s :: rest => by
      change _ :: SelWord.move 1 rest = s :: rest
      rw [SelWord.move_one rest, RecordDatum.readerAct_one]

/-- A selected word whose letters are all lines is a word of lines. -/
theorem lines_of_letters {sw : SelWord R} {u : List (Fin R.letters)} (e : sw.letters = u)
    (h : ∀ a ∈ u, M.isLine a) : ∀ s ∈ sw, M.isLine s.1 := by
  intro s hs
  apply h
  rw [← e]
  exact List.mem_map_of_mem hs

/-- The input and output letters of a line expression are lines. -/
theorem LineExpr.letters : ∀ {u v : List (Fin R.letters)} {e : Expr R.signature u v}, LineExpr M e →
    (∀ a ∈ u, M.isLine a) ∧ ∀ a ∈ v, M.isLine a
  | _, _, .coupon k, h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  | _, _, .id _, h => ⟨h, h⟩
  | _, _, .read _, h => ⟨fun a ha => by rw [List.mem_singleton.mp ha]; exact h,
      fun a ha => by rw [List.mem_singleton.mp ha]; exact h⟩
  | _, _, .comp _ _, h => ⟨(LineExpr.letters h.1).1, (LineExpr.letters h.2).2⟩
  | _, _, .tensor _ _, h => ⟨fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact (LineExpr.letters h.1).1 a ha
        · exact (LineExpr.letters h.2).1 a ha,
      fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact (LineExpr.letters h.1).2 a ha
        · exact (LineExpr.letters h.2).2 a ha⟩

namespace EvenTables

variable (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The evaluator on a labelled expression** at a twist, an input selected word and a column; an
occurrence read at its output is one leaf. -/
def evalE : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry
  | _, _, .coupon k, g, h, su, c => leaf (.coupon k) g h su c
  | _, _, .id w, g, h, su, c => leaf (.id w) g h su c
  | _, _, .read a, ℓ, h, su, c => leaf (.read a) ℓ h su c
  | _, _, .comp f g, ℓ, h, su, c =>
      if Expr.occHead carries f then leaf (.comp f g) ℓ h su c
      else T.compE (evalE f ℓ.2.1 h su c) (fun c' => evalE g ℓ.2.2 1 (outSel couponOut f ℓ.2.1 (SelWord.move h su)) c')
  | _, _, .tensor (u := u) f g, ℓ, h, su, c =>
      T.tensE (fun c₁ => evalE f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (su.take u.length) c₁)
        (evalE g ℓ.2.2 h (su.drop u.length) c)

variable {T couponOut carries leaf}

/-- **The evaluator represents the full rows** (Lemma 14.37), when the leaves represent their full rows at their
output words, on line letters. -/
theorem evalE_spec_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      Expr.SelNodes carries e → R.ConsistentNode laws e ℓ → LineExpr M e → ∀ (h : R.Perms) (su : SelWord R)
      (eu : su.letters = u) (sv : SelWord R), sv = outSel couponOut e ℓ (SelWord.move h su) →
      ∀ (ev : sv.letters = v) (c : Fin M.blocks),
      T.Represents (T.evalE couponOut carries leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)
  | _, _, .coupon k, g, hs, hc, hl, h, su, eu, sv, hsv, ev, c => hleaf _ g h su sv eu ev c hs hc hl hsv
  | _, _, .id w, g, _, hc, hl, h, su, eu, sv, hsv, ev, c => hleaf _ g h su sv eu ev c trivial hc hl hsv
  | _, _, .read a, ℓ, _, hc, hl, h, su, eu, sv, hsv, ev, c => hleaf _ ℓ h su sv eu ev c trivial hc hl hsv
  | _, _, .comp (u := u) (v := v) (w := w) f g, ℓ, hs, hc, hl, h, su, eu, sv, hsv, ev, c => by
      by_cases ho : Expr.occHead carries f = true
      · have hr : Expr.IsReads g := by
          rcases hs with ⟨_, hr⟩ | ⟨hf, _⟩
          · exact hr
          · exact absurd hf (Expr.not_selNodes_of_occHead f ho)
        change T.Represents (if Expr.occHead carries f then leaf (.comp f g) ℓ h su c else _) _
        simp only [ho, ↓reduceIte]
        exact hleaf _ ℓ h su sv eu ev c ⟨ho, hr⟩ hc hl hsv
      have hfg : Expr.SelNodes carries f ∧ Expr.SelNodes carries g := by
        rcases hs with ⟨ho', _⟩ | hfg
        · exact absurd ho' ho
        · exact hfg
      have hks := keepsSel_of_selNodesL couponLetters couponSel _ hs hl
      change T.Represents (if Expr.occHead carries f then leaf (.comp f g) ℓ h su c else _) _
      have ho' : Expr.occHead carries f = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, ↓reduceIte]
      subst hsv
      have hm : (SelWord.move h su).letters = u := by rw [SelWord.letters_move, eu]
      have em : (outSel couponOut f ℓ.2.1 (SelWord.move h su)).letters = v :=
        letters_outSel couponLetters f ℓ.2.1 _ hm
      have lv := (LineExpr.letters hl.1).2
      have lw := (LineExpr.letters hl.2).2
      have IHf := evalE_spec_out W couponLetters couponSel hbank hleaf f ℓ.2.1 hfg.1 hc.1 hl.1 h su eu _ rfl em c
      have IHg : ∀ c', T.Represents (T.evalE couponOut carries leaf g ℓ.2.2 1
          (outSel couponOut f ℓ.2.1 (SelWord.move h su)) c')
          (W.fullRowOf hsize g ℓ.2.2 1 (outSel couponOut f ℓ.2.1 (SelWord.move h su))
            (outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su)) em ev c') := fun c' =>
        evalE_spec_out W couponLetters couponSel hbank hleaf g ℓ.2.2 hfg.2 hc.2.1 hl.2 1 _ em _
          (by rw [SelWord.move_one]; rfl) ev c'
      have key := W.fullRowOf_comp hsize f g ℓ hc (keepsSel_of_selNodesL couponLetters couponSel f hfg.1 hl.1)
        (keepsSel_of_selNodesL couponLetters couponSel g hfg.2 hl.2) h su eu em ev
        (lines_of_letters em lv) (lines_of_letters ev lw) c
      have bank := hbank (Expr.comp f g) ℓ h su _ eu ev c hc hks hl rfl
      rw [key] at bank ⊢
      exact T.compE_spec IHf IHg bank
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ, hs, hc, hl, h, su, eu, sv, hsv, ev, c => by
      subst hsv
      have hks := keepsSel_of_selNodesL couponLetters couponSel _ hs hl
      have e₁ : SelWord.letters (su.take u.length) = u := by
        rw [SelWord.letters_take, eu, List.take_left' rfl]
      have e₂ : SelWord.letters (su.drop u.length) = u' := by
        rw [SelWord.letters_drop, eu, List.drop_left' rfl]
      have hm₁ : (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₁]
      have hm₂ : (SelWord.move h (su.drop u.length)).letters = u' := by rw [SelWord.letters_move, e₂]
      have f₁ := letters_outSel couponLetters f ℓ.2.1 _ hm₁
      have f₂ := letters_outSel couponLetters g ℓ.2.2 _ hm₂
      have lu := (LineExpr.letters hl.1).1
      have lv := (LineExpr.letters hl.1).2
      have lv' := (LineExpr.letters hl.2).2
      have IHf : ∀ c₁, T.Represents (T.evalE couponOut carries leaf f ℓ.2.1 (R.topLabel g ℓ.2.2 * h)
          (su.take u.length) c₁)
          (W.fullRowOf hsize f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (su.take u.length) _ e₁ f₁ c₁) := fun c₁ =>
        evalE_spec_out W couponLetters couponSel hbank hleaf f ℓ.2.1 hs.1 hc.1 hl.1 _ _ e₁ _ rfl f₁ c₁
      have IHg := evalE_spec_out W couponLetters couponSel hbank hleaf g ℓ.2.2 hs.2 hc.2.1 hl.2 h _ e₂ _ rfl f₂ c
      have key := W.fullRowOf_tensor hsize f g ℓ hc (keepsSel_of_selNodesL couponLetters couponSel f hs.1 hl.1)
        (keepsSel_of_selNodesL couponLetters couponSel g hs.2 hl.2) h su eu e₁ e₂ f₁ f₂ ev
        (lines_of_letters e₁ lu) (lines_of_letters f₁ lv) (lines_of_letters f₂ lv') c
      have bank := hbank (Expr.tensor f g) ℓ h su _ eu ev c hc hks hl rfl
      rw [key] at bank ⊢
      exact T.tensE_spec IHf IHg bank

end EvenTables

end SymPlGH.Evaluation.Odd.Record
