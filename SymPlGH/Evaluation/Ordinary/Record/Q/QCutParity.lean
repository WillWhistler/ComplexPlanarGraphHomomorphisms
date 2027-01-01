module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLocal

/-!
# The cut parity of a closed plane expression

Lemma 17.27 (Clifford summands; the right-attachment sum does not
depend on the chosen solution) and Lemma 17.27, matrix summands. Every coordinate of a letter
carries two bits, a current `δ` and a loop mark `λ`. The cut form of a
word (`cutForm`) counts the pairs of a marked position left of a current position. A coupon whose coordinates conserve
both bits (`ConsD`, `ConsL`, the homogeneous Kirchhoff laws) changes the cut form by its local mixed term (`mixT`). By
induction over composition and tensor product the cut form of the output word plus that of the input word is the sum
of the local mixed terms of the atoms (`cutForm_eq_mixT`): at a tensor product the cross terms cancel because the
totals of the two bits are conserved (`tot_conserved`). For a closed expression the sum of the local mixed terms is
therefore zero (`mixT_closed`): along a marked closed path the right attachments carrying a conserved current are even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {ν : Fin n → ℕ}
  (dl ll : ∀ x, Fin (ν x) → ZMod 2)

/-- **The total of a bit over a word.** -/
def tot (b : ∀ x, Fin (ν x) → ZMod 2) : ∀ w : List (Fin n), WordIdx ν w → ZMod 2
  | [], _ => 0
  | x :: w, (t, s) => b x t + tot b w s

/-- **The cut form of a word**: the number of pairs of a marked position left of a current position. -/
def cutForm : ∀ w : List (Fin n), WordIdx ν w → ZMod 2
  | [], _ => 0
  | x :: w, (t, s) => ll x t * tot dl w s + cutForm w s

/-- The bit total of an index on a concatenated word is the sum of the totals of its parts. -/
theorem tot_append (b : ∀ x, Fin (ν x) → ZMod 2) : ∀ (u u' : List (Fin n)) (i : WordIdx ν (u ++ u')),
    tot b (u ++ u') i = tot b u (appendEquiv ν u u' i).1 + tot b u' (appendEquiv ν u u' i).2
  | [], u', i => by simp only [List.nil_append, tot, zero_add]; rfl
  | x :: u, u', (t, i) => by
    rw [appendEquiv_cons_apply]
    simp only [List.cons_append, tot, tot_append b u u' i]
    ring

/-- The cut form of a concatenated word is the sum of the cut forms. -/
theorem cutForm_append : ∀ (u u' : List (Fin n)) (i : WordIdx ν (u ++ u')),
    cutForm dl ll (u ++ u') i = cutForm dl ll u (appendEquiv ν u u' i).1 + cutForm dl ll u' (appendEquiv ν u u' i).2 +
      tot ll u (appendEquiv ν u u' i).1 * tot dl u' (appendEquiv ν u u' i).2
  | [], u', i => by simp only [List.nil_append, cutForm, tot, zero_add, zero_mul, add_zero]; rfl
  | x :: u, u', (t, i) => by
    rw [appendEquiv_cons_apply]
    simp only [List.cons_append, cutForm, tot, cutForm_append u u' i, tot_append dl u u' i]
    ring

variable (Sup : ∀ k, WordIdx ν (out k) → WordIdx ν (inp k) → Prop)

/-- **The supported wire assignments**: every atom at its coordinates in its support, every identity at equal
coordinates. -/
def WireGood : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires ν e → WordIdx ν v → WordIdx ν u → Prop
  | _, _, .atom k, _, o, i => Sup k o i
  | _, _, .id _, _, o, i => o = i
  | _, _, .comp f g, x, o, i => WireGood g x.2.2 o x.2.1 ∧ WireGood f x.1 x.2.1 i
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i =>
      WireGood f x.1 (appendEquiv ν v v' o).1 (appendEquiv ν u u' i).1 ∧
        WireGood g x.2 (appendEquiv ν v v' o).2 (appendEquiv ν u u' i).2

/-- **The sum of the local mixed terms of the atoms** of a wire assignment: at an atom, the cut form of its output
coordinates plus that of its input coordinates. -/
def mixT : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires ν e → WordIdx ν v → WordIdx ν u → ZMod 2
  | _, _, .atom k, _, o, i => cutForm dl ll (out k) o + cutForm dl ll (inp k) i
  | _, _, .id _, _, _, _ => 0
  | _, _, .comp f g, x, o, i => mixT g x.2.2 o x.2.1 + mixT f x.1 x.2.1 i
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i =>
      mixT f x.1 (appendEquiv ν v v' o).1 (appendEquiv ν u u' i).1 +
        mixT g x.2 (appendEquiv ν v v' o).2 (appendEquiv ν u u' i).2

variable (hD : ∀ k o i, Sup k o i → tot dl (out k) o = tot dl (inp k) i)
  (hL : ∀ k o i, Sup k o i → tot ll (out k) o = tot ll (inp k) i)

include hD hL in
/-- **The totals of the two bits are conserved** by every supported wire assignment (Kirchhoff). -/
theorem tot_conserved : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires ν e) (o : WordIdx ν v)
    (i : WordIdx ν u), WireGood Sup e x o i → tot dl v o = tot dl u i ∧ tot ll v o = tot ll u i
  | _, _, .atom k, _, o, i, h => ⟨hD k o i h, hL k o i h⟩
  | _, _, .id _, _, o, i, h => by
    change o = i at h
    subst h
    exact ⟨rfl, rfl⟩
  | _, _, .comp f g, x, o, i, h => by
    obtain ⟨hg, hf⟩ := h
    obtain ⟨g1, g2⟩ := tot_conserved g x.2.2 o x.2.1 hg
    obtain ⟨f1, f2⟩ := tot_conserved f x.1 x.2.1 i hf
    exact ⟨g1.trans f1, g2.trans f2⟩
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i, h => by
    obtain ⟨hf, hg⟩ := h
    obtain ⟨f1, f2⟩ := tot_conserved f x.1 _ _ hf
    obtain ⟨g1, g2⟩ := tot_conserved g x.2 _ _ hg
    rw [tot_append dl v v' o, tot_append dl u u' i, tot_append ll v v' o, tot_append ll u u' i, f1, f2, g1, g2]
    exact ⟨rfl, rfl⟩

include hD hL in
/-- **The cut forms of the two boundary words add up to the local mixed terms** of every supported wire assignment
(Lemma 17.25 M, the finite update): composition adds the mixed terms, and at a tensor product the cross terms of the
two factors cancel by the conservation of the totals. -/
theorem cutForm_eq_mixT : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x : PWires ν e) (o : WordIdx ν v)
    (i : WordIdx ν u), WireGood Sup e x o i → cutForm dl ll v o + cutForm dl ll u i = mixT dl ll e x o i
  | _, _, .atom k, _, o, i, _ => rfl
  | _, _, .id _, _, o, i, h => by
    change o = i at h
    subst h
    change cutForm dl ll _ o + cutForm dl ll _ o = 0
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  | _, _, .comp f g, x, o, i, h => by
    obtain ⟨hg, hf⟩ := h
    have eg := cutForm_eq_mixT g x.2.2 o x.2.1 hg
    have ef := cutForm_eq_mixT f x.1 x.2.1 i hf
    change _ = mixT dl ll g x.2.2 o x.2.1 + mixT dl ll f x.1 x.2.1 i
    rw [← eg, ← ef]
    exact (by decide : ∀ a b c : ZMod 2, a + c = a + b + (b + c)) _ _ _
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, o, i, h => by
    obtain ⟨hf, hg⟩ := h
    have ef := cutForm_eq_mixT f x.1 _ _ hf
    have eg := cutForm_eq_mixT g x.2 _ _ hg
    obtain ⟨-, f2⟩ := tot_conserved dl ll Sup hD hL f x.1 _ _ hf
    obtain ⟨g1, -⟩ := tot_conserved dl ll Sup hD hL g x.2 _ _ hg
    change _ = mixT dl ll f x.1 (appendEquiv ν v v' o).1 (appendEquiv ν u u' i).1 +
      mixT dl ll g x.2 (appendEquiv ν v v' o).2 (appendEquiv ν u u' i).2
    rw [← ef, ← eg, cutForm_append dl ll v v' o, cutForm_append dl ll u u' i, f2, g1]
    exact (by decide : ∀ a b c d p : ZMod 2, a + b + p + (c + d + p) = a + c + (b + d)) _ _ _ _ _

include hD hL in
/-- **The local mixed terms of a closed expression sum to zero** (Lemma 17.25 Q): for every supported wire
assignment of a closed expression whose atoms conserve the current and the loop mark, the marked right attachments
carrying the current are even. -/
theorem mixT_closed (e : PExpr A inp out [] []) (x : PWires ν e) (h : WireGood Sup e x () ()) :
    mixT dl ll e x () () = 0 := by
  rw [← cutForm_eq_mixT dl ll Sup hD hL e x () () h]
  rfl

section Solutions

variable {V W P : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- **The right-attachment forms are constant on the solutions** (Lemma 17.27 Q, the closed mod-2 chain argument):
when every right-attachment form is linear and vanishes on the conserved currents, the kernel of the bit system
(`hker`, from `mixT_closed`), it takes one value on all solutions of the bit system. This is the hypothesis of
`phaseSum_attach`. -/
theorem attach_const_of_ker (L : V →ₗ[ZMod 2] W) (b : W) (att : P → V →ₗ[ZMod 2] ZMod 2)
    (hker : ∀ p δ, L δ = 0 → att p δ = 0) (x₀ : V) (hx₀ : L x₀ = b) (p : P) (d : V) (hd : L d = b) :
    att p d = att p x₀ := by
  have h : att p (d - x₀) = 0 := hker p _ (by rw [map_sub, hd, hx₀, sub_self])
  rwa [map_sub, sub_eq_zero] at h

end Solutions

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
