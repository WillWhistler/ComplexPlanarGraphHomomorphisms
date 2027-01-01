module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesFold
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists

/-!
# The twists of the caps of a cap system by a stack reading

See Section 15.

The caps of a cap system with their twists (`capVerticesTw`) are read bottom-up like the caps
(`CapFold.capRel`): relative to the positions of its own input word, with twists starting at `1`.
A cap step at `l` with coupon label `g` puts its cap in front (twists `1`) and moves the caps of its
right factor past it, multiplying on the right by `g` the twists recorded at their positions before
`l` (`moveTw`). This rests on two facts about `capVerticesTw`: a map of the original positions moves
the recorded positions (`capVerticesTw_map`), and twists with a factor depending on the original
position are recorded with that factor (`capVerticesTw_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CapFold

open TreeFold (Desc Entry VCode descOf)

section Lemmas

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {readers : Fin n → ℕ}

/-- The twisted cap vertices after one cap. -/
theorem capVerticesTw_step {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) (orig : List ℕ) (tw : List G) :
    capVerticesTw (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig tw =
      (⟨k, [ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1.1, ℓ.2.1.2.1.2.1, ℓ.2.1.2.2, castLabel k hk ℓ.2.1.2.1.2.2],
          (orig.drop l.length).take (S.input k).length⟩, (tw.drop l.length).take (S.input k).length) ::
        capVerticesTw rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length))
          ((tw.take l.length).map (castLabel k hk ℓ.2.1.2.1.2.2 * ·) ++
            tw.drop (l.length + (S.input k).length)) := by
  subst hk
  rfl

/-- Mapping the original positions by `f` maps the positions of the twisted cap vertices by `f`. -/
theorem capVerticesTw_map (f : ℕ → ℕ) {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ) (tw : List G),
      capVerticesTw c ℓ (orig.map f) tw = (capVerticesTw c ℓ orig tw).map fun p => (mapPos f p.1, p.2) := by
  induction hc with
  | done => intro _ _ _; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig tw
    rw [capVerticesTw_step k hk rest ℓ, capVerticesTw_step k hk rest ℓ, List.map_cons, ← List.map_take,
      ← List.map_drop, ← List.map_drop, ← List.map_append, ih]
    simp [mapPos, List.map_take]

/-- The twisted cap vertices with the twists changed by `τ`. -/
theorem capVerticesTw_twist (τ : ℕ → G) {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ) (Q : List G), Q.length = orig.length →
      capVerticesTw c ℓ orig (List.zipWith (· * ·) Q (orig.map τ)) =
        (capVerticesTw c ℓ orig Q).map fun p => (p.1, List.zipWith (· * ·) p.2 (p.1.positions.map τ)) := by
  induction hc with
  | done => intro _ _ _ _; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig Q hQ
    rw [capVerticesTw_step k hk rest ℓ, capVerticesTw_step k hk rest ℓ, List.map_cons]
    have hd : ((List.zipWith (· * ·) Q (orig.map τ)).drop l.length).take (S.input k).length =
        List.zipWith (· * ·) ((Q.drop l.length).take (S.input k).length)
          (((orig.drop l.length).take (S.input k).length).map τ) := by
      rw [List.drop_zipWith, List.take_zipWith, List.map_take, List.map_drop]
    have hn : ((List.zipWith (· * ·) Q (orig.map τ)).take l.length).map (castLabel k hk ℓ.2.1.2.1.2.2 * ·) ++
        (List.zipWith (· * ·) Q (orig.map τ)).drop (l.length + (S.input k).length) =
        List.zipWith (· * ·) ((Q.take l.length).map (castLabel k hk ℓ.2.1.2.1.2.2 * ·) ++
          Q.drop (l.length + (S.input k).length))
          ((orig.take l.length ++ orig.drop (l.length + (S.input k).length)).map τ) := by
      rw [List.take_zipWith, List.drop_zipWith, List.map_append, List.zipWith_append (by simp; omega),
        List.map_take, List.map_drop]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [mul_assoc]
    rw [hd, hn, ih _ _ _ (by simp [hQ])]

end Lemmas

/-- The tables of the twisted cap reading: the input letters, and the product of twist codes at
finitely many keys (`0` elsewhere) with the code of the unit. -/
structure TwTables extends CapTables where
  mulKeys : List (ℕ × ℕ)
  mulVal : ℕ × ℕ → ℕ
  one : ℕ

variable (T : TwTables)

/-- The product of two twist codes. -/
def TwTables.mulNat (a b : ℕ) : ℕ := if (a, b) ∈ T.mulKeys then T.mulVal (a, b) else 0

/-- A fresh cap at `l, …, l + m - 1` with unit twists. -/
def freshTw (k : ℕ) (labels : List ℕ) (l m : ℕ) : VCode :=
  (k, (labels, (List.range m).map fun j => some (l + j, [T.one])))

/-- Move a twisted cap past a cap at `l` closing `m` letters with coupon label code `g`. -/
def moveTw (l m g : ℕ) (x : VCode) : VCode :=
  (x.1, (x.2.1, x.2.2.map fun o => o.map fun y =>
    (capMove l m y.1, if y.1 < l then y.2.map fun t => T.mulNat t g else y.2)))

/-- The twisted caps of a composition. -/
def compCapsTw (c : ℕ) (d : Desc) (caps : List VCode) : List VCode :=
  if d.1 = 7 then
    freshTw T (d.2.getD 1 0) [c, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0]
        (d.2.getD 0 0) (T.inLetters (d.2.getD 1 0)).length ::
      caps.map (moveTw T (d.2.getD 0 0) (T.inLetters (d.2.getD 1 0)).length (d.2.getD 5 0))
  else []

local notation "dflt" => ((0, ([], (0, []))) : Entry)

/-- **One token of the twisted stack reading of caps.** -/
def capStepTw (st : List Entry) (tl : ExprToken × List ℕ) : List Entry :=
  if tl.1.1 = 3 then
    (((st[1]?.getD dflt).1, (compCapsTw T (tl.2.getD 0 0) ((st[1]?.getD dflt).2.2) ((st[0]?.getD dflt).2.1),
      (3, [])))) :: st.drop 2
  else capStep T.toCapTables st tl

section Spec

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The twisted caps relative to the positions of the input word.** -/
def capRelTw : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → List VCode
  | _, _, .comp f g, ℓ => compCapsTw T (code ℓ.1).val (descOf code hr f ℓ.2.1) (capRelTw g ℓ.2.2)
  | _, _, _, _ => []

/-- A cap with its twists, coded as a vertex whose outputs are its positions with their twist codes. -/
def codeTw (p : CapVertex S G × List G) : VCode :=
  (p.1.coupon.val, (p.1.labels.map fun g => (code g).val,
    (p.1.positions.zip p.2).map fun q => some (q.1, [(code q.2).val])))

omit [Monoid G] in
/-- The twisted cap relation after one cap. -/
theorem capRelTw_step {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) :
    capRelTw T code hr (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ =
      freshTw T k.val [(code ℓ.1).val, (code ℓ.2.1.1).val, (code ℓ.2.1.2.1.1).val, (code ℓ.2.1.2.1.2.1).val,
          (code ℓ.2.1.2.2).val, (code (castLabel k hk ℓ.2.1.2.1.2.2)).val] l.length (T.inLetters k.val).length ::
        (capRelTw T code hr rest ℓ.2.2).map
          (moveTw T l.length (T.inLetters k.val).length (code (castLabel k hk ℓ.2.1.2.1.2.2)).val) := by
  subst hk
  simp [capRelTw, compCapsTw, descOf, castLabel]

variable (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)
  (hmul : ∀ x y : G, T.mulNat (code x).val (code y).val = (code (x * y)).val)
  (hone : T.one = (code 1).val)

include hin hmul hone in
/-- **The twisted reading of caps is `capVerticesTw`** on the positions of the word with unit twists. -/
theorem capRelTw_eq {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ ℓ : Expr.Labels G readers c, capRelTw T code hr c ℓ =
      (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1)).map (codeTw code) := by
  induction hc with
  | done => intro ℓ; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ
    rw [capRelTw_step T code hr k hk rest ℓ, capVerticesTw_step k hk rest ℓ, ih, hin, List.length_map,
      List.map_cons]
    simp only [List.length_append, List.length_nil, Nat.add_zero]
    set g := castLabel k hk ℓ.2.1.2.1.2.2
    set kin := (S.input k).length
    have hm : l.length + kin + r.length - kin = l.length + r.length := by omega
    have horig := range_take_drop (l.length + kin + r.length) l.length kin (by omega)
    have htw : (List.take l.length (List.replicate (l.length + kin + r.length) (1 : G))).map (g * ·) ++
        List.drop (l.length + kin) (List.replicate (l.length + kin + r.length) (1 : G)) =
        List.zipWith (· * ·) (List.replicate (l.length + r.length) 1)
          (((List.range (l.length + r.length)).map fun i => if i < l.length then i else i + kin).map
            fun i => if i < l.length then g else 1) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_append, List.length_map, List.length_take, List.length_replicate,
          List.length_drop] at h1
        by_cases hi : i < l.length
        · rw [List.getElem_append_left (by simp; omega)]
          simp [hi]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [hi]
          omega
    rw [horig, hm, htw, capVerticesTw_twist _ ‹_› _ _ _ (by simp), capVerticesTw_map _ ‹_›,
      List.map_map, List.map_map]
    congr 1
    · simp only [codeTw, freshTw, hone]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp
    · rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, codeTw, moveTw, mapPos, List.map_map]
      congr 2
      apply List.ext_getElem
      · simp [Nat.min_comm]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_zip, List.getElem_zipWith, capMove]
        by_cases hi : p.1.positions[i]'(by simp at h1; omega) < l.length
        · simp [hi, hmul]
        · have : ¬ (p.1.positions[i]'(by simp at h1; omega) + kin < l.length) := by omega
          simp [hi, this]

/-- The entry of an expression in the twisted reading. -/
def capEntryTw {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Entry :=
  (u.length, (capRelTw T code hr e ℓ, descOf code hr e ℓ))

omit [Monoid G] in
include hin in
/-- **The twisted stack reading of caps pushes the entry of an expression.** -/
theorem foldl_capStepTw : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e)
    (st : List Entry),
    (e.tokens.zip (Expr.postLabels code hr e ℓ)).foldl (capStepTw T) st = capEntryTw T code hr e ℓ :: st
  | _, _, .coupon k, g, st => by
    simp [Expr.tokens, Expr.postLabels, capStepTw, capStep, capEntryTw, capRelTw, descOf,
      TreeFold.leafDesc, hin]
  | _, _, .id w, g, st => by
    simp [Expr.tokens, Expr.postLabels, capStepTw, capStep, capEntryTw, capRelTw, descOf,
      TreeFold.leafDesc]
  | _, _, .read a, ℓ, st => by
    simp [Expr.tokens, Expr.postLabels, capStepTw, capStep, capEntryTw, capRelTw, descOf,
      TreeFold.leafDesc]
  | _, _, .comp f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_capStepTw f ℓ.2.1 st, foldl_capStepTw g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [capStepTw, capEntryTw, capRelTw, descOf]
  | _, _, .tensor f g, ℓ, st => by
    have hf := (Expr.prefix_align code hr f ℓ.2.1 0).2.2.1
    have hg := (Expr.prefix_align code hr g ℓ.2.2 0).2.2.1
    simp only [Expr.tokens, Expr.postLabels]
    rw [List.zip_append (by simp [hf, hg]), List.zip_append hf.symm, List.foldl_append, List.foldl_append,
      foldl_capStepTw f ℓ.2.1 st, foldl_capStepTw g ℓ.2.2]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    simp [capStepTw, capStep, capEntryTw, capRelTw, descOf]

end Spec

end CapFold

end SymPlGH.Evaluation.Odd.Record
