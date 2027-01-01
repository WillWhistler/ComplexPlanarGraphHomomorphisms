module

public import SymPlGH.Paper.Section14Rule1Lemma
public import SymPlGH.Paper.Section14CompositeDiscs

/-!
# The arrangement of a construction (C1) read off its expression (Lemma 14.50, in the proof of Lemma 14.36)

The term of a construction (C1) is `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ'`, the juxtaposition of the terms of the discs
`Δⱼ` and of the legs of `Λ` in the front, in the order of its body. Written out, the juxtaposition is an expression
whose tensor factors follow the body: a disc of the body is a hole of the arrangement, a leg of the body and the end of
the body are legs. This file reads the arrangement `C1Front` of Lemma 14.50 off such an expression, with its filling
(the discs with their labels) and its local labels (the lists, the labels of the legs and the numbers of the letters of
the front), and so writes the value of the disc in the form of Rule 1.

* `c1FrontOf`, `c1FillingOf`, `c1LocalOf`: the arrangement of a body on an expression, its filling at labels of the
  expression, and its local labels at labels and numbers of the front;
* `expr_c1FillingOf`, `labels_c1LocalOf`, `tsel_c1LocalOf`, `fillLocal_c1LocalOf`: the arrangement filled is the
  expression, its labels are the given labels, its numbers are the given numbers, and its local labels carry the lists
  of its discs;
* `stationRow_c1_rule1`: **the value of a disc of Rule 1** at a station is `Λ_𝐥` of the values of the discs of its
  body at their stations (Lemma 14.50), at the local labels read off the labels of the disc;
* `stationRow_c1_ne_zero_iff`: the set identity that the fold consumes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The arrangement of a body on an expression -/

section Front

variable {W A : Type} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type}

/-- The arrangement of the rest of a body after a disc, on an expression: a hole beside the rest at a tensor product,
the expression as one leg elsewhere. -/
def c1FrontDisc (F : ∀ {u v : List (Fin n)}, Expr S u v → C1Front S u v) :
    ∀ {u v : List (Fin n)}, Expr S u v → C1Front S u v
  | _, _, .tensor (u := u) (v := v) _ e₂ => .tensor (.disc u v) (F e₂)
  | _, _, .coupon k => .leg (.coupon k)
  | _, _, .id w => .leg (.id w)
  | _, _, .read a => .leg (.read a)
  | _, _, .comp f g => .leg (.comp f g)

/-- The arrangement of the rest of a body after a leg, on an expression: a leg beside the rest at a tensor product,
the expression as one leg elsewhere. -/
def c1FrontLeg (F : ∀ {u v : List (Fin n)}, Expr S u v → C1Front S u v) :
    ∀ {u v : List (Fin n)}, Expr S u v → C1Front S u v
  | _, _, .tensor e₁ e₂ => .tensor (.leg e₁) (F e₂)
  | _, _, .coupon k => .leg (.coupon k)
  | _, _, .id w => .leg (.id w)
  | _, _, .read a => .leg (.read a)
  | _, _, .comp f g => .leg (.comp f g)

/-- **The arrangement of a body on an expression**: at a disc of the body and a tensor product, a hole beside the
arrangement of the rest of the body on the right factor; at a leg of the body and a tensor product, a leg beside it;
everywhere else the expression as one leg. -/
def c1FrontOf : Body W A → ∀ {u v : List (Fin n)}, Expr S u v → C1Front S u v
  | .nil, _, _, e => .leg e
  | .disc _ r, _, _, e => c1FrontDisc (c1FrontOf r) e
  | .leg _ r, _, _, e => c1FrontLeg (c1FrontOf r) e

/-- **The filling of the arrangement of a body** at labels of the expression: every hole with its factor and the
labels of the factor. -/
def c1FillingOf : (b : Body W A) → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    (c1FrontOf b e).Filling readers G
  | .nil, _, _, _, _ => ()
  | .disc _ r, _, _, .tensor e₁ e₂, μ => ((⟨e₁, μ.2.1⟩ : Σ D, Expr.Labels G readers D), c1FillingOf r e₂ μ.2.2)
  | .disc _ _, _, _, .coupon _, _ => ()
  | .disc _ _, _, _, .id _, _ => ()
  | .disc _ _, _, _, .read _, _ => ()
  | .disc _ _, _, _, .comp _ _, _ => ()
  | .leg _ r, _, _, .tensor _ e₂, μ => ((), c1FillingOf r e₂ μ.2.2)
  | .leg _ _, _, _, .coupon _, _ => ()
  | .leg _ _, _, _, .id _, _ => ()
  | .leg _ _, _, _, .read _, _ => ()
  | .leg _ _, _, _, .comp _ _, _ => ()

/-- The numbers of the first letters of a numbered word. -/
def tselTake (tw : TSel readers) {v v' : List (Fin n)} (h : tw.letters = v ++ v') :
    {tw' : TSel readers // tw'.letters = v} :=
  ⟨tw.take v.length, by
    change (tw.take v.length).map Sigma.fst = v
    rw [List.map_take]
    change (TSel.letters tw).take v.length = v
    rw [h, List.take_left]⟩

/-- The numbers of the last letters of a numbered word. -/
def tselDrop (tw : TSel readers) {v v' : List (Fin n)} (h : tw.letters = v ++ v') :
    {tw' : TSel readers // tw'.letters = v'} :=
  ⟨tw.drop v.length, by
    change (tw.drop v.length).map Sigma.fst = v'
    rw [List.map_drop]
    change (TSel.letters tw).drop v.length = v'
    rw [h, List.drop_left]⟩

theorem tselTake_append (tw : TSel readers) {v v' : List (Fin n)} (h : tw.letters = v ++ v') :
    (tselTake tw h).1 ++ (tselDrop tw h).1 = tw :=
  List.take_append_drop _ _

/-- **The local labels of the arrangement of a body** at labels of the expression and numbers of its front: the
lists of the tensor products and, at every hole, the list at the top of its factor; the labels of the legs; the numbers
of the letters of the fronts of the holes and legs, split off the numbers of the front. -/
def c1LocalOf : (b : Body W A) → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    (tw : TSel readers) → tw.letters = v → (c1FrontOf b e).Local readers G
  | .nil, _, _, _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .disc _ r, _, _, .tensor e₁ e₂, μ, tw, h =>
      (μ.1, (Expr.top e₁ μ.2.1, tselTake tw h), c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2)
  | .disc _ _, _, _, .coupon _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .disc _ _, _, _, .id _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .disc _ _, _, _, .read _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .disc _ _, _, _, .comp _ _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .leg _ r, _, _, .tensor _ e₂, μ, tw, h =>
      (μ.1, (μ.2.1, tselTake tw h), c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2)
  | .leg _ _, _, _, .coupon _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .leg _ _, _, _, .id _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .leg _ _, _, _, .read _, μ, tw, h => (μ, ⟨tw, h⟩)
  | .leg _ _, _, _, .comp _ _, μ, tw, h => (μ, ⟨tw, h⟩)

/-- **The arrangement of a body, filled, is the expression.** -/
theorem expr_c1FillingOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e),
    (c1FrontOf b e).expr (c1FillingOf b e μ) = e
  | .nil, _, _, _, _ => rfl
  | .disc _ r, _, _, .tensor e₁ e₂, μ => congrArg (Expr.tensor e₁) (expr_c1FillingOf r e₂ μ.2.2)
  | .disc _ _, _, _, .coupon _, _ => rfl
  | .disc _ _, _, _, .id _, _ => rfl
  | .disc _ _, _, _, .read _, _ => rfl
  | .disc _ _, _, _, .comp _ _, _ => rfl
  | .leg _ r, _, _, .tensor e₁ e₂, μ => congrArg (Expr.tensor e₁) (expr_c1FillingOf r e₂ μ.2.2)
  | .leg _ _, _, _, .coupon _, _ => rfl
  | .leg _ _, _, _, .id _, _ => rfl
  | .leg _ _, _, _, .read _, _ => rfl
  | .leg _ _, _, _, .comp _ _, _ => rfl

/-- Labels of a tensor product with equal right factors and heterogeneously equal labels. -/
theorem heq_tensor_labels {u v u' v' : List (Fin n)} (e₁ : Expr S u v) {e₂ e₂' : Expr S u' v'} (he : e₂ = e₂')
    (g : G) (μ₁ : Expr.Labels G readers e₁) {x : Expr.Labels G readers e₂} {μ₂ : Expr.Labels G readers e₂'}
    (hx : HEq x μ₂) :
    HEq (show Expr.Labels G readers (Expr.tensor e₁ e₂) from (g, μ₁, x))
      (show Expr.Labels G readers (Expr.tensor e₁ e₂') from (g, μ₁, μ₂)) := by
  subst he
  rw [eq_of_heq hx]

/-- **The labels of the arrangement of a body, filled, are the labels of the expression.** -/
theorem labels_c1LocalOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e)
    (tw : TSel readers) (h : tw.letters = v),
    HEq ((c1FrontOf b e).labels (c1LocalOf b e μ tw h) (c1FillingOf b e μ)) μ
  | .nil, _, _, _, _, _, _ => HEq.rfl
  | .disc _ r, _, _, .tensor e₁ e₂, μ, tw, h =>
      heq_tensor_labels e₁ (expr_c1FillingOf r e₂ μ.2.2) μ.1 μ.2.1
        (labels_c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2)
  | .disc _ _, _, _, .coupon _, _, _, _ => HEq.rfl
  | .disc _ _, _, _, .id _, _, _, _ => HEq.rfl
  | .disc _ _, _, _, .read _, _, _, _ => HEq.rfl
  | .disc _ _, _, _, .comp _ _, _, _, _ => HEq.rfl
  | .leg _ r, _, _, .tensor e₁ e₂, μ, tw, h =>
      heq_tensor_labels e₁ (expr_c1FillingOf r e₂ μ.2.2) μ.1 μ.2.1
        (labels_c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2)
  | .leg _ _, _, _, .coupon _, _, _, _ => HEq.rfl
  | .leg _ _, _, _, .id _, _, _, _ => HEq.rfl
  | .leg _ _, _, _, .read _, _, _, _ => HEq.rfl
  | .leg _ _, _, _, .comp _ _, _, _, _ => HEq.rfl

/-- **The numbers of the arrangement of a body are the numbers of the front.** -/
theorem tsel_c1LocalOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e)
    (tw : TSel readers) (h : tw.letters = v), (c1FrontOf b e).tsel (c1LocalOf b e μ tw h) = tw
  | .nil, _, _, _, _, _, _ => rfl
  | .disc _ r, _, _, .tensor e₁ e₂, μ, tw, h => by
      change (tselTake tw h).1 ++ (c1FrontOf r e₂).tsel (c1LocalOf r e₂ μ.2.2 _ _) = tw
      rw [tsel_c1LocalOf r e₂, tselTake_append]
  | .disc _ _, _, _, .coupon _, _, _, _ => rfl
  | .disc _ _, _, _, .id _, _, _, _ => rfl
  | .disc _ _, _, _, .read _, _, _, _ => rfl
  | .disc _ _, _, _, .comp _ _, _, _, _ => rfl
  | .leg _ r, _, _, .tensor e₁ e₂, μ, tw, h => by
      change (tselTake tw h).1 ++ (c1FrontOf r e₂).tsel (c1LocalOf r e₂ μ.2.2 _ _) = tw
      rw [tsel_c1LocalOf r e₂, tselTake_append]
  | .leg _ _, _, _, .coupon _, _, _, _ => rfl
  | .leg _ _, _, _, .id _, _, _, _ => rfl
  | .leg _ _, _, _, .read _, _, _, _ => rfl
  | .leg _ _, _, _, .comp _ _, _, _, _ => rfl

/-- **The local labels of the arrangement of a body carry the lists of its discs**: filling them changes nothing. -/
theorem fillLocal_c1LocalOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels G readers e) (tw : TSel readers) (h : tw.letters = v),
    (c1FrontOf b e).fillLocal (c1LocalOf b e μ tw h) (c1FillingOf b e μ) = c1LocalOf b e μ tw h
  | .nil, _, _, _, _, _, _ => rfl
  | .disc _ r, _, _, .tensor e₁ e₂, μ, tw, h => by
      change (μ.1, (Expr.top e₁ μ.2.1, tselTake tw h),
        (c1FrontOf r e₂).fillLocal (c1LocalOf r e₂ μ.2.2 _ _) (c1FillingOf r e₂ μ.2.2)) = _
      rw [fillLocal_c1LocalOf r e₂]
      rfl
  | .disc _ _, _, _, .coupon _, _, _, _ => rfl
  | .disc _ _, _, _, .id _, _, _, _ => rfl
  | .disc _ _, _, _, .read _, _, _, _ => rfl
  | .disc _ _, _, _, .comp _ _, _, _, _ => rfl
  | .leg _ r, _, _, .tensor e₁ e₂, μ, tw, h => by
      change (μ.1, (μ.2.1, tselTake tw h),
        (c1FrontOf r e₂).fillLocal (c1LocalOf r e₂ μ.2.2 _ _) (c1FillingOf r e₂ μ.2.2)) = _
      rw [fillLocal_c1LocalOf r e₂]
      rfl
  | .leg _ _, _, _, .coupon _, _, _, _ => rfl
  | .leg _ _, _, _, .id _, _, _, _ => rfl
  | .leg _ _, _, _, .read _, _, _, _ => rfl
  | .leg _ _, _, _, .comp _ _, _, _, _ => rfl

end Front

/-! ## The value of a disc of Rule 1 -/

section Value

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- The value of a disc at a station depends on its expression and labels only through the labelled expression. -/
theorem stationRow_congr_heq (ρ : H) {u v : List (Fin n)} {D D' : Expr S u v} (hD : D = D')
    {μ : Expr.Labels R.Perms readers D} {μ' : Expr.Labels R.Perms readers D'} (hμ : HEq μ μ')
    {tw tw' : TSel readers} (htw : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = stationRow ML T mat A readers hreaders ρ D' μ' tw' hw' c := by
  subst hD htw
  rw [eq_of_heq hμ]

/-- Labels of a composite with equal second factors and heterogeneously equal labels. -/
theorem heq_comp_labels {u w v : List (Fin n)} (Λ' : Expr S u w) {e e' : Expr S w v} (he : e = e')
    (k : R.Perms) (μΛ : Expr.Labels R.Perms readers Λ') {x : Expr.Labels R.Perms readers e}
    {μ : Expr.Labels R.Perms readers e'} (hx : HEq x μ) :
    HEq (show Expr.Labels R.Perms readers (Expr.comp Λ' e) from (k, μΛ, x))
      (show Expr.Labels R.Perms readers (Expr.comp Λ' e') from (k, μΛ, μ)) := by
  subst he
  rw [eq_of_heq hx]

variable {W A' : Type}

/-- **The value of a disc of Rule 1 at a station** (Lemma 14.50, in the proof of Lemma 14.36): let the term of the disc
be `comp Λ' e` with `e` the written-out juxtaposition of its body `b`, and let the clauses of Lemma 14.50 hold at
`Λ'` and the arrangement of `b` on `e`. Then at the labels `(k, μΛ, μ)` and the numbers `tw` of the front, the value
of the disc at the station `c` is `Λ_𝐥` at the local labels `𝐥` read off `(μ, tw)`, of the values of the discs of the
body at their stations (`c1Vals`). -/
theorem stationRow_c1_rule1 {u w v : List (Fin n)} (Λ' : Expr S u w) (b : Body W A') (e : Expr S w v)
    (hcl : Rule1Clauses ML T mat A readers hreaders act Λ' (c1FrontOf b e)) (ρ : H) (c : Fin M.blocks)
    (k : R.Perms) (μΛ : Expr.Labels R.Perms readers Λ') (μ : Expr.Labels R.Perms readers e) (tw : TSel readers)
    (hw : tw.letters = v) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp Λ' e) (k, μΛ, μ) tw hw c =
      rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k (c1FrontOf b e) (c1LocalOf b e μ tw hw)
        (c1Vals ML T mat A readers hreaders ρ c (c1FrontOf b e) (c1LocalOf b e μ tw hw) (c1FillingOf b e μ)) := by
  have h := hcl.1 ρ c μΛ k (c1LocalOf b e μ tw hw) (c1FillingOf b e μ)
  rw [fillLocal_c1LocalOf] at h
  rw [← h]
  exact stationRow_congr_heq ML T mat A readers hreaders ρ
    (congrArg (Expr.comp Λ') (expr_c1FillingOf b e μ)).symm
    (heq_comp_labels readers Λ' (expr_c1FillingOf b e μ) k μΛ (labels_c1LocalOf b e μ tw hw)).symm
    (tsel_c1LocalOf b e μ tw hw).symm _ _ c

/-- **The set identity of Rule 1** (Lemma 14.50, in the proof of Lemma 14.36): the value of a disc of Rule 1 at a
station does not vanish exactly where `Λ_𝐥` of the values of the discs of its body at their stations does not. -/
theorem stationRow_c1_ne_zero_iff {u w v : List (Fin n)} (Λ' : Expr S u w) (b : Body W A') (e : Expr S w v)
    (hcl : Rule1Clauses ML T mat A readers hreaders act Λ' (c1FrontOf b e)) (ρ : H) (c : Fin M.blocks)
    (k : R.Perms) (μΛ : Expr.Labels R.Perms readers Λ') (μ : Expr.Labels R.Perms readers e) (tw : TSel readers)
    (hw : tw.letters = v) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp Λ' e) (k, μΛ, μ) tw hw c ≠ 0 ↔
      rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k (c1FrontOf b e) (c1LocalOf b e μ tw hw)
        (c1Vals ML T mat A readers hreaders ρ c (c1FrontOf b e) (c1LocalOf b e μ tw hw) (c1FillingOf b e μ)) ≠ 0 := by
  rw [stationRow_c1_rule1 ML T mat A readers hreaders act Λ' b e hcl]

end Value

end SymPlGH.Paper.Section14Record
