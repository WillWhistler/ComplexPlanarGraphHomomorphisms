module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpine
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNorm

/-!
# The spine of an image

Lemma 15.23 (the states along the spine of a record expression), Lemma 15.17 (the
wire letters adjoined to the datum, the reference unchanged).

Along the spine of the image in `R⁺ = R.adjoinWire W` of an expression of `R`, the label conditions are those of the
expression (`layerCond_wembExpr`) and the states are those of the expression, renumbered (`spineNext_wembExpr`); so the
prefix tests of the image are those of the expression (`spineNZ_wembExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

omit W in
/-- The rest condition of a cast expression is that of the expression. -/
theorem restCond_castExpr_heq {R' : RecordDatum L} {a b u v : List (Fin R'.letters)} (ha : a = u) (hb : b = v)
    (e : Expr R'.signature a b) (ℓ : Expr.Labels R'.Perms R'.readerCount (castExpr ha hb e))
    (ℓ' : Expr.Labels R'.Perms R'.readerCount e) (h : HEq ℓ ℓ') :
    R'.restCond (castExpr ha hb e) ℓ ↔ R'.restCond e ℓ' := by
  subst ha hb
  cases h
  rfl

omit W in
/-- The spine nonvanishing of a cast expression is that of the expression. -/
theorem spineNZ_castExpr_heq {R' : RecordDatum L} (laws' : R'.Laws) {a b u v : List (Fin R'.letters)} (ha : a = u)
    (hb : b = v) (e : Expr R'.signature a b) (ℓ : Expr.Labels R'.Perms R'.readerCount (castExpr ha hb e))
    (ℓ' : Expr.Labels R'.Perms R'.readerCount e) (h : HEq ℓ ℓ') (x : R'.Reg × WordIdx R'.letterDim u → L.K)
    (x' : R'.Reg × WordIdx R'.letterDim a → L.K) (hx : HEq x x') (n : ℕ) :
    R'.spineNZ laws' (castExpr ha hb e) ℓ x n ↔ R'.spineNZ laws' e ℓ' x' n := by
  subst ha hb
  cases h
  cases hx
  rfl

omit W in
/-- The spine nonvanishing at zero is nonvanishing of the vector. -/
theorem spineNZ_zero {R' : RecordDatum L} (laws' : R'.Laws) {u v : List (Fin R'.letters)} (e : Expr R'.signature u v)
    (ℓ : Expr.Labels R'.Perms R'.readerCount e) (x : R'.Reg × WordIdx R'.letterDim u → L.K) :
    R'.spineNZ laws' e ℓ x 0 ↔ x ≠ 0 := by
  cases e <;> rfl

omit W in
/-- The last label of a cast expression is that of the expression. -/
theorem lastLab_castExpr_heq {R' : RecordDatum L} {a b u v : List (Fin R'.letters)} (ha : a = u) (hb : b = v)
    (e : Expr R'.signature a b) (ℓ : Expr.Labels R'.Perms R'.readerCount (castExpr ha hb e))
    (ℓ' : Expr.Labels R'.Perms R'.readerCount e) (h : HEq ℓ ℓ') (n : ℕ) :
    R'.lastLab (castExpr ha hb e) ℓ n = R'.lastLab e ℓ' n := by
  subst ha hb
  cases h
  rfl

omit W in
/-- Casting keeps the cap count. -/
theorem capCount_castExpr {R' : RecordDatum L} {a b u v : List (Fin R'.letters)} (ha : a = u) (hb : b = v)
    (e : Expr R'.signature a b) : R'.capCount (castExpr ha hb e) = R'.capCount e := by
  subst ha hb
  rfl

/-- The coordinates of the states on a word of `R` in `R⁺`. -/
def wEq (u : List (Fin R.letters)) :
    R.Reg × WordIdx R.letterDim u ≃ (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim (u.map wemb) :=
  Equiv.prodCongr (Equiv.refl _) (W.wordEquiv u)

/-- The label condition at the end of a cap system of an image is that of the expression. -/
theorem restCond_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e),
    (R.adjoinWire W).restCond (wembExpr W e) (wembLabels W e ℓ) ↔ R.restCond e ℓ
  | _, _, .coupon k, g => restCond_castExpr_heq _ _ (Expr.coupon (wembCoupon W k)) _ g (cast_heq _ _)
  | _, _, .id _, _ => Iff.rfl
  | _, _, .read _, _ => Iff.rfl
  | _, _, .comp _ _, _ => Iff.rfl
  | _, _, .tensor f g, ℓ => restCond_castExpr_heq _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) _
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) (cast_heq _ _)

/-- **The label condition of a node of an image** is that of the expression. -/
theorem layerCond_wembExpr {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) :
    (R.adjoinWire W).LayerCond (wembExpr W m) (wembExpr W rest) (wembLabels W (Expr.comp m rest) ℓ) ↔
      R.LayerCond m rest ℓ := by
  change (R.adjoinWire W).topLabel (wembExpr W rest) (wembLabels W rest ℓ.2.2) *
      (R.adjoinWire W).topLabel (wembExpr W m) (wembLabels W m ℓ.2.1) = ℓ.1 ∧
      (R.adjoinWire W).restCond (wembExpr W rest) (wembLabels W rest ℓ.2.2) ↔ _
  rw [topLabel_wembExpr, topLabel_wembExpr, restCond_wembExpr]
  rfl

/-- **The state after a node of an image** is the state of the expression, renumbered. -/
theorem spineNext_wembExpr (laws : R.Laws) (hW : W.Laws) {u v w : List (Fin R.letters)} (m : Expr R.signature u v)
    (rest : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest))
    (x : R.Reg × WordIdx R.letterDim u → L.K) :
    (R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W m) (wembExpr W rest)
        (wembLabels W (Expr.comp m rest) ℓ) (x ∘ (wEq W u).symm) = R.spineNext laws m rest ℓ x ∘ (wEq W v).symm := by
  unfold spineNext
  by_cases hc : R.LayerCond m rest ℓ
  · have hc' := (layerCond_wembExpr W m rest ℓ).mpr hc
    simp only [hc', hc, ↓reduceIte]
    change (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W m) (wembLabels W m ℓ.2.1) *ᵥ _ = _
    rw [termX_wembExpr W laws hW]
    funext q
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (wEq W u).symm _ _ fun y => rfl
  · have hc' : ¬ (R.adjoinWire W).LayerCond (wembExpr W m) (wembExpr W rest) (wembLabels W (Expr.comp m rest) ℓ) :=
      fun h => hc ((layerCond_wembExpr W m rest ℓ).mp h)
    simp only [hc', hc, ↓reduceIte]
    rfl

/-- **The prefix tests of an image are those of the expression**, the start renumbered. -/
theorem spineNZ_wembExpr (laws : R.Laws) (hW : W.Laws) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (x : R.Reg × WordIdx R.letterDim u → L.K) (n : ℕ),
    (R.adjoinWire W).spineNZ (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ) (x ∘ (wEq W u).symm) n ↔
      R.spineNZ laws e ℓ x n
  | _, _, e, ℓ, x, 0 => by
    rw [spineNZ_zero, spineNZ_zero]
    constructor
    · intro h h0
      apply h
      rw [h0]
      rfl
    · intro h h0
      apply h
      funext q
      have := congrFun h0 (wEq W _ q)
      simpa using this
  | _, _, .coupon k, g, x, n + 1 => by
    refine (spineNZ_castExpr_heq _ _ _ (Expr.coupon (wembCoupon W k)) _ g (cast_heq _ _) _
      (cast (congrArg (fun a => (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim a → L.K)
        (input_wembCoupon W k).symm) (x ∘ (wEq W _).symm)) (cast_heq _ _).symm (n + 1)).trans ?_
    exact Iff.rfl
  | _, _, .id _, _, _, _ + 1 => Iff.rfl
  | _, _, .read _, _, _, _ + 1 => Iff.rfl
  | _, _, .comp f g, ℓ, x, n + 1 => by
    change (R.adjoinWire W).spineNZ (adjoinWire_laws laws hW) (wembExpr W g) (wembLabels W g ℓ.2.2)
        ((R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W f) (wembExpr W g)
          (wembLabels W (Expr.comp f g) ℓ) (x ∘ (wEq W _).symm)) n ↔ R.spineNZ laws g ℓ.2.2 (R.spineNext laws f g ℓ x) n
    rw [spineNext_wembExpr W laws hW]
    exact spineNZ_wembExpr laws hW g ℓ.2.2 _ n
  | _, _, .tensor f g, ℓ, x, n + 1 => by
    refine (spineNZ_castExpr_heq _ _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) _
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) (cast_heq _ _) _
      (cast (congrArg (fun a => (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim a → L.K)
        (List.map_append ..)) (x ∘ (wEq W _).symm)) (cast_heq _ _).symm (n + 1)).trans ?_
    exact Iff.rfl

/-- **The comp labels along the spine of an image** are those of the expression. -/
theorem lastLab_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ),
    (R.adjoinWire W).lastLab (wembExpr W e) (wembLabels W e ℓ) n = R.lastLab e ℓ n
  | _, _, .coupon k, g, n => (lastLab_castExpr_heq _ _ (Expr.coupon (wembCoupon W k)) _ g (cast_heq _ _) n).trans
      (by cases n <;> rfl)
  | _, _, .id _, _, n => by cases n <;> rfl
  | _, _, .read _, _, n => by cases n <;> rfl
  | _, _, .comp _ _, _, 0 => rfl
  | _, _, .comp _ g, ℓ, n + 1 => lastLab_wembExpr g ℓ.2.2 n
  | _, _, .tensor f g, ℓ, n => (lastLab_castExpr_heq _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) _
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) (cast_heq _ _) n).trans (by cases n <;> rfl)

/-- **The number of layers of the spine of an image** is that of the expression. -/
theorem capCount_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    (R.adjoinWire W).capCount (wembExpr W e) = R.capCount e
  | _, _, .coupon _ => capCount_castExpr _ _ _
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp _ g => congrArg (· + 1) (capCount_wembExpr g)
  | _, _, .tensor _ _ => capCount_castExpr _ _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
