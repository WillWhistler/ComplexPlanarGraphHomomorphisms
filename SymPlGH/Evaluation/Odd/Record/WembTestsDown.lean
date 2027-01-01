module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermTokens
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermSpine
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpine
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws

/-!
# The tests at `R⁺` carried down to `R`

Lemma 15.17 (the wire letters adjoined to the datum, the reference unchanged), Lemma 15.23 (the prefix test and the
kernel test along the caps).

A program deciding a test at `R⁺ = R.adjoinWire W` on the images of the shaped inputs of `R` decides the same test at
`R` once the token word is renumbered (`wembTokensProgram`): the token word of an image is the renumbered token word
(`tokens_wembExpr`), the codes of the labels are those of the expression (`encode_wembExpr`), and the label
conditions, the number of caps, the prefix tests (`spineNZ_wembExpr`) and the kernels of the passed states
(`spineK0_wembExpr`) of an image are those of the expression, the starts renumbered along `wEq`. Hence the prefix tests
at numbered starts (`exists_prefixProgram_of_wemb`) and the kernel test at the root
(`exists_kernelProgram_of_wemb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr IsFlatTreeState readAll)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The renumbering of the tokens as a program -/

omit W in
/-- The coupon number of an image coupon type, as a program. -/
def wembCouponNatProgram : Program ℕ ℕ NB NB :=
  let ltC := lessThan.comp ((Program.identity NB).fanout (constant NB NB R.coupons))
  let ltD := lessThan.comp ((Program.identity NB).fanout (constant NB NB (R.coupons + R.letters)))
  let add2 := add.comp ((Program.identity NB).fanout (constant NB NB 2))
  let add4 := add.comp ((Program.identity NB).fanout (constant NB NB 4))
  (selectByBool NB).comp (ltC.fanout ((Program.identity NB).fanout
    ((selectByBool NB).comp (ltD.fanout (add2.fanout add4)))))

omit W in
/-- Running `wembCouponNatProgram` computes the coupon code. -/
theorem wembCouponNatProgram_run (k : ℕ) :
    (wembCouponNatProgram (R := R)).run k = wembCouponNat (R := R) k := by
  simp only [wembCouponNatProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    lessThan_run, add_run, selectByBool_run, wembCouponNat, decide_eq_true_eq]

omit W in
/-- The token of an image, as a program. -/
def wembTokenProgram : Program ExprToken ExprToken TKB TKB :=
  let tag : Program ExprToken ℕ TKB NB := projectFirst NB NL
  let dat : Program ExprToken (List ℕ) TKB NL := projectSecond NB NL
  let isN (m : ℕ) : Program ExprToken Bool TKB boolBitEncoding := equal.comp (tag.fanout (constant TKB NB m))
  let add2 := add.comp ((Program.identity NB).fanout (constant NB NB 2))
  let t0 : Program ExprToken ExprToken TKB TKB :=
    (constant TKB NB 0).fanout ((mapFramedList (wembCouponNatProgram (R := R))).comp dat)
  let t12 : Program ExprToken ExprToken TKB TKB := tag.fanout ((mapFramedList add2).comp dat)
  (selectByBool TKB).comp ((isN 0).fanout (t0.fanout ((selectByBool TKB).comp
    ((orBoolProgram.comp ((isN 1).fanout (isN 2))).fanout (t12.fanout (Program.identity TKB))))))

omit W in
/-- Running `wembTokenProgram` computes the token code. -/
theorem wembTokenProgram_run (tk : ExprToken) :
    (wembTokenProgram (R := R)).run tk = wembToken (R := R) tk := by
  obtain ⟨t, l⟩ := tk
  simp only [wembTokenProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    projectFirst_run, projectSecond_run, equal_run, orBoolProgram_run, selectByBool_run, mapFramedList_run,
    wembToken, decide_eq_true_eq, Bool.or_eq_true]
  by_cases h0 : t = 0
  · subst h0
    simp only [↓reduceIte]
    congr 1
    exact List.map_congr_left fun k _ => wembCouponNatProgram_run k
  · simp only [h0, ↓reduceIte]
    by_cases h12 : t = 1 ∨ t = 2
    · simp only [h12, ↓reduceIte]
      congr 1
    · simp only [h12, ↓reduceIte]

omit W in
/-- The token word of an image, as a program. -/
def wembTokensProgram : Program (List ExprToken) (List ExprToken) TKL TKL :=
  mapFramedList (wembTokenProgram (R := R))

omit W in
/-- Running `wembTokensProgram` maps the token code. -/
theorem wembTokensProgram_run (toks : List ExprToken) :
    (wembTokensProgram (R := R)).run toks = toks.map (wembToken (R := R)) := by
  simp only [wembTokensProgram, mapFramedList_run]
  exact List.map_congr_left fun tk _ => wembTokenProgram_run tk

omit W in
/-- The input of a test at an image from the input of the test at the expression: the token word renumbered. -/
def wembInputProgram (d : ℕ) :
    Program (ℕ × (List ExprToken × List (Fin d))) (ℕ × (List ExprToken × List (Fin d)))
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) :=
  ((wembTokensProgram (R := R)).mapFirst (listBitEncoding (finBitEncoding d))).mapSecond NB

omit W in
/-- Running `wembInputProgram` codes the tokens of the input. -/
theorem wembInputProgram_run {d : ℕ} (n : ℕ) (toks : List ExprToken) (cs : List (Fin d)) :
    (wembInputProgram (R := R) d).run (n, (toks, cs)) = (n, (toks.map (wembToken (R := R)), cs)) := by
  simp only [wembInputProgram, Program.mapSecond_run, Program.mapFirst_run, wembTokensProgram_run]

/-! ### The starts along `wEq` -/

/-- The start cut by `z` at an image is the start of the expression, renumbered. -/
theorem cutStart_adjoinWire (z : R.Reg → L.K) (s : R.Reg) :
    (R.adjoinWire W).cutStart z s = R.cutStart z s ∘ (wEq W []).symm :=
  rfl

/-- The start at the root of an image is the start of the expression, renumbered. -/
theorem rootStart_adjoinWire (s : R.Reg) :
    (R.adjoinWire W).rootStart s = R.rootStart s ∘ (wEq W []).symm :=
  rfl

/-! ### The prefix tests at numbered starts -/

/-- **The prefix tests at numbered starts from those at the images** (for Lemma 15.23): a program deciding at
`R⁺`, on the images of the shaped inputs whose caps satisfy `P`, whether the state of the spine at the next depth
started at the cut by the `i`-th element does not vanish, composed with the renumbering of the token word, decides the
same at `R` on the shaped inputs. -/
theorem exists_prefixProgram_of_wemb (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    {ι : Type} [Fintype ι] {M : ℕ} (eι : ι ≃ Fin M) (atom : ι → R.Reg → L.K)
    (pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NB) BB)
    (hpt : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
          n ≤ (R.adjoinWire W).capCount c → (R.adjoinWire W).topLabel _ ℓ = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 → ∀ i,
            (pt.run ((n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)), (eι i).val) = true ↔
              ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
                ((R.adjoinWire W).cutStart (atom i) s) (n + 1))) :
    ∃ pt' : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NB) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []),
        IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse P c →
        ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t) c)) (n : ℕ),
          n ≤ R.capCount c → R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 → ∀ i,
            (pt'.run ((n, ((Expr.comp (readAll t) c).tokens, Expr.encode code (fun b => hr (wemb b)) _ ℓ)),
                (eι i).val) = true ↔
              ∃ s, R.spineNZ laws (Expr.comp (readAll t) c) ℓ (R.cutStart (atom i) s) (n + 1)) := by
  refine ⟨pt.comp ((wembInputProgram (R := R) d).mapFirst NB), ?_⟩
  intro w t c ht hc hn hP ℓ n hnc htop hlast i
  have key := hpt (wembExpr W t) (wembExpr W c) (wembDom_wembExpr W laws P ht hc hn hP)
  rw [← wembExpr_readAll] at key
  have h := key (wembLabels W (Expr.comp (readAll t) c) ℓ) n
    (by rw [show (R.adjoinWire W).capCount (wembExpr W c) = R.capCount c from capCount_wembExpr W c]; exact hnc)
    ((topLabel_wembExpr W (Expr.comp (readAll t) c) ℓ).trans htop)
    ((lastLab_wembExpr W (Expr.comp (readAll t) c) ℓ (n + 1)).trans hlast) i
  rw [Program.comp_run, Program.mapFirst_run, wembInputProgram_run]
  have htok := tokens_wembExpr W (Expr.comp (readAll t) c)
  have henc := encode_wembExpr W code hr (Expr.comp (readAll t) c) ℓ
  refine (Iff.trans ?_ h).trans ?_
  · erw [htok, henc]
  · refine exists_congr fun s => ?_
    rw [cutStart_adjoinWire]
    exact spineNZ_wembExpr W laws hWl (Expr.comp (readAll t) c) ℓ _ (n + 1)

/-! ### The kernels of the passed states along `wemb` -/

omit W in
/-- The kernel at a layer depends on the layer and the states only up to recasting the words. -/
theorem layerK0_heq {R' : RecordDatum L} (laws' : R'.Laws) {a b a' b' : List (Fin R'.letters)}
    (e : Expr R'.signature a b) (e' : Expr R'.signature a' b') (ha : a = a') (hb : b = b') (he : HEq e e')
    (x x' : R'.Reg × WordIdx R'.letterDim a → L.K) :
    R'.layerK0 laws' e x x' = R'.layerK0 laws' e'
      (cast (congrArg (fun w => R'.Reg × WordIdx R'.letterDim w → L.K) ha) x)
      (cast (congrArg (fun w => R'.Reg × WordIdx R'.letterDim w → L.K) ha) x') := by
  subst ha hb
  cases he
  rfl

omit W in
/-- A cast state reads the state at the cast index. -/
theorem cast_state_apply {R' : RecordDatum L} {a a' : List (Fin R'.letters)} (h : a = a')
    (f : R'.Reg × WordIdx R'.letterDim a → L.K) (p : R'.Reg × WordIdx R'.letterDim a') :
    cast (congrArg (fun w => R'.Reg × WordIdx R'.letterDim w → L.K) h) f p =
      f (p.1, cast (congrArg (WordIdx R'.letterDim) h.symm) p.2) := by
  subst h
  rfl

/-- The image of a layer `1_l ⊗ X ⊗ 1_r` is the layer of the image of `X`. -/
theorem wembExpr_layer_heq (l r : List (Fin R.letters)) {u₀ v₀ : List (Fin R.letters)}
    (X : Expr R.signature u₀ v₀) :
    HEq (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)))
      (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W X)) (Expr.id (r.map wemb))) := by
  apply Expr.heq_of_skel_eq
  simp only [skel_wembExpr, Expr.skel, ExprSkel.map]

/-- The coordinates of a concatenation of old letters in `R⁺`, read back in `R`. -/
theorem wordEquiv_symm_cast_append (v v' : List (Fin R.letters))
    (z : WordIdx (R.adjoinWire W).letterDim (v.map wemb ++ v'.map wemb)) :
    (W.wordEquiv (v ++ v')).symm (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) (List.map_append ..).symm) z) =
      (appendEquiv R.letterDim v v').symm
        ((W.wordEquiv v).symm (appendEquiv (R.adjoinWire W).letterDim (v.map wemb) (v'.map wemb) z).1,
          (W.wordEquiv v').symm (appendEquiv (R.adjoinWire W).letterDim (v.map wemb) (v'.map wemb) z).2) := by
  rw [Equiv.eq_symm_apply]
  exact wordEquiv_symm_append v v' z

omit W in
/-- Splitting a cast index of a concatenation casts the left part. -/
theorem appendEquiv_cast_left {R' : RecordDatum L} {A A' : List (Fin R'.letters)} (h : A' = A)
    (r : List (Fin R'.letters)) (p : WordIdx R'.letterDim A') (c : WordIdx R'.letterDim r) :
    appendEquiv R'.letterDim A r (cast (congrArg (fun w => WordIdx R'.letterDim (w ++ r)) h)
        ((appendEquiv R'.letterDim A' r).symm (p, c))) =
      (cast (congrArg (WordIdx R'.letterDim) h) p, c) := by
  subst h
  simp

/-- The coordinates of a layer word of old letters in `R⁺`, read back in `R`. -/
theorem wEq_symm_cast_layer (l u r : List (Fin R.letters)) (q : R.Reg)
    (a : WordIdx (R.adjoinWire W).letterDim (l.map wemb)) (b : WordIdx (R.adjoinWire W).letterDim (u.map wemb))
    (c : WordIdx (R.adjoinWire W).letterDim (r.map wemb)) (h : ((l ++ u) ++ r).map wemb =
      (l.map wemb ++ u.map wemb) ++ r.map wemb) :
    (wEq W ((l ++ u) ++ r)).symm (q, cast (congrArg (WordIdx (R.adjoinWire W).letterDim) h.symm)
        ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb ++ u.map wemb) (r.map wemb)).symm
          ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb) (u.map wemb)).symm (a, b), c))) =
      (q, (appendEquiv R.letterDim (l ++ u) r).symm
        ((appendEquiv R.letterDim l u).symm ((W.wordEquiv l).symm a, (W.wordEquiv u).symm b),
          (W.wordEquiv r).symm c)) := by
  have h₁ : l.map wemb ++ u.map wemb = (l ++ u).map wemb := (List.map_append ..).symm
  have hz : cast (congrArg (WordIdx (R.adjoinWire W).letterDim) h.symm)
        ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb ++ u.map wemb) (r.map wemb)).symm
          ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb) (u.map wemb)).symm (a, b), c)) =
      cast (congrArg (WordIdx (R.adjoinWire W).letterDim) (List.map_append ..).symm)
        (cast (congrArg (fun w => WordIdx (R.adjoinWire W).letterDim (w ++ r.map wemb)) h₁)
          ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb ++ u.map wemb) (r.map wemb)).symm
            ((appendEquiv (R.adjoinWire W).letterDim (l.map wemb) (u.map wemb)).symm (a, b), c))) := by
    rw [cast_cast]
  show (q, (W.wordEquiv ((l ++ u) ++ r)).symm _) = _
  rw [hz, wordEquiv_symm_cast_append, appendEquiv_cast_left h₁, wordEquiv_symm_cast_append]
  simp

/-- **The passed state of an image** is the passed state of the expression, the coordinates renumbered. -/
theorem passedState_wemb (laws : R.Laws) (hW : W.Laws) (l u r : List (Fin R.letters))
    (h : ((l ++ u) ++ r).map wemb = (l.map wemb ++ u.map wemb) ++ r.map wemb)
    (x : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    (R.adjoinWire W).passedState (adjoinWire_laws laws hW) (l.map wemb) (u.map wemb) (r.map wemb)
        (cast (congrArg (fun w => R.Reg × WordIdx (R.adjoinWire W).letterDim w → L.K) h)
          (x ∘ (wEq W ((l ++ u) ++ r)).symm)) =
      fun p => R.passedState laws l u r x
        ((W.wordEquiv l).symm p.1, (p.2.1.1, (W.wordEquiv u).symm p.2.1.2), (W.wordEquiv r).symm p.2.2) := by
  funext ⟨a, ⟨q, b⟩, c⟩
  simp only [passedState]
  congr 1
  rw [wordPassage_wemb laws hW l]
  simp only [Matrix.mulVec, dotProduct, passFirst, RefPassage.reindex, Matrix.of_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv ((Equiv.refl R.Reg).prodCongr ((W.wordEquiv l).symm.prodCongr (W.wordEquiv u).symm))
    _ _ fun ⟨q', a', b'⟩ => ?_
  have hc := cast_state_apply (R' := R.adjoinWire W) h (x ∘ (wEq W ((l ++ u) ++ r)).symm)
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  erw [hc]
  simp only [Function.comp_apply]
  rw [wEq_symm_cast_layer W l u r q' a' b' c h]
  simp [EmbeddingLike.apply_eq_iff_eq]

omit W in
/-- The reduced operator commutes with reindexing. -/
theorem reducedOperator_comp_equiv {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A']
    [Fintype B'] [Fintype C'] (t : A × B × C → ℂ) (ea : A' ≃ A) (eb : B' ≃ B) (ec : C' ≃ C) :
    Overlap.reducedOperator (fun p : A' × B' × C' => t (ea p.1, eb p.2.1, ec p.2.2)) =
      (Overlap.reducedOperator t).submatrix eb eb := by
  ext b b'
  simp only [Overlap.reducedOperator, Matrix.of_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv ea _ _ fun _ => rfl]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_equiv ec _ _ fun _ => rfl

omit W in
/-- The trace of a product is unchanged by reindexing both factors. -/
theorem trace_mul_submatrix_equiv {B B' : Type} [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B']
    (M N : Matrix B B ℂ) (e : B' ≃ B) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  rw [Matrix.submatrix_mul_equiv, Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **The kernel at a layer of an image** is the kernel at the layer of the expression. -/
theorem layerK0_wembExpr_layer (laws : R.Laws) (hW : W.Laws) (l r : List (Fin R.letters))
    {u₀ v₀ : List (Fin R.letters)} (X : Expr R.signature u₀ v₀)
    (x x' : R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r) → L.K) :
    (R.adjoinWire W).layerK0 (adjoinWire_laws laws hW)
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)))
        (x ∘ (wEq W ((l ++ u₀) ++ r)).symm) (x' ∘ (wEq W ((l ++ u₀) ++ r)).symm) =
      R.layerK0 laws (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) x x' := by
  have hu : ((l ++ u₀) ++ r).map wemb = (l.map wemb ++ u₀.map wemb) ++ r.map wemb := by simp
  have hv : ((l ++ v₀) ++ r).map wemb = (l.map wemb ++ v₀.map wemb) ++ r.map wemb := by simp
  rw [layerK0_heq _ _ (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W X)) (Expr.id (r.map wemb)))
    hu hv (wembExpr_layer_heq W l r X)]
  change Matrix.trace (Overlap.reducedOperator ((R.adjoinWire W).passedState (adjoinWire_laws laws hW)
        (l.map wemb) (u₀.map wemb) (r.map wemb) (cast (congrArg (fun w => R.Reg × WordIdx
          (R.adjoinWire W).letterDim w → L.K) hu) (x ∘ (wEq W ((l ++ u₀) ++ r)).symm))) *
      Overlap.reducedOperator ((R.adjoinWire W).passedState (adjoinWire_laws laws hW)
        (l.map wemb) (u₀.map wemb) (r.map wemb) (cast (congrArg (fun w => R.Reg × WordIdx
          (R.adjoinWire W).letterDim w → L.K) hu) (x' ∘ (wEq W ((l ++ u₀) ++ r)).symm)))) =
    Matrix.trace (Overlap.reducedOperator (R.passedState laws l u₀ r x) *
      Overlap.reducedOperator (R.passedState laws l u₀ r x'))
  rw [passedState_wemb W laws hW l u₀ r hu x, passedState_wemb W laws hW l u₀ r hu x']
  erw [reducedOperator_comp_equiv (R.passedState laws l u₀ r x) (W.wordEquiv l).symm
      ((Equiv.refl R.Reg).prodCongr (W.wordEquiv u₀).symm) (W.wordEquiv r).symm,
    reducedOperator_comp_equiv (R.passedState laws l u₀ r x') (W.wordEquiv l).symm
      ((Equiv.refl R.Reg).prodCongr (W.wordEquiv u₀).symm) (W.wordEquiv r).symm,
    trace_mul_submatrix_equiv]

/-- **The kernels along a cap system of an image** are those of the cap system, the states renumbered. -/
theorem spineK0_wembExpr_capSystem (laws : R.Laws) (hW : W.Laws) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount c) (x x' : R.Reg × WordIdx R.letterDim w → L.K) (j : ℕ),
      (R.adjoinWire W).spineK0 (adjoinWire_laws laws hW) (wembExpr W c) (wembLabels W c ℓ) (x ∘ (wEq W w).symm)
          (wembLabels W c ℓ') (x' ∘ (wEq W w).symm) j =
        R.spineK0 laws c ℓ x ℓ' x' j := by
  induction hc with
  | done => intro ℓ ℓ' x x' j; cases j <;> rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ ℓ' x x' j
    cases j with
    | zero =>
      exact congrArg nnPart (layerK0_wembExpr_layer W laws hW l r _ x x')
    | succ j =>
      let m := Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)
      change (R.adjoinWire W).spineK0 (adjoinWire_laws laws hW) (wembExpr W rest) (wembLabels W rest ℓ.2.2)
          ((R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W m) (wembExpr W rest)
            (wembLabels W (Expr.comp m rest) ℓ) (x ∘ (wEq W _).symm)) (wembLabels W rest ℓ'.2.2)
          ((R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W m) (wembExpr W rest)
            (wembLabels W (Expr.comp m rest) ℓ') (x' ∘ (wEq W _).symm)) j = _
      rw [spineNext_wembExpr W laws hW, spineNext_wembExpr W laws hW]
      exact ih ℓ.2.2 ℓ'.2.2 _ _ j

/-- **The kernels along a record expression of an image** after its tree state are those of the expression. -/
theorem spineK0_wembExpr_comp (laws : R.Laws) (hW : W.Laws) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (x x' : R.Reg × WordIdx R.letterDim [] → L.K)
    (j : ℕ) :
    (R.adjoinWire W).spineK0 (adjoinWire_laws laws hW) (wembExpr W (Expr.comp m c))
        (wembLabels W (Expr.comp m c) ℓ) (x ∘ (wEq W []).symm) (wembLabels W (Expr.comp m c) ℓ')
        (x' ∘ (wEq W []).symm) (j + 1) =
      R.spineK0 laws (Expr.comp m c) ℓ x ℓ' x' (j + 1) := by
  change (R.adjoinWire W).spineK0 (adjoinWire_laws laws hW) (wembExpr W c) (wembLabels W c ℓ.2.2)
      ((R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W m) (wembExpr W c)
        (wembLabels W (Expr.comp m c) ℓ) (x ∘ (wEq W []).symm)) (wembLabels W c ℓ'.2.2)
      ((R.adjoinWire W).spineNext (adjoinWire_laws laws hW) (wembExpr W m) (wembExpr W c)
        (wembLabels W (Expr.comp m c) ℓ') (x' ∘ (wEq W []).symm)) j = _
  rw [spineNext_wembExpr W laws hW, spineNext_wembExpr W laws hW]
  exact spineK0_wembExpr_capSystem W laws hW hc ℓ.2.2 ℓ'.2.2 _ _ j

/-! ### The kernel test at the root -/

/-- **The kernel test at the root from the one at the images** (for Lemma 15.23): a program deciding at `R⁺`, on
the images of the shaped inputs whose caps satisfy `P`, whether the kernel of the two passed states before a cap at the
root does not vanish, composed with the renumbering of the token word, decides the same at `R` on the shaped
inputs. -/
theorem exists_kernelProgram_of_wemb (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding d))) BB)
    (hkp : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ ℓ' : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c))
          (j : ℕ), j < (R.adjoinWire W).capCount c → (R.adjoinWire W).topLabel _ ℓ = 1 →
          (R.adjoinWire W).topLabel _ ℓ' = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1 →
          (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
            ((R.adjoinWire W).rootStart s) (j + 1)) →
          (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ'
            ((R.adjoinWire W).rootStart s) (j + 1)) →
          (kp.run ((j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)), Expr.encode code hr _ ℓ') =
              true ↔
            (∑ s, ∑ s', (R.adjoinWire W).spineK0 (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
              ((R.adjoinWire W).rootStart s) ℓ' ((R.adjoinWire W).rootStart s') (j + 1)) ≠ 0)) :
    ∃ kp' : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding d))) BB,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []),
        IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse P c →
        ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t) c)) (j : ℕ),
          j < R.capCount c → R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 →
          R.lastLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 → R.lastLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1 →
          (∃ s, R.spineNZ laws (Expr.comp (readAll t) c) ℓ (R.rootStart s) (j + 1)) →
          (∃ s, R.spineNZ laws (Expr.comp (readAll t) c) ℓ' (R.rootStart s) (j + 1)) →
          (kp'.run ((j, ((Expr.comp (readAll t) c).tokens, Expr.encode code (fun b => hr (wemb b)) _ ℓ)),
              Expr.encode code (fun b => hr (wemb b)) _ ℓ') = true ↔
            (∑ s, ∑ s', R.spineK0 laws (Expr.comp (readAll t) c) ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1)) ≠
              0) := by
  refine ⟨kp.comp ((wembInputProgram (R := R) d).mapFirst (listBitEncoding (finBitEncoding d))), ?_⟩
  intro w t c ht hc hn hP ℓ ℓ' j hj htop htop' hlast hlast' hnz hnz'
  have key := hkp (wembExpr W t) (wembExpr W c) (wembDom_wembExpr W laws P ht hc hn hP)
  rw [← wembExpr_readAll] at key
  have hnzW : ∀ ℓ₀ : Expr.Labels R.Perms R.readerCount (Expr.comp (readAll t) c),
      (∃ s, R.spineNZ laws (Expr.comp (readAll t) c) ℓ₀ (R.rootStart s) (j + 1)) →
      ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (wembExpr W (Expr.comp (readAll t) c))
        (wembLabels W (Expr.comp (readAll t) c) ℓ₀) ((R.adjoinWire W).rootStart s) (j + 1) := by
    rintro ℓ₀ ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [rootStart_adjoinWire]
    exact (spineNZ_wembExpr W laws hWl (Expr.comp (readAll t) c) ℓ₀ _ (j + 1)).mpr hs
  have h := key (wembLabels W (Expr.comp (readAll t) c) ℓ) (wembLabels W (Expr.comp (readAll t) c) ℓ') j
    (by rw [show (R.adjoinWire W).capCount (wembExpr W c) = R.capCount c from capCount_wembExpr W c]; exact hj)
    ((topLabel_wembExpr W (Expr.comp (readAll t) c) ℓ).trans htop)
    ((topLabel_wembExpr W (Expr.comp (readAll t) c) ℓ').trans htop')
    ((lastLab_wembExpr W (Expr.comp (readAll t) c) ℓ (j + 1)).trans hlast)
    ((lastLab_wembExpr W (Expr.comp (readAll t) c) ℓ' (j + 1)).trans hlast') (hnzW ℓ hnz) (hnzW ℓ' hnz')
  rw [Program.comp_run, Program.mapFirst_run, wembInputProgram_run]
  have htok := tokens_wembExpr W (Expr.comp (readAll t) c)
  have henc := encode_wembExpr W code hr (Expr.comp (readAll t) c) ℓ
  have henc' := encode_wembExpr W code hr (Expr.comp (readAll t) c) ℓ'
  refine (Iff.trans ?_ h).trans ?_
  · erw [htok, henc, henc']
  · simp only [rootStart_adjoinWire]
    erw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
      spineK0_wembExpr_comp W laws hWl (readAll t) hc ℓ ℓ' (R.rootStart s) (R.rootStart s') j]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
