module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocal
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalMix
public import SymPlGH.Evaluation.Odd.Record.BendingDensityCap

/-!
# One step of the local cap order

Lemmas 13.27 and 15.23. Along a cap system, the reduced operator
with a key is nonzero exactly when the spine state is (`spineMK_ne_zero_iff`), and its trace against the positive
matrix of the cap test vanishes unless the keys agree and the cap coupon at the labels of the test kills the
state (`trace_spineMK_spineGK_ne_zero_iff`). When every cap coupon of the cap system is natural (its term vanishes
off the label `1`, `CapsNatural`), a cap layer passes a state with the next comp label `1` exactly when all the
codes of its node are `1` and the cap coupon at the label `1` does not kill the state (`spineNext_cap_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The cap test of a cap layer at given labels**: the cap coupon at its labels does not kill the state. -/
def layerTest : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount _m → (R.Reg × WordIdx R.letterDim u → L.K) → Prop
  | _, _, .tensor (.tensor (.id l) X) (.id r), lab, x => R.growOp laws l r (R.termX laws X lab.2.1.2.2) *ᵥ x ≠ 0
  | _, _, _, _, _ => False

/-- **The cap test before the `j`-th layer at the labels `ℓ₁` of the test**, the state built at the labels `ℓ`. -/
def spineCapTest : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → Expr.Labels R.Perms R.readerCount c →
      (R.Reg × WordIdx R.letterDim u → L.K) → ℕ → Prop
  | _, _, .comp m _, _, ℓ₁, x, 0 => R.layerTest laws m ℓ₁.2.1 x
  | _, _, .comp m rest, ℓ, ℓ₁, x, j + 1 => spineCapTest rest ℓ.2.2 ℓ₁.2.2 (R.spineNext laws m rest ℓ x) j
  | _, _, _, _, _, _, _ => False

section CapSystem

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
  (hN : Fintype.card Λ * Finset.univ.sup (fun k : Fin R.signature.coupons =>
    Fintype.card (R.Reg × WordIdx R.letterDim (R.signature.input k))) ≤ N)

include hN in
/-- **The reduced operator with a key is nonzero exactly when the spine state is.** -/
theorem spineMK_ne_zero_iff {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ (κ : Λ) (ℓ : Expr.Labels R.Perms R.readerCount c)
      (x : R.Reg × WordIdx R.letterDim w → L.K),
      R.spineMK laws N κ c ℓ x j ≠ 0 ↔ R.spineNZ laws c ℓ x j := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj κ ℓ x
    cases j with
    | zero =>
      rw [R.spineMK_cap_zero laws hN κ k hk rest ℓ x]
      simp only [spineNZ]
      refine not_congr ?_
      rw [reducedOperator_eq_zero_iff, padState_eq_zero_iff]
      exact (keyState_eq_zero_iff () κ _).trans (R.passedState_eq_zero_iff laws l _ r x)
    | succ j =>
      simp only [spineMK, spineNZ]
      exact ih j (by simpa [capCount] using hj) κ _ _

open Classical in
include hN in
/-- The spine Gram matrix at a cap coupon at step `0` is the reduced operator of the padded keyed
    passed state. -/
theorem spineGK_cap_zero (κ₁ : Λ) {l r : List (Fin R.letters)} (k : Fin R.signature.coupons)
    (hk : R.signature.output k = []) (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)) :
    R.spineGK laws N κ₁ _ ℓ 0 =
      (padMap (embFin (R.card_capLayerK_le N k hN)) (keyMap (Κ := Unit) (fun _ => true)
        (fun κ : Λ => if κ = κ₁ then R.capMaps laws _ ℓ.2.1.2.1.2.2 else 0)))ᴴ *
      padMap (embFin (R.card_capLayerK_le N k hN)) (keyMap (Κ := Unit) (fun _ => true)
        (fun κ : Λ => if κ = κ₁ then R.capMaps laws _ ℓ.2.1.2.1.2.2 else 0)) := by
  have hfit := R.card_capLayerK_le N k hN
  simp only [spineGK, layerGK, hfit, dite_true]

include hN in
/-- **The trace test against the positive matrix of the cap test**: nonnegative, and nonzero exactly when the
keys agree and the cap coupon at the labels of the test does not kill the state. -/
theorem trace_spineMK_spineGK {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ (κ κ₁ : Λ) (ℓ ℓ₁ : Expr.Labels R.Perms R.readerCount c)
      (x : R.Reg × WordIdx R.letterDim w → L.K),
      0 ≤ (R.spineMK laws N κ c ℓ x j * R.spineGK laws N κ₁ c ℓ₁ j).trace ∧
      ((R.spineMK laws N κ c ℓ x j * R.spineGK laws N κ₁ c ℓ₁ j).trace ≠ 0 ↔
        κ = κ₁ ∧ R.spineCapTest laws c ℓ ℓ₁ x j) := by
  classical
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    intro j hj κ κ₁ ℓ ℓ₁ x
    cases j with
    | zero =>
      rw [R.spineMK_cap_zero laws hN κ k hk rest ℓ x, R.spineGK_cap_zero laws hN κ₁ k hk rest ℓ₁]
      refine ⟨trace_mul_nonneg_of_conjTranspose (isGram_reducedOperator _) _, ?_⟩
      rw [ne_eq, ← midApply_eq_zero_iff_pad, midApply_keyMap_eq_zero_iff]
      simp only [spineCapTest, layerTest, forall_const]
      have hg := R.growOp_mulVec_eq_zero_iff laws l r
        (R.termX laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ₁.2.1.2.1.2.2) x
      by_cases hκ : κ = κ₁
      · subst hκ
        simp only [↓reduceIte, true_and]
        exact not_congr hg.symm
      · simp only [hκ, ↓reduceIte, false_and, iff_false, not_not]
        funext p
        simp [midApply]
    | succ j =>
      simp only [spineMK, spineGK, spineCapTest]
      exact ih j (by simpa [capCount] using hj) κ κ₁ _ _ _

end CapSystem

/-! ### A cap layer with a natural cap coupon -/

section Layer

open Classical in
/-- **The value at the unit of a cap layer** `1_l ⊗ X ⊗ 1_r`: the grown coupon when the labels of the identities
are `1` and the tensor labels are the products, zero otherwise. -/
theorem termX_capLayer {l r u v : List (Fin R.letters)} (X : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r) : Expr R.signature (l ++ u ++ r) (l ++ v ++ r))) :
    R.termX laws (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ =
      if ℓ.2.1.1 * ℓ.2.2 = ℓ.1 ∧ ℓ.2.1.2.1 * R.topLabel X ℓ.2.1.2.2 = ℓ.2.1.1 ∧ (1 : R.Perms) = ℓ.2.1.2.1 ∧
          (1 : R.Perms) = ℓ.2.2 then R.growOp laws l r (R.termX laws X ℓ.2.1.2.2) else 0 := by
  obtain ⟨t0, ⟨t1, gl, lX⟩, gr⟩ := ℓ
  rw [R.atUnit_term_tensor laws, R.atUnit_term_tensor laws, R.atUnit_term_id laws, R.atUnit_term_id laws]
  have e1 : R.topLabel (Expr.tensor (Expr.id l) X) (t1, gl, lX) = t1 := rfl
  have e2 : R.topLabel (Expr.id (S := R.signature) r) gr = gr := rfl
  have e3 : R.topLabel (Expr.id (S := R.signature) l) gl = gl := rfl
  rw [e1, e2, e3]
  dsimp only
  by_cases h3 : (1 : R.Perms) = gl
  · subst h3
    by_cases h4 : (1 : R.Perms) = gr
    · subst h4
      by_cases h1 : t1 = t0
      · subst h1
        by_cases h2 : R.topLabel X lX = t1
        · subst h2
          simp [R.extendRight_one, R.loopMap_one, growOp]
        · simp [h2, R.extendRight_zero]
      · simp [h1]
    · simp [h4, R.loopMap_zero]
  · by_cases h1 : t1 * gr = t0 <;> by_cases h2 : gl * R.topLabel X lX = t1 <;>
      simp [h1, h2, h3, R.extendRight_zero]

end Layer

section LayerCodes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- The encoded labels of an expression with one coupon are the code of its top label. -/
theorem encode_of_arity_one {u v : List (Fin R.letters)} (X : Expr R.signature u v) (hX : Expr.arity X = 1)
    (lab : Expr.Labels R.Perms R.readerCount X) :
    Expr.encode code hr X lab = [code (R.topLabel X lab)] := by
  have hl := Expr.length_encode code hr X lab
  rw [hX] at hl
  have h0 := R.encode_getD_zero code hr X lab (code 1)
  match h : Expr.encode code hr X lab, hl with
  | [c], _ =>
    rw [h] at h0
    simp only [List.getD_cons_zero] at h0
    rw [h0]

/-- **The codes of the node of a cap layer**: the comp label, the five labels of the layer (the coupon carrying
one), and the top label of the rest. -/
theorem layerCodes_capLayer {l r u : List (Fin R.letters)} (X : Expr R.signature u []) (hX : Expr.arity X = 1)
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest)) (i : ℕ)
    (hi : i < 2 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r) :
      Expr R.signature (l ++ u ++ r) (l ++ [] ++ r))) :
    R.layerCodes code hr _ rest ℓ ⟨i, hi⟩ =
      [code ℓ.1, code ℓ.2.1.1, code ℓ.2.1.2.1.1, code ℓ.2.1.2.1.2.1, code (R.topLabel X ℓ.2.1.2.1.2.2),
        code ℓ.2.1.2.2, code (R.topLabel rest ℓ.2.2)].getD i (code 1) := by
  unfold layerCodes
  simp only [Expr.encode, encode_of_arity_one R code hr X hX]
  have h7 : i < 7 := by simp only [Expr.arity, hX] at hi; omega
  have hr0 := R.encode_getD_zero code hr rest ℓ.2.2 (code 1)
  simp only [List.getD_eq_getElem?_getD] at hr0
  interval_cases i <;> simp [hr0]

/-- The rest condition holds when the top label is `1`. -/
theorem restCond_of_topLabel {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.topLabel e ℓ = 1) : R.restCond e ℓ := by
  cases e with
  | id _ => exact h.symm
  | coupon _ => trivial
  | read _ => trivial
  | comp _ _ => trivial
  | tensor _ _ => trivial

open Classical in
/-- **A cap layer at the labels `1`** acts on a state by the cap coupon at its label grown at the gap. -/
theorem spineNext_capLayer_ones {l r u : List (Fin R.letters)} (X : Expr R.signature u []) (hX : Expr.arity X = 1)
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (hones : ∀ i, R.layerCodes code hr _ rest ℓ i = code 1)
    (y : R.Reg × WordIdx R.letterDim (l ++ u ++ r) → L.K) :
    R.spineNext laws _ rest ℓ y = R.growOp laws l r (R.termX laws X ℓ.2.1.2.1.2.2) *ᵥ y := by
  have hA : 2 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r) :
      Expr R.signature (l ++ u ++ r) (l ++ [] ++ r)) = 7 := by simp only [Expr.arity, hX]
  have hc : ∀ (i : ℕ) (hi : i < 7), [code ℓ.1, code ℓ.2.1.1, code ℓ.2.1.2.1.1, code ℓ.2.1.2.1.2.1,
      code (R.topLabel X ℓ.2.1.2.1.2.2), code ℓ.2.1.2.2, code (R.topLabel rest ℓ.2.2)].getD i (code 1) = code 1 :=
    fun i hi => (R.layerCodes_capLayer code hr X hX rest ℓ i (by omega)).symm.trans (hones _)
  have e0 := code.injective (hc 0 (by omega))
  have e1 := code.injective (hc 1 (by omega))
  have e2 := code.injective (hc 2 (by omega))
  have e3 := code.injective (hc 3 (by omega))
  have e4 := code.injective (hc 4 (by omega))
  have e5 := code.injective (hc 5 (by omega))
  have e6 := code.injective (hc 6 (by omega))
  unfold spineNext LayerCond
  have hrest := R.restCond_of_topLabel rest ℓ.2.2 e6
  have hcond : R.topLabel rest ℓ.2.2 * R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ.2.1 = ℓ.1 := by
    change R.topLabel rest ℓ.2.2 * ℓ.2.1.1 = ℓ.1
    rw [e6, e1, e0, one_mul]
  simp only [hcond, hrest, and_self, ↓reduceIte]
  rw [R.termX_capLayer laws X ℓ.2.1]
  simp only [e1, e2, e3, e4, e5, mul_one, and_self, ↓reduceIte]

open Classical in
/-- **A natural cap layer passing a state with the next comp label `1`** has all the codes of its node `1`. -/
theorem layerCodes_ones_of_spineNext {l r u : List (Fin R.letters)} (X : Expr R.signature u [])
    (hX : Expr.arity X = 1) (hnat : ∀ lab, R.termX laws X lab ≠ 0 → R.topLabel X lab = 1)
    {w : List (Fin R.letters)} (rest : Expr R.signature (l ++ [] ++ r) w)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (y : R.Reg × WordIdx R.letterDim (l ++ u ++ r) → L.K) (h : R.spineNext laws _ rest ℓ y ≠ 0)
    (htop : R.topLabel rest ℓ.2.2 = 1) : ∀ i, R.layerCodes code hr _ rest ℓ i = code 1 := by
  unfold spineNext LayerCond at h
  split_ifs at h with hc
  · rw [R.termX_capLayer laws X ℓ.2.1] at h
    split_ifs at h with hL
    · obtain ⟨h1, h2, h3, h4⟩ := hL
      have hXne : R.termX laws X ℓ.2.1.2.1.2.2 ≠ 0 := by
        intro h0
        rw [h0, R.growOp_zero laws, Matrix.zero_mulVec] at h
        exact h rfl
      have e4 := hnat _ hXne
      have e2 : ℓ.2.1.2.1.1 = 1 := by rw [← h2, ← h3, e4, one_mul]
      have e1 : ℓ.2.1.1 = 1 := by rw [← h1, e2, ← h4, one_mul]
      have e0 : ℓ.1 = 1 := by
        have := hc.1
        change R.topLabel rest ℓ.2.2 * ℓ.2.1.1 = ℓ.1 at this
        rw [htop, e1, one_mul] at this
        exact this.symm
      intro ⟨i, hi⟩
      rw [R.layerCodes_capLayer code hr X hX rest ℓ i hi]
      have h7 : i < 7 := by simp only [Expr.arity, hX] at hi; omega
      interval_cases i <;> simp [e0, e1, e2, ← h3, e4, ← h4, htop]
    · exact absurd (by simp) h
  · exact absurd (by simp) h

end LayerCodes

/-! ### The step along a natural cap system -/

/-- **The cap coupons of a cap system are natural** (they carry one label, and their term vanishes off the label
`1`). -/
def CapsNatural : ∀ {u v : List (Fin R.letters)} (_c : Expr R.signature u v), Prop
  | _, _, .comp (.tensor (.tensor (.id _) X) (.id _)) rest =>
      (Expr.arity X = 1 ∧ ∀ lab, R.termX laws X lab ≠ 0 → R.topLabel X lab = 1) ∧ CapsNatural rest
  | _, _, _ => True

section Chain

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- All the codes of the node before the `j`-th layer are `1`. -/
def nodeOnes : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → ℕ → Prop
  | _, _, .comp m rest, ℓ, 0 => ∀ i, R.layerCodes code hr m rest ℓ i = code 1
  | _, _, .comp _ rest, ℓ, j + 1 => nodeOnes rest ℓ.2.2 j
  | _, _, _, _, _ => False

/-- The comp label after the `j`-th layer is `1`. -/
def nextTopOne : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → ℕ → Prop
  | _, _, .comp _ rest, ℓ, 0 => R.topLabel rest ℓ.2.2 = 1
  | _, _, .comp _ rest, ℓ, j + 1 => nextTopOne rest ℓ.2.2 j
  | _, _, _, _, _ => False

/-- **One cap of a natural cap system**: at labels `ℓ₁` whose node before the `j`-th layer has all codes `1`,
a labelling `ℓ'` passes the `j`-th cap with the next comp label `1` exactly when its codes at that node are those
of `ℓ₁` and the cap coupon at the labels of `ℓ₁` does not kill its state. -/
theorem spinePass_iff_capTest {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) :
    ∀ j < R.capCount c, ∀ (ℓ' ℓ₁ : Expr.Labels R.Perms R.readerCount c)
      (x x₁ : R.Reg × WordIdx R.letterDim w → L.K), R.nodeOnes code hr c ℓ₁ j →
      (R.spinePass laws c ℓ' x j ∧ R.nextTopOne c ℓ' j ↔
        R.spineCodesEq laws code hr c ℓ' x ℓ₁ x₁ j ∧ R.spineCapTest laws c ℓ' ℓ₁ x j) := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    obtain ⟨⟨hX1, hXn⟩, hrest⟩ := hnat
    intro j hj ℓ' ℓ₁ x x₁ hones
    cases j with
    | zero =>
      simp only [nodeOnes] at hones
      simp only [spinePass, nextTopOne, spineCodesEq, spineCapTest, layerTest]
      constructor
      · rintro ⟨h1, h2⟩
        have hcodes : R.layerCodes code hr _ rest ℓ' = R.layerCodes code hr _ rest ℓ₁ := by
          funext i
          rw [R.layerCodes_ones_of_spineNext laws code hr _ hX1 hXn rest ℓ' x h1 h2 i, hones i]
        refine ⟨hcodes, ?_⟩
        rw [← R.spineNext_capLayer_ones laws code hr _ hX1 rest ℓ₁ hones x,
          ← R.spineNext_congr laws code hr _ rest ℓ' ℓ₁ hcodes x]
        exact h1
      · rintro ⟨hcodes, h2⟩
        refine ⟨?_, ?_⟩
        · rw [R.spineNext_congr laws code hr _ rest ℓ' ℓ₁ hcodes x,
            R.spineNext_capLayer_ones laws code hr _ hX1 rest ℓ₁ hones x]
          exact h2
        · have h3 := (R.labels_of_layerCodes code hr _ rest ℓ' ℓ₁ hcodes).2.2
          rw [h3]
          have h6 := (R.layerCodes_capLayer code hr _ hX1 rest ℓ₁ 6 (by simp only [Expr.arity, hX1]; omega)).symm.trans
            (hones _)
          exact code.injective h6
    | succ j =>
      simp only [nodeOnes] at hones
      simp only [spinePass, nextTopOne, spineCodesEq, spineCapTest]
      exact ih hrest j (by simpa [capCount] using hj) _ _ _ _ hones

/-- **A natural cap passing a state with the next comp label `1` has all codes of its node `1`.** -/
theorem nodeOnes_of_spinePass {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) :
    ∀ j < R.capCount c, ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim w → L.K),
      R.spinePass laws c ℓ x j → R.nextTopOne c ℓ j → R.nodeOnes code hr c ℓ j := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    obtain ⟨⟨hX1, hXn⟩, hrest⟩ := hnat
    intro j hj ℓ x h1 h2
    cases j with
    | zero =>
      simp only [spinePass, nextTopOne] at h1 h2
      simp only [nodeOnes]
      exact R.layerCodes_ones_of_spineNext laws code hr _ hX1 hXn rest ℓ x h1 h2
    | succ j =>
      simp only [spinePass, nextTopOne, nodeOnes] at h1 h2 ⊢
      exact ih hrest j (by simpa [capCount] using hj) _ _ h1 h2

/-- **Whether the spine before the `j`-th layer is nonzero is determined by the labels up to the comp label of that
node.** -/
theorem spineNZ_local : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    (∀ i ≤ R.spineOffset c j, (Expr.encode code hr c ℓ).getD i (code 1) =
      (Expr.encode code hr c ℓ').getD i (code 1)) →
    (R.spineNZ laws c ℓ x j ↔ R.spineNZ laws c ℓ' x j)
  | _, _, c, _, _, _, 0, _ => by cases c <;> exact Iff.rfl
  | _, _, .comp m rest, ℓ, ℓ', x, j + 1, h => by
    have hL : R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ' := by
      funext i
      unfold layerCodes
      exact h i.val (by simp only [spineOffset]; have := i.isLt; omega)
    simp only [spineNZ]
    rw [R.spineNext_congr laws code hr m rest ℓ ℓ' hL x]
    refine spineNZ_local rest ℓ.2.2 ℓ'.2.2 _ j fun i hi => ?_
    have := h (Expr.arity m + i + 1) (by simp only [spineOffset]; omega)
    rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
      Expr.length_encode, Nat.add_sub_cancel_left] at this
    exact this
  | _, _, .coupon _, _, _, _, _ + 1, _ => Iff.rfl
  | _, _, .id _, _, _, _, _ + 1, _ => Iff.rfl
  | _, _, .read _, _, _, _, _ + 1, _ => Iff.rfl
  | _, _, .tensor _ _, _, _, _, _ + 1, _ => Iff.rfl

/-- **The cap test before the `j`-th layer depends, through the state, only on the labels up to the comp label of
that node.** -/
theorem spineCapTest_local : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ ℓ' ℓ₁ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    (∀ i ≤ R.spineOffset c j, (Expr.encode code hr c ℓ).getD i (code 1) =
      (Expr.encode code hr c ℓ').getD i (code 1)) →
    (R.spineCapTest laws c ℓ ℓ₁ x j ↔ R.spineCapTest laws c ℓ' ℓ₁ x j)
  | _, _, .comp _ _, _, _, _, _, 0, _ => Iff.rfl
  | _, _, .comp m rest, ℓ, ℓ', ℓ₁, x, j + 1, h => by
    have hL : R.layerCodes code hr m rest ℓ = R.layerCodes code hr m rest ℓ' := by
      funext i
      unfold layerCodes
      exact h i.val (by simp only [spineOffset]; have := i.isLt; omega)
    simp only [spineCapTest]
    rw [R.spineNext_congr laws code hr m rest ℓ ℓ' hL x]
    refine spineCapTest_local rest ℓ.2.2 ℓ'.2.2 ℓ₁.2.2 _ j fun i hi => ?_
    have := h (Expr.arity m + i + 1) (by simp only [spineOffset]; omega)
    rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
      List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
      Expr.length_encode, Nat.add_sub_cancel_left] at this
    exact this
  | _, _, .coupon _, _, _, _, _, _, _ => Iff.rfl
  | _, _, .id _, _, _, _, _, _, _ => Iff.rfl
  | _, _, .read _, _, _, _, _, _, _ => Iff.rfl
  | _, _, .tensor _ _, _, _, _, _, _, _ => Iff.rfl

/-- The cap test along the spine gives the nonvanishing of the spine states, for a cap system. -/
theorem spineNZ_of_spineCapTest {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (j : ℕ) (ℓ ℓ₁ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim w → L.K),
      R.spineCapTest laws c ℓ ℓ₁ x j → R.spineNZ laws c ℓ x j := by
  induction hc with
  | done => intro j ℓ ℓ₁ x h; cases j <;> simp [spineCapTest] at h
  | @cap l r k hk rest _ ih =>
    intro j ℓ ℓ₁ x h
    cases j with
    | zero =>
      simp only [spineNZ]
      rintro rfl
      simp only [spineCapTest, layerTest] at h
      exact h (Matrix.mulVec_zero _)
    | succ j =>
      simp only [spineCapTest] at h
      simp only [spineNZ]
      exact ih j _ _ _ h

end Chain

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
