module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelRoot

@[expose] public section

attribute [local simp] Function.swap

/-!
# The support after the last arc of the local cap order

See Section 15.

At the last cap the prefix and the window of the cap cover every label of the record expression
(`arity_capSystem_last`), so the last cap test reads complete labels, those of the tuple of legs. The state after the
last cap, started at a column of `L_h`, is the value at the unit of the record expression applied to that column
(`spinePass_last_iff`). With the root carrying `1` (`σ = π_1^*`) the value is `L_γ`, `γ` central, the record is `ζ(γ)`,
and `γ h ≠ 0` exactly when `ζ(γ) ≠ 0`: one way by `ζ(γ) = ζ(γ h)`, the other by the scalar assertion at the root
applied to `γ^* γ` and positivity (`recordOf_ne_zero_iff_state`). Conversely a nonzero record has consistent labels
(root `1`, natural cap coupons and identities `1`), so its cap node carries the codes `1` and the last cap test passes.
Hence the support after the last arc is the support of the block record (`capSupport_last`); without caps it is so
by the definition of the tree support.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}

/-! ### Squared norms and closed values -/

include laws in
/-- **A sum of squared norms with one nonzero vector is nonzero.** -/
theorem sum_normSqL_ne_zero {ι V : Type} [Fintype ι] [Fintype V] (v : ι → V → L.K) {r : ι} (hr : v r ≠ 0) :
    ∑ s, R.normSqL (v s) ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q, v r q ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (funext h)
  intro h0
  have h2 : ∑ s, ∑ q', Complex.normSq (L.complexEmbedding (v s q')) = 0 := by
    have h3 := congrArg (fun z => (L.complexEmbedding z).re) h0
    simp only [map_sum, emb_normSqL laws, map_zero, Complex.zero_re, Complex.re_sum] at h3
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    Finset.sum_nonneg fun q' _ => Complex.normSq_nonneg (L.complexEmbedding (v s q'))).mp h2 r (Finset.mem_univ _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ =>
    Complex.normSq_nonneg (L.complexEmbedding (v r q'))).mp h4 q (Finset.mem_univ _)
  rw [Complex.normSq_eq_zero, map_eq_zero_iff _ L.complexEmbedding.injective] at h5
  exact hq h5

/-- **The record at root `1` is nonzero exactly when the value of the expression is nonzero on some column of
`L_h`** (for Lemma 15.23): the value is `L_γ` with `γ` central, the record is `ζ(γ)`, and `γ h = 0` forces
`ζ(γ) = ζ(γ h) = 0`; conversely a nonzero column makes the squared norms nonzero, so `ζ(γ^* γ) = |ζ(γ)|^2 ≠ 0`. -/
theorem recordOf_ne_zero_iff_state (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) (htop : R.topLabel e ℓ = 1) :
    R.recordOf laws e ℓ ≠ 0 ↔ ∃ r, R.termX laws e ℓ *ᵥ R.rootStart r ≠ 0 := by
  have hγc := isCentral_closedVec laws e ℓ htop
  have hrec : R.recordOf laws e ℓ = ∑ i, R.reading i * R.closedVec laws e ℓ i := by
    rw [R.recordOf_eq_weight laws]
    change ∑ s, R.closedVec laws e ℓ s * R.rootWeight s = _
    rw [R.rootWeight_sum laws, centralExpect_of_isCentral laws _ hγc]
    unfold readOf
    rw [laws.reading_mul _ _ hγc laws.root_central, laws.reading_root, mul_one]
  have hstate : ∀ r, R.termX laws e ℓ *ᵥ R.rootStart r =
      fun p => R.leftMul (R.prod (R.closedVec laws e ℓ) R.root) p.1 r := by
    intro r
    funext p
    rw [termX_closed_eq laws e ℓ, ← leftMul_mul_leftMul laws]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, rootStart, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_unique]
  rw [hrec]
  constructor
  · intro hζ
    by_contra hall
    push Not at hall
    have h0 : R.prod (R.closedVec laws e ℓ) R.root = 0 := by
      have hL : R.leftMul (R.prod (R.closedVec laws e ℓ) R.root) = 0 := by
        ext i r
        have := congrFun (hall r) (i, ())
        rw [hstate r] at this
        exact this
      rw [← leftMul_mulVec_unit laws (R.prod (R.closedVec laws e ℓ) R.root), hL, Matrix.zero_mulVec]
    apply hζ
    rw [← mul_one (∑ i, R.reading i * R.closedVec laws e ℓ i), ← laws.reading_root,
      ← laws.reading_mul _ _ hγc laws.root_central, h0]
    simp
  · rintro ⟨r, hr⟩
    have hsum := sum_normSqL_rootTerm R hRS hself (RootTermR.term (R := R) (laws := laws) e ℓ)
    have hne := R.sum_normSqL_ne_zero (laws := laws) (fun s => R.termX laws e ℓ *ᵥ R.rootStart s) hr
    rw [hsum] at hne
    have hg : ∑ i, R.reading i * R.gramValue (R.termX laws e ℓ) i ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hgram : R.gramValue (R.termX laws e ℓ) =
        R.prod (R.star (R.closedVec laws e ℓ)) (R.closedVec laws e ℓ) := by
      have hW := (RootTermR.term (R := R) (laws := laws) e ℓ).rightLin
      have h1 : R.leftMul (R.gramValue (R.termX laws e ℓ)) =
          R.leftMul (R.prod (R.star (R.closedVec laws e ℓ)) (R.closedVec laws e ℓ)) := by
        ext i b
        rw [← R.adj_mul_eq_leftMul_gramValue laws hW i b, ← leftMul_mul_leftMul laws, ← adj_leftMul' laws,
          termX_closed_eq laws e ℓ]
        simp only [RecordDatum.adj, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.transpose_apply,
          Fintype.sum_prod_type, Fintype.sum_unique]
      rw [← leftMul_mulVec_unit laws (R.gramValue (R.termX laws e ℓ)), h1, leftMul_mulVec_unit laws]
    intro hζ
    apply hg
    rw [hgram, laws.reading_mul _ _ (R.star_central laws hγc) hγc, hζ, mul_zero]

/-! ### The chain after the last cap -/

/-- **The state after the last cap is the value of the record expression** on the state at the root. -/
theorem spinePass_last_iff {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ {u : List (Fin R.letters)} (m : Expr R.signature u w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
      (x : R.Reg × WordIdx R.letterDim u → L.K),
      R.spinePass laws (Expr.comp m c) ℓ x (R.capCount c) ↔ R.termX laws (Expr.comp m c) ℓ *ᵥ x ≠ 0 := by
  induction hc with
  | done =>
    intro u m ℓ x
    show R.spineNext laws m (Expr.id []) ℓ x ≠ 0 ↔ _
    rw [R.atUnit_term_comp laws, R.atUnit_term_id laws]
    simp only [spineNext, LayerCond, restCond]
    by_cases h1 : R.topLabel (Expr.id (S := R.signature) []) ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 <;>
      by_cases h2 : (1 : R.Perms) = ℓ.2.2 <;> simp [h1, h2]
  | @cap l r k hk rest hrest ih =>
    intro u m ℓ x
    show R.spinePass laws (Expr.comp _ rest) ℓ.2.2 (R.spineNext laws m _ ℓ x) (R.capCount rest) ↔ _
    rw [ih, R.atUnit_term_comp laws m _ ℓ]
    simp only [spineNext, LayerCond, restCond, and_true]
    split_ifs <;> simp [Matrix.mulVec_mulVec]

/-- **A cap system without caps reads `1` at its top** when its final label condition holds. -/
theorem topLabel_of_restCond_count_zero {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (h0 : R.capCount c = 0) (g : Expr.Labels R.Perms R.readerCount c) (h : R.restCond c g) : R.topLabel c g = 1 := by
  cases hc with
  | done => exact (show (1 : R.Perms) = g from h).symm
  | cap _ _ _ _ => simp [capCount] at h0

/-- **A cap system without caps has one label.** -/
theorem arity_of_count_zero {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (h0 : R.capCount c = 0) : Expr.arity c = 1 := by
  cases hc with
  | done => rfl
  | cap _ _ _ _ => simp [capCount] at h0

/-- At the last cap the comp label after the cap layer is that of the final identity, `1` when the cap passes. -/
theorem nextTopOne_of_spinePass_last {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j, j + 1 = R.capCount c → ∀ (ℓ : Expr.Labels R.Perms R.readerCount c)
      (x : R.Reg × WordIdx R.letterDim w → L.K), R.spinePass laws c ℓ x j → R.nextTopOne c ℓ j := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest hrest ih =>
    intro j hj ℓ x h
    cases j with
    | zero =>
      have h0 : R.capCount rest = 0 := by simp only [capCount] at hj; omega
      have hcond : R.LayerCond _ rest ℓ := by
        by_contra hn
        apply h
        show R.spineNext laws _ rest ℓ x = 0
        unfold spineNext
        simp only [hn, ↓reduceIte]
      exact R.topLabel_of_restCond_count_zero hrest h0 ℓ.2.2 hcond.2
    | succ j =>
      simp only [spinePass, nextTopOne] at h ⊢
      exact ih j (by simp only [capCount] at hj; omega) _ _ h

/-- **At the last cap the window ends the labels**: the arity of a cap system is the offset of its last node plus
the seven labels of that node. -/
theorem arity_capSystem_last {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j, j + 1 = R.capCount c → Expr.arity c = R.spineOffset c j + 7 := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest hrest ih =>
    have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
      (R.labels_cast_coupon k [] hk).2
    have hLa : Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) = 5 := by
      simp only [Expr.arity, hX]
    intro j hj
    cases j with
    | zero =>
      have h0 : R.capCount rest = 0 := by simp only [capCount] at hj; omega
      show 1 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) + Expr.arity rest = 0 + 7
      rw [hLa, R.arity_of_count_zero hrest h0]
    | succ j =>
      have ih' := ih j (by simp only [capCount] at hj; omega)
      show 1 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) + Expr.arity rest =
          1 + Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) + R.spineOffset rest j + 7
      rw [ih']
      omega

/-! ### The last arc -/

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

open Classical in
/-- **The block record is nonzero** exactly at the legs of labels with a nonzero record. -/
theorem blockRecord_record_ne_zero_iff (e : Expr R.signature [] []) (t : Fin (R.legArity laws CL e) → Fin q) :
    blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) t ≠ 0 ↔
      ∃ ℓ, Decodes (CL.termWidth e) (CL.termBlocks code e) (Expr.codeTuple code hr e ℓ) t ∧
        R.recordOf laws e ℓ ≠ 0 := by
  rw [R.blockRecord_tupleRecord_eq_sum code hr CL e]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    refine h (Finset.sum_eq_zero fun ℓ _ => ?_)
    split_ifs with hd
    · exact hall ℓ hd
    · rfl
  · rintro ⟨ℓ, hd, hrec⟩
    rw [Finset.sum_eq_single ℓ]
    · simp only [hd, ↓reduceIte]
      exact hrec
    · intro ℓ' _ hne
      split_ifs with hd'
      · exact absurd (Expr.codeTuple_injective code hr e (Decodes.unique (CL.termBlocks_injective code e) hd' hd)) hne
      · rfl
    · simp

/-- **The last cap test passes exactly on the support of the block record** (for Lemma 15.23). -/
theorem trace_capMLoc_capGLoc_last_iff (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) {j : ℕ} (hjc : j + 1 = R.capCount c)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) :
    (R.capMLoc code hr CL (Expr.comp m c) j t * R.capGLoc code hr CL (Expr.comp m c) j).trace ≠ 0 ↔
      blockRecord (CL.termWidth (Expr.comp m c)) (CL.termBlocks code (Expr.comp m c))
        (Expr.tupleRecord code (R.recordOf laws (Expr.comp m c))) t ≠ 0 := by
  have hj0 : j < R.capCount c := by omega
  obtain ⟨_, -, -, hkind⟩ := R.capSystem_positions hc j hj0
  have hpre : R.capPre (Expr.comp m c) j = 1 + Expr.arity m + R.spineOffset c j + 1 := rfl
  have har : Expr.arity (Expr.comp m c) = 1 + Expr.arity m + R.spineOffset c j + 7 := by
    show 1 + Expr.arity m + Expr.arity c = _
    rw [R.arity_capSystem_last hc j hjc]
    omega
  have hshift := R.encode_comp_getD_shift code hr m c
  have hkindE : ∀ i < 7, ∀ h : 1 + Expr.arity m + R.spineOffset c j + i < Expr.arity (Expr.comp m c),
      Expr.kindAt (Expr.comp m c) ⟨_, h⟩ = 0 := fun i hi h => by
    have := R.kindAt_comp_shift m c (R.spineOffset c j + i) (by omega) (hkind i hi)
    simpa only [Nat.add_assoc] using this
  have hcode : ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (p : ℕ)
      (hp : p < Expr.arity (Expr.comp m c)),
      (Expr.encode code hr _ ℓ).getD p (code 1) = Expr.codeTuple code hr _ ℓ ⟨p, hp⟩ :=
    fun ℓ p hp => R.getD_encode_eq_codeTuple code hr _ ℓ ⟨p, hp⟩
  rw [R.blockRecord_record_ne_zero_iff code hr CL]
  constructor
  · intro h
    obtain ⟨ℓ, ℓ₁, hℓ, hlast, htop, hℓ₁, hkey, s, hct⟩ :=
      (R.trace_capMLoc_capGLoc_ne_zero_iff code hr CL m hc j hj0 t).mp h
    have h1spec := R.capOnes_spec code hr hℓ₁
    obtain ⟨hn, hdec, -⟩ := R.capLabels_spec code hr CL hℓ
    have hblk0 : ∀ (i : ℕ) (hi6 : i < 6) (hi : R.capPre (Expr.comp m c) j + i < Expr.arity (Expr.comp m c)),
        CL.termBlocks code _ ⟨_, hi⟩ (Expr.codeTuple code hr _ ℓ₁ ⟨_, hi⟩) =
          some (blocksOf (CL.termWidth _) t ⟨_, hi⟩) := by
      intro i hi6 hi
      have hw : CL.termWidth _ ⟨_, hi⟩ = CL.resWord.length := R.termWidth_of_kind CL _ _ (by
        have := hkindE (i + 1) (by omega) (by rw [hpre] at hi; omega)
        simpa only [hpre, Nat.add_assoc, Nat.add_comm 1 i] using this)
      rw [R.blocks_eq_of_capKey CL hkey i hi6 hi hw]
      exact CL.decodes_legTuple code hr _ ℓ₁ ⟨_, hi⟩
    have hblk : ∀ p : Fin (Expr.arity (Expr.comp m c)), R.capPre (Expr.comp m c) j ≤ p.val →
        CL.termBlocks code _ p (Expr.codeTuple code hr _ ℓ₁ p) = some (blocksOf (CL.termWidth _) t p) := by
      have key : ∀ (i : ℕ) (hi6 : i < 6) (hi : R.capPre (Expr.comp m c) j + i < Expr.arity (Expr.comp m c))
          (p : Fin (Expr.arity (Expr.comp m c))), ⟨_, hi⟩ = p →
          CL.termBlocks code _ p (Expr.codeTuple code hr _ ℓ₁ p) = some (blocksOf (CL.termWidth _) t p) := by
        intro i hi6 hi p hp
        subst hp
        exact hblk0 i hi6 hi
      intro p h1
      have hp := p.isLt
      exact key (p.val - R.capPre (Expr.comp m c) j) (by rw [hpre] at h1 ⊢; omega) (by omega) p
        (Fin.ext (by simp only; omega))
    obtain ⟨ℓs, hm⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
      (fun i => if i.val < R.capPre (Expr.comp m c) j then ℓ else ℓ₁)
    have hdecS : Decodes (CL.termWidth _) (CL.termBlocks code _) (Expr.codeTuple code hr _ ℓs) t := by
      intro i
      rw [hm]
      by_cases h0 : i.val < R.capPre (Expr.comp m c) j
      · simp only [h0, ↓reduceIte]
        exact hdec i h0
      · simp only [h0, ↓reduceIte]
        exact hblk i (by omega)
    have hagreeD : ∀ i ≤ R.spineOffset (Expr.comp m c) (j + 1),
        (Expr.encode code hr _ ℓs).getD i (code 1) = (Expr.encode code hr _ ℓ).getD i (code 1) := by
      intro i hi
      have hoffe : R.spineOffset (Expr.comp m c) (j + 1) = 1 + Expr.arity m + R.spineOffset c j := rfl
      have hi' : i < Expr.arity (Expr.comp m c) := by omega
      rw [hcode ℓs i hi', hcode ℓ i hi', hm]
      simp only [show i < R.capPre (Expr.comp m c) j by rw [hpre]; omega, ↓reduceIte]
    have hint : ∀ i < 7, (Expr.encode code hr _ ℓs).getD (1 + Expr.arity m + (R.spineOffset c j + i)) (code 1) =
        code 1 := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hagreeD _ (by show _ ≤ 1 + Expr.arity m + R.spineOffset c j; omega)]
        exact hlast
      · have hp : 1 + Expr.arity m + (R.spineOffset c j + i) < Expr.arity (Expr.comp m c) := by omega
        rw [hcode ℓs _ hp, hm]
        simp only [show ¬ (1 + Expr.arity m + (R.spineOffset c j + i) < R.capPre (Expr.comp m c) j) by
          rw [hpre]; omega, ↓reduceIte]
        exact h1spec _ (by simp only; rw [hpre]; omega) (by simp only; rw [hpre]; omega)
    have hones1 : R.nodeOnes code hr c ℓ₁.2.2 j := (R.nodeOnes_iff code hr hc j hj0 _).mpr fun i hi => by
      rw [← hshift, hcode ℓ₁ _ (by omega)]
      exact h1spec _ (by rw [hpre]; simp only; omega) (by rw [hpre]; simp only; omega)
    have hcodesEq : R.spineCodesEq laws code hr c ℓs.2.2 (R.spineNext laws m c ℓs (R.rootStart s)) ℓ₁.2.2
        (R.spineNext laws m c ℓ₁ (R.rootStart s)) j := by
      rw [R.spineCodesEq_iff, (R.capSystem_positions hc j hj0).1]
      intro i hi
      rw [← hshift, ← hshift, hint i hi]
      exact ((R.nodeOnes_iff code hr hc j hj0 _).mp hones1 i hi).symm.trans (by rw [hshift])
    have hctC : R.spineCapTest laws c ℓs.2.2 ℓ₁.2.2 (R.spineNext laws m c ℓs (R.rootStart s)) j :=
      (R.spineCapTest_local laws code hr _ ℓs ℓ ℓ₁ (R.rootStart s) (j + 1) hagreeD).mpr hct
    obtain ⟨hpass, -⟩ := (R.spinePass_iff_capTest laws code hr hc hnat j hj0 ℓs.2.2 ℓ₁.2.2 _ _ hones1).mpr
      ⟨hcodesEq, hctC⟩
    have htopS : R.topLabel _ ℓs = 1 :=
      (R.topLabel_eq_of_getD_zero code hr (hagreeD 0 (Nat.zero_le _))).trans htop
    refine ⟨ℓs, hdecS, (R.recordOf_ne_zero_iff_state hRS hself _ ℓs htopS).mpr ⟨s, ?_⟩⟩
    have hp : R.spinePass laws (Expr.comp m c) ℓs (R.rootStart s) (R.capCount c) := by
      rw [← hjc]
      exact hpass
    exact (R.spinePass_last_iff hc m ℓs (R.rootStart s)).mp hp
  · rintro ⟨ℓs, hdecS, hrec⟩
    have hcons : R.Consistent laws _ ℓs := by
      by_contra hn
      exact hrec (R.recordOf_eq_zero_of_not_consistent laws _ ℓs hn)
    have htopS : R.topLabel _ ℓs = 1 := hcons.2
    obtain ⟨s, hs⟩ := (R.recordOf_ne_zero_iff_state hRS hself _ ℓs htopS).mp hrec
    have hp := (R.spinePass_last_iff hc m ℓs (R.rootStart s)).mpr hs
    rw [← hjc] at hp
    have hpassC : R.spinePass laws c ℓs.2.2 (R.spineNext laws m c ℓs (R.rootStart s)) j := hp
    have htopN := R.nextTopOne_of_spinePass_last hc j hjc _ _ hpassC
    have hones' := (R.nodeOnes_iff code hr hc j hj0 _).mp
      (R.nodeOnes_of_spinePass laws code hr hc hnat j hj0 _ _ hpassC htopN)
    obtain ⟨ℓ₁, hℓ₁⟩ := R.capOnes_isSome code hr ℓs (fun i h1 h2 => by
      rw [hpre] at h1 h2
      rw [← hcode ℓs i.val i.isLt, show i.val = 1 + Expr.arity m + (R.spineOffset c j + (i.val -
        (1 + Expr.arity m + R.spineOffset c j))) by omega, hshift]
      exact hones' _ (by omega))
    have h1spec := R.capOnes_spec code hr hℓ₁
    have hones1 : R.nodeOnes code hr c ℓ₁.2.2 j := (R.nodeOnes_iff code hr hc j hj0 _).mpr fun i hi => by
      rw [← hshift, hcode ℓ₁ _ (by omega)]
      exact h1spec _ (by rw [hpre]; simp only; omega) (by rw [hpre]; simp only; omega)
    have hct' := ((R.spinePass_iff_capTest laws code hr hc hnat j hj0 ℓs.2.2 ℓ₁.2.2 _
      (R.spineNext laws m c ℓ₁ (R.rootStart s)) hones1).mp ⟨hpassC, htopN⟩).2
    have hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) := ⟨ℓs⟩
    obtain ⟨ℓm, hmix⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
      (fun i => if i.val < R.capPre (Expr.comp m c) j then ℓs else Classical.choice hn)
    obtain ⟨ℓ, hℓ⟩ := R.capLabels_isSome code hr CL (j := j) (t := t) hn ℓm
      (fun i hi => by simp only [hmix, hi, ↓reduceIte]; exact hdecS i)
      (fun i hi => by simp only [hmix, not_lt.mpr hi, ↓reduceIte])
    obtain ⟨_, hdec, -⟩ := R.capLabels_spec code hr CL hℓ
    have hagreeD : ∀ i ≤ R.spineOffset (Expr.comp m c) (j + 1),
        (Expr.encode code hr _ ℓ).getD i (code 1) = (Expr.encode code hr _ ℓs).getD i (code 1) := by
      intro i hi
      have hoffe : R.spineOffset (Expr.comp m c) (j + 1) = 1 + Expr.arity m + R.spineOffset c j := rfl
      have hi' : i < Expr.arity (Expr.comp m c) := by omega
      rw [hcode ℓ i hi', hcode ℓs i hi']
      exact R.codeTuple_eq_of_blocks code hr CL _ (hdec ⟨i, hi'⟩ (by show i < _; rw [hpre]; omega)) (hdecS ⟨i, hi'⟩)
    have hlast : (Expr.encode code hr _ ℓ).getD (1 + Expr.arity m + R.spineOffset c j) (code 1) = code 1 := by
      have h0 := hones' 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [hagreeD (1 + Expr.arity m + R.spineOffset c j) (le_of_eq rfl), hshift]
      exact h0
    have htop : R.topLabel _ ℓ = 1 :=
      (R.topLabel_eq_of_getD_zero code hr (hagreeD 0 (Nat.zero_le _))).trans htopS
    refine (R.trace_capMLoc_capGLoc_ne_zero_iff code hr CL m hc j hj0 t).mpr
      ⟨ℓ, ℓ₁, hℓ, hlast, htop, hℓ₁, ?_, s, ?_⟩
    · refine R.capKey_eq_of_blocks CL fun i hi6 hi => ?_
      have e1 := hdecS ⟨_, hi⟩
      have e2 := CL.decodes_legTuple code hr _ ℓ₁ ⟨_, hi⟩
      have hc' : Expr.codeTuple code hr _ ℓs ⟨_, hi⟩ = Expr.codeTuple code hr _ ℓ₁ ⟨_, hi⟩ := by
        rw [h1spec ⟨_, hi⟩ (by simp only; omega) (by simp only; omega), ← hcode ℓs _ hi]
        rw [hpre, show 1 + Expr.arity m + R.spineOffset c j + 1 + i =
          1 + Expr.arity m + (R.spineOffset c j + (i + 1)) by omega, hshift]
        exact hones' _ (by omega)
      rw [hc', e2] at e1
      exact (Option.some.inj e1).symm
    · exact (R.spineCapTest_local laws code hr _ ℓ ℓs ℓ₁ (R.rootStart s) (j + 1) hagreeD).mpr hct'

/-- **The support after the last arc of the local cap order is the support of the block record** (for Lemma 15.23). -/
theorem capSupport_last (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) {e : Expr R.signature [] []}
    (he : Bend.ReadRecordShape e) (hnat : R.CapsNaturalE laws e) :
    capSupport (R.capRuleL code hr CL he hnat).tree (R.capRuleL code hr CL he hnat).pass (R.capSteps e) =
      fun t => blockRecord (CL.termWidth e) (CL.termBlocks code e) (Expr.tupleRecord code (R.recordOf laws e)) t ≠ 0 := by
  funext t
  apply propext
  rcases Nat.eq_zero_or_pos (R.capSteps e) with h0 | h0
  · rw [h0]
    show (if R.capSteps e = 0 then _ else _) ↔ _
    simp only [h0, ↓reduceIte]
  · obtain ⟨j, hj⟩ : ∃ j, R.capSteps e = j + 1 := ⟨R.capSteps e - 1, by omega⟩
    rw [hj, (R.capRuleL code hr CL he hnat).survive j (by show j < R.capSteps e; omega) t]
    obtain ⟨w, tr, c, rfl, hc, hcount⟩ := R.capCount_of_shape he
    exact R.trace_capMLoc_capGLoc_last_iff code hr CL hRS hself _ hc hnat (by rw [← hcount]; exact hj.symm) t

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
