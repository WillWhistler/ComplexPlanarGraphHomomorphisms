module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalCross

/-!
# The equality tensor of two legs of COPY is natural for every code (Section 14.10)

The equality tensor of COPY with two legs `[a, b] → []`, the identity pairing of the two legs, intertwines the
passages of every code through its two words when the two letters pass the code by one block whose double sums over
the entering index and the middle atom are the identity of the code and of the exits (`CapGateData`,
`wordIntertwines_cap`, `codeNatural_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped BigOperators Kronecker Matrix

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of the equality tensor of two legs of COPY at a code of the datum**: numbered atoms of the code
and one block `h` by which the datum passes both letters `a` and `b`, of one dimension, whose double sums over the
entering index and the middle atom are the identity of the code and of the two exits. -/
def CapGateData (t : C.sorts) (a b : Letter) : Prop :=
  ∃ (p d : ℕ) (atom : C.family.X t ≃ Fin p) (h : ℕ → ℕ → ℕ → ℕ → ℂ),
    C.dim (C.lo a) = d ∧ C.dim (C.lo b) = d ∧
    (∀ l c (y z : Fin (C.dim (C.lo a))), passageBlock ((C.letterCarrier (C.lo a)).pass t) l c y z =
      h (atom l) (atom c) y z) ∧
    (∀ l c (y z : Fin (C.dim (C.lo b))), passageBlock ((C.letterCarrier (C.lo b)).pass t) l c y z =
      h (atom l) (atom c) y z) ∧
    ∀ i j, i < p → j < p → ∀ z₁ z₂, z₁ < d → z₂ < d →
      ∑ y : Fin d, ∑ k : Fin p, h k j y z₁ * h i k y z₂ = if i = j ∧ z₁ = z₂ then 1 else 0

variable {C}

/-- **The equality tensor of two legs of COPY with gate data intertwines the passages of the code.** -/
theorem wordIntertwines_cap {t : C.sorts} {a b : Letter} (data : C.CapGateData t a b) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a, C.lo b])
      (wordC (fun a => (C.letterCarrier a).pass t) [])
      (Matrix.of fun _ i => if (idxList C.dim [C.lo a, C.lo b] i).headD 0 =
        (idxList C.dim [C.lo a, C.lo b] i).getD 1 0 then (1 : ℂ) else 0) := by
  obtain ⟨p, d, atom, h, eda, edb, ia, ib, law⟩ := data
  intro l' l
  rw [passageBlock_wordC_nil, passageBlock_wordC_pair]
  ext ⟨⟩ ⟨z₁, z₂, ⟨⟩⟩
  have hz₁ : z₁.val < d := lt_of_lt_of_eq z₁.isLt eda
  have hz₂ : z₂.val < d := lt_of_lt_of_eq z₂.isLt edb
  have key := law (atom l') (atom l) (atom l').isLt (atom l).isLt z₁ z₂ hz₁ hz₂
  have ea : ∀ y : Fin d, y.val < C.dim (C.lo a) := fun y => lt_of_lt_of_eq y.isLt eda.symm
  have eb : ∀ y : Fin d, y.val < C.dim (C.lo b) := fun y => lt_of_lt_of_eq y.isLt edb.symm
  have hx : ∀ x : Fin (C.dim (C.lo a)), (x : ℕ) < C.dim (C.lo b) := fun x => by
    have := x.isLt; omega
  have hR : ∑ x : Fin (C.dim (C.lo a)), ∑ x' : Fin (C.dim (C.lo b)),
      (if (x : ℕ) = x' then (1 : ℂ) else 0) * ∑ t' : C.family.X t,
        passageBlock ((C.letterCarrier (C.lo a)).pass t) t' l x z₁ *
          passageBlock ((C.letterCarrier (C.lo b)).pass t) l' t' x' z₂ =
      ∑ y : Fin d, ∑ k : Fin p, h k (atom l) y z₁ * h (atom l') k y z₂ := by
    calc _ = ∑ x : Fin (C.dim (C.lo a)), ∑ k : Fin p, h k (atom l) x z₁ * h (atom l') k x z₂ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_eq_single (⟨x, hx x⟩ : Fin (C.dim (C.lo b))) fun x' hx' => by
            rw [ite_eq_right (fun hxx => hx' (Fin.ext hxx.symm)), zero_mul]]
          rw [ite_eq_left rfl, one_mul]
          exact Fintype.sum_equiv atom _ _ fun t' => by rw [ia, ib]
      _ = _ := Fintype.sum_equiv (finCongr eda) _ _ fun x => rfl
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.one_apply_eq, mul_one, idxList, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Matrix.of_apply]
  rw [hR, key]
  by_cases hl : l' = l
  · subst hl; by_cases hz : (z₁ : ℕ) = z₂ <;> simp [hz]
  · have ha : ¬ ((atom l' : ℕ) = atom l) := fun h' => hl (atom.injective (Fin.ext h'))
    simp [hl, ha]

variable (C) in
/-- **The equality tensor of two legs of COPY with gate data at every code is natural for every code.** -/
theorem codeNatural_cap (k : Fin C.coupons) {a b : Letter} (hw : C.couponWords k = ([a, b], []))
    (ht : ∀ o i, C.couponTable k o i = if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0)
    (data : ∀ t, C.CapGateData t a b) : C.CodeNatural k := by
  intro t
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  simp only [ht]
  rw [hw]
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a, C.lo b])
    (wordC (fun a => (C.letterCarrier a).pass t) [])
    (fun o i => e (if idxList C.dim [] o = [] ∧ (idxList C.dim [C.lo a, C.lo b] i).headD 0 =
      (idxList C.dim [C.lo a, C.lo b] i).getD 1 0 then 1 else 0))
  have hF : (fun (o : WordIdx C.dim []) (i : WordIdx C.dim [C.lo a, C.lo b]) =>
      e (if idxList C.dim [] o = [] ∧ (idxList C.dim [C.lo a, C.lo b] i).headD 0 =
        (idxList C.dim [C.lo a, C.lo b] i).getD 1 0 then 1 else 0)) =
      Matrix.of fun _ i => if (idxList C.dim [C.lo a, C.lo b] i).headD 0 =
        (idxList C.dim [C.lo a, C.lo b] i).getD 1 0 then (1 : ℂ) else 0 := by
    funext o i
    have ho : idxList C.dim [] o = [] := rfl
    simp only [ho, true_and, Matrix.of_apply]
    split_ifs <;> simp
  rw [hF]
  exact wordIntertwines_cap (data t)

end EvenDatumCore

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- **The passage of a local code through a strand pairs its two exits** (G-PKG18 3(a)): its double sums over the
entering index and the middle atom are the identity of the code and of the two exits. -/
theorem localPassage_capLaw (s : Bool) (c : VariantCode D DL DR C) {i j z₁ z₂ : ℕ}
    (hi : i < (routeLetters X).Ts.size (LocalCode.forget c)) (hj : j < (routeLetters X).Ts.size (LocalCode.forget c))
    (hz₁ : z₁ < q) (hz₂ : z₂ < q) :
    ∑ y : Fin q, ∑ k : Fin ((routeLetters X).Ts.size (LocalCode.forget c)),
      (routeLetters X).localPassage s c y k j z₁ * (routeLetters X).localPassage s c y i k z₂ =
        if i = j ∧ z₁ = z₂ then 1 else 0 := by
  have step : ∀ y : Fin q, ∑ k : Fin ((routeLetters X).Ts.size (LocalCode.forget c)),
      (routeLetters X).localPassage s c y k j z₁ * (routeLetters X).localPassage s c y i k z₂ =
        if z₂ = z₁ then (routeLetters X).localPassage s c z₂ j i y else 0 := fun y => by
    rw [← (routeLetters X).localPassage_product s c rfl hj hi hz₂ hz₁ y.isLt]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(routeLetters X).localPassage_reflect s c y.isLt k.isLt hj hz₁,
      (routeLetters X).localPassage_reflect s c y.isLt hi k.isLt hz₂, mul_comm]
  rw [Finset.sum_congr rfl fun y _ => step y]
  by_cases hz : z₂ = z₁
  · subst hz
    simp only [ite_true]
    rw [(routeLetters X).localPassage_unit s c hj hi hz₁]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp [hz, Ne.symm hz]

/-- **The typed rail letters of `D⁺` pass every code by the passage of the local code at their lift through the
strand**: in either orientation, of dimension `q`. -/
theorem plusTD_railBlock (sh o : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, o) μ)) = q ∧
    ∀ l c (y z : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, o) μ)))),
      passageBlock (((plusTD X R ex).letterCarrier ((plusTD X R ex).lo (typedLetter 𝐬
        ((routeTable X R).L.strand sh, o) μ))).pass t) l c y z =
        (routeLetters X).localPassage sh (LocalCode.relabel μ t) y ((routeLetters X).Ts.eZ (LocalCode.forget t) l)
          ((routeLetters X).Ts.eZ (LocalCode.forget t) c) z := by
  obtain ⟨hr, hnot⟩ := routeStrand_names X R sh
  have hdim : (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, o) μ)) = q := by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hr _)]
    exact (typedDimOf_typedName _ _ _ _).trans ((routeTable X R).dim_strand sh)
  refine ⟨hdim, fun l c y z => ?_⟩
  refine (typedDatum_letterCarrier_block (fun n => 𝐬 (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍))
    (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (plusCore X R ex).coupons 𝐍 c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
    (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand sh) ((routeLetters X).railTab sh)
    (fun c j => (routeLetters X).Ts.eZ c j)
    (fun n hn hnr => by
      subst hnr
      exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
        X.conjK X.keep X.finite sh (routeLabelledName X R _ hn)
        (fun w => by rw [tablePerm_of_not_old X hnot false]; rfl)
        (routeLabelledName_railIdentified X R _ hn sh (Or.inl rfl)) _)
    ((routeTable X R).L.strand sh, o) hr rfl μ t l c y z).trans ?_
  exact (routeLetters X).railTab_eq_localPassage sh _ _
    (by rw [LocalCode.forget_relabel]; exact ((routeLetters X).Ts.eZ (LocalCode.forget t) l).isLt)
    (by rw [LocalCode.forget_relabel]; exact ((routeLetters X).Ts.eZ (LocalCode.forget t) c).isLt)
    (lt_of_lt_of_eq y.isLt hdim) (lt_of_lt_of_eq z.isLt hdim)

/-- **Two typed rail letters of a strand of `D⁺` have the gate data of the equality tensor of two legs of COPY at
every code**: in any orientations, at a common lift. -/
theorem plusTD_capGateData (sh o o' : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (plusTD X R ex).CapGateData t (typedLetter 𝐬 ((routeTable X R).L.strand sh, o) μ)
      (typedLetter 𝐬 ((routeTable X R).L.strand sh, o') μ) := by
  obtain ⟨hdim, block⟩ := plusTD_railBlock X R ex sh o μ t
  obtain ⟨hdim', block'⟩ := plusTD_railBlock X R ex sh o' μ t
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), q, (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun i j y z => (routeLetters X).localPassage sh (LocalCode.relabel μ t) y i j z, hdim, hdim', block, block', ?_⟩
  intro i j hi hj z₁ z₂ hz₁ hz₂
  have hs : (routeLetters X).Ts.size (LocalCode.forget (LocalCode.relabel μ t)) =
      (routeLetters X).Ts.size (LocalCode.forget t) := by rw [LocalCode.forget_relabel]
  have h := localPassage_capLaw X sh (LocalCode.relabel μ t) (by rw [hs]; exact hi) (by rw [hs]; exact hj) hz₁ hz₂
  rw [← h]
  exact Fintype.sum_congr _ _ fun y => (Fintype.sum_equiv (finCongr hs.symm) _ _ fun k => rfl)

/-- **The words of a typed equality tensor of two legs of the colour of a side**: the dual colour and the colour at
the right lift. -/
theorem plusTD_eqCap_words (s : Bool) (h : PlusKey.eqCap (colourAt X R s false) ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.eqCap (colourAt X R s false)) h, ρ))) =
      ([typedLetter 𝐬 ((routeTable X R).L.strand s, true) ρ, typedLetter 𝐬 ((routeTable X R).L.strand s, false) ρ],
        []) := by
  have h1 := tablePerm_colourAt X R s true
  have h0 := tablePerm_colourAt X R s false
  have hc1 := canonLetter_of_mem X R (y := colourAt X R s true) (routeStrand_names X R s).1
  have hc0 := canonLetter_of_mem X R (y := colourAt X R s false) (routeStrand_names X R s).1
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusKeyIdx_words, plusWords, List.map_cons, List.map_nil, LiftedCodes.walk,
    typedWord, one_mul, mul_one]
  have e : ((colourAt X R s false).1, !(colourAt X R s false).2) = colourAt X R s true := rfl
  rw [e, hc1, hc0, h1, h0]
  simp only [mul_one, inv_one, one_mul]
  rfl

/-- **The equality tensor of two legs of the colour of a side is natural for every code of the typed datum**: the identity pairing of the dual colour and the colour. -/
theorem plusTD_codeNatural_eqCap (s : Bool) (h : PlusKey.eqCap (colourAt X R s false) ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.eqCap (colourAt X R s false)) h, ρ))) :=
  EvenDatumCore.codeNatural_cap _ _ (plusTD_eqCap_words X R ex s h ρ)
    (fun o i => by rw [plusTD_cross_table, plusKeyIdx_table]; rfl)
    (fun t => plusTD_capGateData X R ex s true false ρ t)

end SymPlGH.Paper.Section14Record
