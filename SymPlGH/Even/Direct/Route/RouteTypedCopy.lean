module

public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Table.TableCodeLaws
public import SymPlGH.Even.Direct.Table.TableVariantGates
public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The COPY coupons of the route are natural at the datum of the typed names

Lemma 13.4: the physical blocks `(C_(g,a)(x, y))_(g,a)` at fixed `x, y` form a magic
unitary in `(x, y)`. So `c_Q` is a passage natural for the COPY of `Q` and of `A`; Lemma 14.24 (the
gates; the passages of the local codes
through the strands; the duplication `.dup a b` and the unit `.one a` have difference one).

The passage of a code through a strand is the exchange of a placed probe exchange of the code with the host of the
strand, so it reflects its four ports, the unit of the strand passes the code, and its blocks at a common exit of the
strand multiply as the COPY product (`StrandCopyLaws`, `strandCopyLaws_of_exchange`). The passages of the local codes
through the strands have these laws (`EvenTableLetters.localPassage_strandCopyLaws`); by the reflection both
orientations of a rail read the same passage (`EvenTableLetters.railTab_eq_localPassage`), the unit passes it
(`EvenTableLetters.localPassage_unit`) and two passages at a common entry of the strand multiply as the duplication
(`EvenTableLetters.localPassage_product`).

A unit state `[] → [a]` of entries one is natural for a code when the blocks of `a` at the code sum to the identity of
the code over the entering index (`EvenDatumCore.UnitGateData`, `EvenDatumCore.codeNatural_one`), and a duplication
`[a] → [a, b]` when the blocks of `a` and `b` multiply as the duplication (`EvenDatumCore.DupGateData`,
`EvenDatumCore.codeNatural_dup`). The typed rail letters of the route have these data at every code
(`routeTD_unitGateData`, `routeTD_dupGateData`), so the COPY coupons of the route are natural at the typed datum at
every lift (`routeTD_one_liftNatural`, `routeTD_dup_liftNatural`, from `routeOne_liftNatural`, `routeDup_liftNatural`
on the typed words `typedOne_words`, `typedDup_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

/-! ## The COPY laws of a passage through a strand -/

section StrandCopy

variable {Q P : Type} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]

/-- **The COPY laws of a passage of a code through a strand** (Lemma 13.4): the passage `σ`, at the exit
`(strand, code)` and the entry `(code, strand)`, reflects its four ports, the unit of the strand passes the code, and
its blocks at a common exit of the strand multiply as the COPY product. -/
structure StrandCopyLaws (σ : Matrix (Q × P) (P × Q) ℂ) : Prop where
  reflect : ∀ p r, σ p r = σ r.swap p.swap
  unit : ∀ u v a, ∑ b, σ (u, v) (a, b) = if v = a then 1 else 0
  product : ∀ k l y b c, ∑ m, σ (k, l) (m, b) * σ (k, m) (y, c) = if b = c then σ (k, l) (y, b) else 0

end StrandCopy

/-- **A placed probe exchange has the COPY laws of a passage through a strand** (Section 13): the reflection of the
four ports from the two COPY naturalities (`probeExchange_reflection`), the unit from its units, and the product from
its COPY naturality for the second probe (`matrixPassNatural_copyProduct_iff`). -/
theorem strandCopyLaws_of_exchange {l r a b : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}
    {emb : Pr.field.K →+* ℂ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {u : Fin a → Bool} {v : Fin b → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (X : NativeProbeExchange R emb u v J K) :
    StrandCopyLaws X.exchange where
  reflect := probeExchange_reflection X.exchange X.iso X.coiso X.copyLeft X.copyRight
  unit := X.units.second
  product k l y b c := by
    have h := congrFun (congrFun
      ((matrixPassNatural_copyProduct_iff (secondProbeExchange X.exchange)).mp X.copyRight k b c) l) y
    by_cases hbc : b = c
    · subst hbc
      simpa [Matrix.mul_apply, passageBlock, secondProbeExchange] using h
    · simpa [Matrix.mul_apply, passageBlock, secondProbeExchange, hbc] using h

/-! ## The COPY coupons of a datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of the unit of COPY at a code of the datum** (Section 13): numbered atoms of the code and blocks
`h` by which the datum passes the letter `a`, whose sums over the entering index of the letter are the identity of the
code. -/
def UnitGateData (t : C.sorts) (a : Letter) : Prop :=
  ∃ (p d : ℕ) (atom : C.family.X t ≃ Fin p) (h : ℕ → ℕ → ℕ → ℕ → ℂ), C.dim (C.lo a) = d ∧
    (∀ l c (y z : Fin (C.dim (C.lo a))), passageBlock ((C.letterCarrier (C.lo a)).pass t) l c y z =
      h (atom l) (atom c) y z) ∧
    ∀ i j, i < p → j < p → ∀ y, y < d → ∑ z : Fin d, h i j y z = if i = j then 1 else 0

/-- **The gate data of the duplication of COPY at a code of the datum** (Section 13): numbered atoms of the code and
blocks `ha`, `hb` by which the datum passes the letters `a` and `b`, of one dimension, whose products over the middle
atom at a common entering index are the block of `a` on equal exits and zero otherwise. -/
def DupGateData (t : C.sorts) (a b : Letter) : Prop :=
  ∃ (p d : ℕ) (atom : C.family.X t ≃ Fin p) (ha hb : ℕ → ℕ → ℕ → ℕ → ℂ),
    C.dim (C.lo a) = d ∧ C.dim (C.lo b) = d ∧
    (∀ l c (y z : Fin (C.dim (C.lo a))), passageBlock ((C.letterCarrier (C.lo a)).pass t) l c y z =
      ha (atom l) (atom c) y z) ∧
    (∀ l c (y z : Fin (C.dim (C.lo b))), passageBlock ((C.letterCarrier (C.lo b)).pass t) l c y z =
      hb (atom l) (atom c) y z) ∧
    ∀ i j, i < p → j < p → ∀ y y' z, y < d → y' < d → z < d →
      ∑ k : Fin p, ha k j y z * hb i k y' z = if y = y' then ha i j y z else 0

variable {C}

/-- **The unit of COPY with gate data intertwines the passages of the code** (Section 13). -/
theorem wordIntertwines_one {t : C.sorts} {a : Letter} (data : C.UnitGateData t a) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [])
      (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a]) (fun _ _ => (1 : ℂ)) := by
  obtain ⟨p, d, atom, h, ed, ih, law⟩ := data
  subst ed
  intro l' l
  have hs : ∀ y : Fin (C.dim (C.lo a)),
      ∑ z : Fin (C.dim (C.lo a)), passageBlock ((C.letterCarrier (C.lo a)).pass t) l' l y z =
        if l' = l then 1 else 0 := fun y => by
    simp only [ih]
    rw [law _ _ (atom l').isLt (atom l).isLt _ y.isLt]
    simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  rw [passageBlock_wordC_single, passageBlock_wordC_nil]
  ext ⟨y, ⟨⟩⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    Matrix.one_apply_eq, mul_one, one_mul]
  rw [hs]
  by_cases hl : l' = l <;> simp [hl]

/-- **The duplication of COPY with gate data intertwines the passages of the code** (Section 13). -/
theorem wordIntertwines_dup {t : C.sorts} {a b : Letter} (data : C.DupGateData t a b) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a])
      (wordC (fun a => (C.letterCarrier a).pass t) [C.lo a, C.lo b])
      (fun o i => if idxList C.dim [C.lo a, C.lo b] o = idxList C.dim [C.lo a] i ++ idxList C.dim [C.lo a] i
        then (1 : ℂ) else 0) := by
  obtain ⟨p, d, atom, ha, hb, eda, edb, ia, ib, law⟩ := data
  intro l' l
  rw [passageBlock_wordC_pair, passageBlock_wordC_single]
  ext ⟨y1, y2, ⟨⟩⟩ ⟨z, ⟨⟩⟩
  have hz : z.val < C.dim (C.lo b) := lt_of_lt_of_eq z.isLt (eda.trans edb.symm)
  have key := law _ _ (atom l').isLt (atom l).isLt _ _ _ (lt_of_lt_of_eq y1.isLt eda) (lt_of_lt_of_eq y2.isLt edb)
    (lt_of_lt_of_eq z.isLt eda)
  have eL : ∑ u, passageBlock ((C.letterCarrier (C.lo a)).pass t) u l y1 z *
      passageBlock ((C.letterCarrier (C.lo b)).pass t) l' u y2 ⟨z.val, hz⟩ =
        ∑ k : Fin p, ha k (atom l) y1 z * hb (atom l') k y2 z :=
    Fintype.sum_equiv atom _ _ fun u => by rw [ia, ib]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one, idxList, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  rw [Fintype.sum_eq_single z fun x hx => Finset.sum_eq_zero fun x1 _ => by
      rw [ite_eq_right (fun hxz => hx (Fin.ext hxz.1)), mul_zero],
    Fintype.sum_eq_single (⟨z.val, hz⟩ : Fin (C.dim (C.lo b))) fun x1 hx1 => by
      rw [ite_eq_right (fun hxz => hx1 (Fin.ext hxz.2)), mul_zero],
    Fintype.sum_eq_single y1 fun x hx => by
      rw [ite_eq_right (fun hxz => hx (Fin.ext hxz.1.symm)), zero_mul]]
  rw [ite_eq_left ⟨rfl, rfl⟩, mul_one, eL, key, ia]
  by_cases hy : (y1 : ℕ) = y2
  · rw [ite_eq_left hy, ite_eq_left ⟨rfl, hy.symm⟩, one_mul]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2.symm), zero_mul]

/-- **A unit state of COPY with gate data at every code is natural for every code** (Lemmas 13.4 and 14.24). -/
theorem codeNatural_one (k : Fin C.coupons) {a : Letter} (hw : C.couponWords k = ([], [a]))
    (ht : ∀ o i, C.couponTable k o i = 1) (data : ∀ t, C.UnitGateData t a) : C.CodeNatural k := by
  intro t
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  simp only [ht, map_one]
  rw [hw]
  exact wordIntertwines_one (data t)

/-- **A duplication of COPY with gate data at every code is natural for every code** (Lemmas 13.4 and 14.24). -/
theorem codeNatural_dup (k : Fin C.coupons) {a b : Letter} (hw : C.couponWords k = ([a], [a, b]))
    (ht : ∀ o i, C.couponTable k o i = if o = i ++ i then 1 else 0) (data : ∀ t, C.DupGateData t a b) :
    C.CodeNatural k := by
  intro t
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass t) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  simp only [ht, apply_ite e, map_one, map_zero]
  rw [hw]
  exact wordIntertwines_dup (data t)

end EvenDatumCore

/-! ## The passages of the local codes through the strands -/

section Table

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The passages of the local codes through the strands have the COPY laws** (Section 13 and Lemmas 13.4 and 14.24): a
copy passes a strand by a variant or by `g⁻¹`, a pointed code by the probe placement of the code through the
strand at the source one, each the exchange of a placed probe exchange. -/
theorem localPassage_strandCopyLaws (s : Bool) (c : VariantCode D DL DR C) :
    StrandCopyLaws (Matrix.of fun (p : Fin q × EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget c))
      (r : EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget c) × Fin q) =>
        E.localPassage s c p.1 (E.Ts.eZ (LocalCode.forget c) p.2) (E.Ts.eZ (LocalCode.forget c) r.1) r.2) := by
  cases c with
  | inl v =>
    obtain ⟨b, word, K', X, hX⟩ := variantStrand_exchange (D := D) (DL := DL) (DR := DR) (C := C) s v
    have h : (Matrix.of fun (p : Fin q × EntranceCodeType D (L := L) (T := T) DR .classCode)
        (r : EntranceCodeType D (L := L) (T := T) DR .classCode × Fin q) =>
          E.localPassage s (.inl v) p.1 (E.Ts.eZ .classCode p.2) (E.Ts.eZ .classCode r.1) r.2) = X.exchange := by
      ext ⟨f, j⟩ ⟨l, x⟩
      rw [Matrix.of_apply, hX]
      exact E.localPassage_variant s v f x j l
    change StrandCopyLaws (Matrix.of fun (p : Fin q × EntranceCodeType D (L := L) (T := T) DR .classCode)
        (r : EntranceCodeType D (L := L) (T := T) DR .classCode × Fin q) =>
          E.localPassage s (.inl v) p.1 (E.Ts.eZ .classCode p.2) (E.Ts.eZ .classCode r.1) r.2)
    rw [h]
    exact strandCopyLaws_of_exchange X
  | inr b =>
    have hc : LocalCode.forget (.inr b : VariantCode D DL DR C) ≠ .classCode := by
      cases b <;> intro h <;> cases h
    have h : (Matrix.of fun (p : Fin q × EntranceCodeType D (L := L) (T := T) DR
        (LocalCode.forget (.inr b : VariantCode D DL DR C)))
        (r : EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget (.inr b : VariantCode D DL DR C)) × Fin q) =>
          E.localPassage s (.inr b) p.1 (E.Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) p.2)
            (E.Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) r.1) r.2) =
        E.codeStrand s (E.sourceAt 1) (LocalCode.forget (.inr b : VariantCode D DL DR C)) := by
      ext ⟨f, j⟩ ⟨l, x⟩
      rw [Matrix.of_apply]
      exact E.localPassage_maximal s b f x j l
    rw [h]
    cases s
    · rw [show E.codeStrand false (E.sourceAt 1) (LocalCode.forget (.inr b : VariantCode D DL DR C)) =
          (E.exchangeL (E.sourceAt 1) _ hc).exchange from (E.exchangeL_exchange _ _ hc).symm]
      exact strandCopyLaws_of_exchange _
    · rw [show E.codeStrand true (E.sourceAt 1) (LocalCode.forget (.inr b : VariantCode D DL DR C)) =
          (E.exchangeR (E.sourceAt 1) _ hc).exchange from (E.exchangeR_exchange _ _ hc).symm]
      exact strandCopyLaws_of_exchange _

/-- **The passage of a local code through a strand reflects its four ports** (Section 13). -/
theorem localPassage_reflect (s : Bool) (c : VariantCode D DL DR C) {f l y x : ℕ} (hf : f < q)
    (hl : l < E.Ts.size (LocalCode.forget c)) (hy : y < E.Ts.size (LocalCode.forget c)) (hx : x < q) :
    E.localPassage s c f l y x = E.localPassage s c x y l f := by
  have h := (E.localPassage_strandCopyLaws s c).reflect (⟨f, hf⟩, (E.Ts.eZ (LocalCode.forget c)).symm ⟨l, hl⟩)
    ((E.Ts.eZ (LocalCode.forget c)).symm ⟨y, hy⟩, ⟨x, hx⟩)
  simp only [Matrix.of_apply, Prod.swap_prod_mk, Equiv.apply_symm_apply] at h
  exact h

/-- **Both orientations of a rail read the passage of the local code through its strand** (Lemma 14.24): the dual
orientation reads the mate of the passage, which the reflection of its four ports returns. -/
theorem railTab_eq_localPassage (s : Bool) (c : VariantCode D DL DR C) (y : Letter) {i j f x : ℕ}
    (hi : i < E.Ts.size (LocalCode.forget c)) (hj : j < E.Ts.size (LocalCode.forget c)) (hf : f < q) (hx : x < q) :
    E.railTab s c y i j f x = E.localPassage s c f i j x := by
  obtain ⟨n, o⟩ := y
  cases o
  · rfl
  · exact (E.localPassage_reflect s c hf hi hj hx).symm

/-- **The unit of the strand passes every local code** (Section 13): the passage of the code through the strand
sums to the identity of the code over the entering index of the strand. -/
theorem localPassage_unit (s : Bool) (c : VariantCode D DL DR C) {i j y : ℕ}
    (hi : i < E.Ts.size (LocalCode.forget c)) (hj : j < E.Ts.size (LocalCode.forget c)) (hy : y < q) :
    ∑ z : Fin q, E.localPassage s c y i j z = if i = j then 1 else 0 := by
  have h := (E.localPassage_strandCopyLaws s c).unit ⟨y, hy⟩ ((E.Ts.eZ (LocalCode.forget c)).symm ⟨i, hi⟩)
    ((E.Ts.eZ (LocalCode.forget c)).symm ⟨j, hj⟩)
  simp only [Matrix.of_apply, Equiv.apply_symm_apply] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hij, ite_eq_right fun e =>
      hij (congrArg Fin.val ((E.Ts.eZ (LocalCode.forget c)).symm.injective e))]

/-- **Two passages of a local code through the strand at a common entry multiply as the duplication of the strand**
(Section 13): by the reflection, the product of the blocks at a common exit. -/
theorem localPassage_product (s : Bool) (c : VariantCode D DL DR C) {p : ℕ}
    (hp : p = E.Ts.size (LocalCode.forget c)) {i j y y' z : ℕ} (hi : i < p) (hj : j < p) (hy : y < q) (hy' : y' < q)
    (hz : z < q) :
    ∑ k : Fin p, E.localPassage s c y k j z * E.localPassage s c y' i k z =
      if y = y' then E.localPassage s c y i j z else 0 := by
  subst hp
  have h := (E.localPassage_strandCopyLaws s c).product ⟨z, hz⟩ ((E.Ts.eZ (LocalCode.forget c)).symm ⟨j, hj⟩)
    ((E.Ts.eZ (LocalCode.forget c)).symm ⟨i, hi⟩) ⟨y, hy⟩ ⟨y', hy'⟩
  simp only [Matrix.of_apply, Equiv.apply_symm_apply, Fin.mk.injEq] at h
  have e : ∑ k : Fin (E.Ts.size (LocalCode.forget c)), E.localPassage s c y k j z * E.localPassage s c y' i k z =
      ∑ m, E.localPassage s c z j (E.Ts.eZ (LocalCode.forget c) m) y *
        E.localPassage s c z (E.Ts.eZ (LocalCode.forget c) m) i y' :=
    Fintype.sum_equiv (E.Ts.eZ (LocalCode.forget c)).symm _ _ fun k => by
      rw [Equiv.apply_symm_apply, E.localPassage_reflect s c hy k.isLt hj hz,
        E.localPassage_reflect s c hy' hi k.isLt hz]
  refine e.trans (h.trans ?_)
  rw [E.localPassage_reflect s c hz hj hi hy]

end EvenTableLetters

end Table

/-! ## The COPY coupons of the route at the datum of the typed names -/

section RouteCopy

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} {j j' : Fin (2 * κ.names.length)}

/-- **The typed words of the unit of COPY** (Lemma 14.24): at the right lift `ρ` the unit state of a rail
letter of permutation one is the state `[] → [a]`, the rail at `ρ`. -/
theorem typedOne_words (hTC : TypedCouponsOf TD s C) (hj : RouteCoupons.IsRail (κ := κ) j)
    (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1) (ρ : Equiv.Perm V) :
    TD.couponWords (hTC.num (.inl (H.oneIdx j hj, ρ))) =
      ([], [typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ]) := by
  have hc : canonLetter κ.names (RouteCoupons.nameLetterOf (κ := κ) j) = RouteCoupons.nameLetterOf (κ := κ) j :=
    Prod.ext (canonName_of_mem (RouteCoupons.nameLetterOf_mem (κ := κ) j)) rfl
  rw [(hTC.num_spec _).1]
  simp only [typedCouponWords, RouteCoupons.oneIdx, H.idx_words, RouteKeyData.words, List.map_cons, List.map_nil, hc,
    LiftedCodes.walk, hs, one_mul, inv_one, typedWord]

/-- **The typed words of the duplication of COPY** (Lemma 14.24): at the right lift `ρ` the duplication of
two rail letters of permutation one is the map `[a] → [a, b]`, every rail at `ρ`. -/
theorem typedDup_words (hTC : TypedCouponsOf TD s C) (hj : RouteCoupons.IsRail (κ := κ) j)
    (hj' : RouteCoupons.IsRail (κ := κ) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1)
    (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1) (hs' : s (RouteCoupons.nameLetterOf (κ := κ) j') = 1)
    (ρ : Equiv.Perm V) :
    TD.couponWords (hTC.num (.inl (H.dupIdx j j' hj hj' hjj, ρ))) =
      ([typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ],
        [typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ,
          typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j') ρ]) := by
  have hc : canonLetter κ.names (RouteCoupons.nameLetterOf (κ := κ) j) = RouteCoupons.nameLetterOf (κ := κ) j :=
    Prod.ext (canonName_of_mem (RouteCoupons.nameLetterOf_mem (κ := κ) j)) rfl
  have hc' : canonLetter κ.names (RouteCoupons.nameLetterOf (κ := κ) j') = RouteCoupons.nameLetterOf (κ := κ) j' :=
    Prod.ext (canonName_of_mem (RouteCoupons.nameLetterOf_mem (κ := κ) j')) rfl
  rw [(hTC.num_spec _).1]
  simp only [typedCouponWords, RouteCoupons.dupIdx, H.idx_words, RouteKeyData.words, List.map_cons, List.map_nil,
    hc, hc', LiftedCodes.walk, hs, hs', one_mul, inv_one, typedWord]

/-- **The unit of COPY at a rail letter is natural for every code of the typed datum at a right
lift** (Lemmas 13.4 and 14.24), given its gate data at every code. -/
theorem codeNatural_routeOne (hTC : TypedCouponsOf TD s C) (hj : RouteCoupons.IsRail (κ := κ) j)
    (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1) (ρ : Equiv.Perm V)
    (data : ∀ t, TD.UnitGateData t (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ)) :
    TD.CodeNatural (hTC.num (.inl (H.oneIdx j hj, ρ))) :=
  TD.codeNatural_one _ (typedOne_words H hTC hj hs ρ) (fun o i => by
    rw [(hTC.num_spec _).2]
    exact H.oneIdx_table j hj o i) data

/-- **The duplication of COPY at two rail letters is natural for every code of the typed datum at a right lift**
(Lemmas 13.4 and 14.24), given its gate data at every code. -/
theorem codeNatural_routeDup (hTC : TypedCouponsOf TD s C) (hj : RouteCoupons.IsRail (κ := κ) j)
    (hj' : RouteCoupons.IsRail (κ := κ) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1)
    (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1) (hs' : s (RouteCoupons.nameLetterOf (κ := κ) j') = 1)
    (ρ : Equiv.Perm V)
    (data : ∀ t, TD.DupGateData t (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ)
      (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j') ρ)) :
    TD.CodeNatural (hTC.num (.inl (H.dupIdx j j' hj hj' hjj, ρ))) :=
  TD.codeNatural_dup _ (typedDup_words H hTC hj hj' hjj hs hs' ρ) (fun o i => by
    rw [(hTC.num_spec _).2]
    exact H.dupIdx_table j j' hj hj' hjj o i) data

/-- **The unit of COPY at a rail letter is natural at the typed datum** (Lemmas 13.4 and 14.24: the
row `.one a` has difference one): at every lift, given the gate data of the typed unit at every right lift and every
code. -/
theorem routeOne_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (nodup : κ.names.Nodup)
    (hj : RouteCoupons.IsRail (κ := κ) j) (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1)
    (data : ∀ ρ t, TD.UnitGateData t (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ)) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.oneIdx j hj)) := by
  have hσ : (routeLifted TD f conj s).σ j = 1 := by
    change s (untypedLetter j) = 1
    exact hs
  have hk : wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.input (C.tableCoupon f conj (H.oneIdx j hj))) =
      wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.output (C.tableCoupon f conj (H.oneIdx j hj))) := by
    rw [H.oneIdx_input, H.oneIdx_output nodup]
    simp only [wordPerm_cons, wordPerm_nil, hσ, one_mul]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws (routeTypedCoupon hTC ρ (C.tableCoupon f conj (H.oneIdx j hj)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _ (codeNatural_routeOne H hTC hj hs ρ (data ρ))

/-- **The duplication of COPY at two rail letters is natural at the typed datum**
(Lemmas 13.4 and 14.24: the row `.dup a
b` has difference one): at every lift, given the gate data of the typed duplication at every
right lift and every code. -/
theorem routeDup_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (nodup : κ.names.Nodup)
    (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1)
    (hs : s (RouteCoupons.nameLetterOf (κ := κ) j) = 1) (hs' : s (RouteCoupons.nameLetterOf (κ := κ) j') = 1)
    (data : ∀ ρ t, TD.DupGateData t (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j) ρ)
      (typedLetter s (RouteCoupons.nameLetterOf (κ := κ) j') ρ)) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) := by
  have hσ : (routeLifted TD f conj s).σ j = 1 := by
    change s (untypedLetter j) = 1
    exact hs
  have hσ' : (routeLifted TD f conj s).σ j' = 1 := by
    change s (untypedLetter j') = 1
    exact hs'
  have hk : wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.input (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj))) =
      wordPerm (routeLifted TD f conj s).σ
        ((C.datum f conj).signature.output (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj))) := by
    rw [H.dupIdx_input nodup, H.dupIdx_output nodup]
    simp only [wordPerm_cons, wordPerm_nil, hσ, hσ', one_mul]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws
    (routeTypedCoupon hTC ρ (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _ (codeNatural_routeDup H hTC hj hj' hjj hs hs' ρ (data ρ))

end RouteCopy

/-! ## The COPY coupons of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The strands of the route are names off the old letters. -/
theorem routeStrand_names (sh : Bool) :
    (routeTable X R).L.strand sh ∈ (routeKeyData X R).names ∧
      (routeTable X R).L.strand sh ∉ (routeTable X R).oldLetters := by
  obtain ⟨hL, hR, -⟩ := routeNames_phys X R
  obtain ⟨hL', hR', -⟩ := (routeTable X R).physicalLetters
  cases sh
  · exact ⟨hL, hL'⟩
  · exact ⟨hR, hR'⟩

/-- **The typed rail letters of the route pass every code by the passage of the local code at their lift through the
strand** (Lemma 14.24): in either orientation, of dimension `q`. -/
theorem routeTD_railBlock (sh o : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, o) μ)) = q ∧
    ∀ l c (y z : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, o) μ)))),
      passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        ((routeTable X R).L.strand sh, o) μ))).pass t) l c y z =
        (routeLetters X).localPassage sh (LocalCode.relabel μ t) y ((routeLetters X).Ts.eZ (LocalCode.forget t) l)
          ((routeLetters X).Ts.eZ (LocalCode.forget t) c) z := by
  obtain ⟨hr, hnot⟩ := routeStrand_names X R sh
  have hdim : (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, o) μ)) = q := by
    rw [EvenDatumCore.dim_lo _ (typedName_mem _ hr _)]
    exact (typedDimOf_typedName _ _ _ _).trans ((routeTable X R).dim_strand sh)
  refine ⟨hdim, fun l c y z => ?_⟩
  refine (typedDatum_letterCarrier_block (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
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

/-- **The typed rail letters of the route have the gate data of the unit of COPY at every code** (Section 13). -/
theorem routeTD_unitGateData (sh o : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).UnitGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, o) μ) := by
  obtain ⟨hdim, block⟩ := routeTD_railBlock X R sh o μ t
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), q, (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun i j y z => (routeLetters X).localPassage sh (LocalCode.relabel μ t) y i j z, hdim, block, ?_⟩
  intro i j hi hj y hy
  exact (routeLetters X).localPassage_unit sh _ (by rwa [LocalCode.forget_relabel])
    (by rwa [LocalCode.forget_relabel]) hy

/-- **Two typed rail letters of a strand of the route have the gate data of the duplication of COPY at every code**
(Section 13): in any orientations, at a common lift. -/
theorem routeTD_dupGateData (sh o o' : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) (t : VariantCode D DL DR C) :
    (routeTD X R).DupGateData t
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, o) μ)
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, o') μ) := by
  obtain ⟨hdim, block⟩ := routeTD_railBlock X R sh o μ t
  obtain ⟨hdim', block'⟩ := routeTD_railBlock X R sh o' μ t
  refine ⟨(routeLetters X).Ts.size (LocalCode.forget t), q, (routeLetters X).Ts.eZ (LocalCode.forget t),
    fun i j y z => (routeLetters X).localPassage sh (LocalCode.relabel μ t) y i j z,
    fun i j y z => (routeLetters X).localPassage sh (LocalCode.relabel μ t) y i j z, hdim, hdim', block, block', ?_⟩
  intro i j hi hj y y' z hy hy' hz
  exact (routeLetters X).localPassage_product sh _ (by rw [LocalCode.forget_relabel]) hi hj hy hy' hz

/-- The rail letters of the route are the strands in both orientations. -/
theorem routeRail_nameLetter {j : Fin (2 * (routeKeyData X R).names.length)}
    (hj : RouteCoupons.IsRail (κ := routeKeyData X R) j) :
    ∃ sh, RouteCoupons.nameLetterOf (κ := routeKeyData X R) j =
      ((routeTable X R).L.strand sh, (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j).2) := by
  rcases (mem_routeRailLetters X R).mp hj with h | h
  · exact ⟨false, Prod.ext h rfl⟩
  · exact ⟨true, Prod.ext h rfl⟩

/-- **The units of COPY of the route are natural at the typed datum** (Lemmas 13.4 and 14.24): at
every rail letter and every lift. -/
theorem routeTD_one_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (j : Fin (2 * (routeKeyData X R).names.length)) (hj : RouteCoupons.IsRail (κ := routeKeyData X R) j) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).oneIdx j hj)) := by
  obtain ⟨sh, e⟩ := routeRail_nameLetter X R hj
  have hs : tablePerm D DL DR C X.fixed X.finite (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  exact routeOne_liftNatural (routeCouponsAt X R) (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite)
    hB1 hf hfT (routeNames_nodup X R) hj hs fun ρ t => by
      rw [e]
      exact routeTD_unitGateData X R sh _ ρ t

/-- **The duplications of COPY of the route are natural at the typed datum** (Lemmas 13.4 and 14.24): at every two rail
letters of one strand and every lift. -/
theorem routeTD_dup_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (j j' : Fin (2 * (routeKeyData X R).names.length)) (hj : RouteCoupons.IsRail (κ := routeKeyData X R) j)
    (hj' : RouteCoupons.IsRail (κ := routeKeyData X R) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j').1 =
      (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j).1) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).dupIdx j j' hj hj' hjj)) := by
  obtain ⟨sh, e⟩ := routeRail_nameLetter X R hj
  have e1 : (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j).1 = (routeTable X R).L.strand sh :=
    congrArg Prod.fst e
  have e' : RouteCoupons.nameLetterOf (κ := routeKeyData X R) j' =
      ((routeTable X R).L.strand sh, (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j').2) :=
    Prod.ext (hjj.trans e1) rfl
  have hs : tablePerm D DL DR C X.fixed X.finite (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  have hs' : tablePerm D DL DR C X.fixed X.finite (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j') = 1 := by
    rw [e']
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  exact routeDup_liftNatural (routeCouponsAt X R) (routeTypedCouponsOf X R) (tablePerm_dual D DL DR C X.fixed X.finite)
    hB1 hf hfT (routeNames_nodup X R) hj hj' hjj hs hs' fun ρ t => by
      rw [e, e']
      exact routeTD_dupGateData X R sh _ _ ρ t

end Route

end SymPlGH.Record.Direct
