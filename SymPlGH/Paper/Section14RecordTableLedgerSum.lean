module

public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ

/-!
# The sum of the table (Lemma 14.34)

The table `F` of a closed expansion sums to the value of the expansion (`PlusData.sum_F`): the block record has the
sum of the marginal when the decoders are injective and the marginal vanishes off the decoded labels
(`sum_blockRecord`); the marginal has the sum of the record on tuples (`sum_marginal`), which is the sum of the record
(`tupleRecord_sum`), the value of the expansion (`recOf_sum`).

The marginal vanishes off the decoded labels when the decoders cover the labels of their kinds
(`PlusData.DecodersCover`): at a nonzero entry the tuple is the tuple of the codes of a labelling, the label at an
occurrence is the code of a list and the label at the start of a run on a letter is a reader of the letter
(`kindIdx_vars`), and these are decoded. The data of the expansion at the entrance of the route has decoders that cover
the labels (`plusDataAt_decodersCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## The labels of the kind of a list -/

section Perms

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **The code of a label of the kind of a list is the code of a list.** -/
theorem getElem?_encode_of_kindIdx_zero : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e)
    (p : ℕ), (Expr.kindIdx e)[p]? = some 0 → ∃ g : G, (Expr.encode code hr e ℓ)[p]? = some (code g)
  | _, _, .coupon _, g, p, h => by
      rcases p with _ | p
      · exact ⟨g, rfl⟩
      · simp [Expr.kindIdx] at h
  | _, _, .id _, g, p, h => by
      rcases p with _ | p
      · exact ⟨g, rfl⟩
      · simp [Expr.kindIdx] at h
  | _, _, .read b, ℓ, p, h => by
      rcases p with _ | _ | p
      · exact ⟨ℓ.1, rfl⟩
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero b)
      · simp [Expr.kindIdx] at h
  | _, _, .comp f g, ℓ, p, h => by
      rcases p with _ | q
      · exact ⟨ℓ.1, rfl⟩
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.encode, List.getElem?_cons_succ]
        have hlf : (Expr.encode code hr f ℓ.2.1).length = (Expr.kindIdx f).length := by
          rw [Expr.length_encode, Expr.length_kindIdx]
        by_cases hq : q < (Expr.kindIdx f).length
        · rw [List.getElem?_append_left hq] at h
          rw [List.getElem?_append_left (hlf ▸ hq)]
          exact getElem?_encode_of_kindIdx_zero f ℓ.2.1 q h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by omega), hlf]
          exact getElem?_encode_of_kindIdx_zero g ℓ.2.2 _ h
  | _, _, .tensor f g, ℓ, p, h => by
      rcases p with _ | q
      · exact ⟨ℓ.1, rfl⟩
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.encode, List.getElem?_cons_succ]
        have hlf : (Expr.encode code hr f ℓ.2.1).length = (Expr.kindIdx f).length := by
          rw [Expr.length_encode, Expr.length_kindIdx]
        by_cases hq : q < (Expr.kindIdx f).length
        · rw [List.getElem?_append_left hq] at h
          rw [List.getElem?_append_left (hlf ▸ hq)]
          exact getElem?_encode_of_kindIdx_zero f ℓ.2.1 q h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by omega), hlf]
          exact getElem?_encode_of_kindIdx_zero g ℓ.2.2 _ h

end Perms

namespace PlusData

variable (P : PlusData)

/-- **The decoders cover the labels of their kinds**: the code of every list is decoded at a leaf, and every reader of
a letter at the start of a run on it. -/
structure DecodersCover : Prop where
  leaf : ∀ g : P.lists, (P.decodeLeaf (P.code g)).isSome
  start : ∀ (a : Fin P.R.letters) (i : Fin P.labels), i.val < P.readers a → (P.decodeStart a i).isSome

variable {P}

/-- **The decoder of a variable is injective.** -/
theorem decode_injective (c : CExpr P.R.signature) (j : ℕ) (a a' : Fin P.labels) (x : Fin (P.width c j) → Fin P.numbers)
    (h : P.decode c j a = some x) (h' : P.decode c j a' = some x) : a = a' := by
  unfold decode at h h'
  split_ifs at h h' with hk
  · obtain ⟨t, ht, e1⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t', ht', e2⟩ := Option.map_eq_some_iff.mp h'
    have i0 : Fin (P.width c j) := ⟨0, by simp [width, hk]⟩
    have htt : t' = t := congrFun (e2.trans e1.symm) i0
    subst htt
    exact P.decodeStart_injective _ a a' t' ht ht'
  · obtain ⟨t, ht, e1⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t', ht', e2⟩ := Option.map_eq_some_iff.mp h'
    have htt : t' = t := by
      funext k
      have := congrFun (e2.trans e1.symm) (Fin.cast (by simp [width, hk]) k)
      simpa using this
    subst htt
    exact P.decodeLeaf_injective a a' t' ht ht'

/-- **The marginal of the record vanishes off the decoded labels**, when the decoders cover the labels of their
kinds. -/
theorem decode_support (hcov : P.DecodersCover) (ws : WordProgram) (c : CExpr P.R.signature)
    {E : Expr P.R.signature [] []} {ps : List ℕ} (h : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin P.labels)
    (hz : marginal (CExpr.selectOf P.X ws h) (Expr.tupleRecord P.code (P.recOf E)) z ≠ 0) (j : Fin ps.length) :
    ∃ x, P.decode c j (z j) = some x := by
  classical
  unfold marginal at hz
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hwz : w ∘ CExpr.selectOf P.X ws h = z := (Finset.mem_filter.mp hw).2
  rw [Expr.tupleRecord_eq_sum P.code P.readers_le] at hne
  obtain ⟨ℓ, hℓ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hℓw : Expr.codeTuple P.code P.readers_le E ℓ = w := (Finset.mem_filter.mp hℓ).2
  have hzj : z j = Expr.codeTuple P.code P.readers_le E ℓ (CExpr.selectOf P.X ws h j) := by
    rw [hℓw, ← hwz]; rfl
  have hsel : ((CExpr.selectOf P.X ws h j) : ℕ) = ps[j] := rfl
  -- the code at a coordinate is the entry of the encoding there
  have henc : ∀ t : Fin P.labels, (Expr.encode P.code P.readers_le E ℓ)[ps[j]]? = some t → z j = t := by
    intro t ht
    rw [hzj]
    unfold Expr.codeTuple
    rw [List.get_eq_getElem]
    have hp := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hlt, hget⟩ := hp
    simp only [hsel]
    exact hget
  have hkv := (List.forall₂_iff_get.mp (kindIdx_vars P.X ws c h))
  have hlen : j.val < (CExpr.varKinds c).length := by rw [hkv.1]; exact j.isLt
  have hk : (Expr.kindIdx E)[ps[j.val]]? = some (kindCode (CExpr.varKinds c)[j.val]) := by
    simpa using hkv.2 j.val hlen j.isLt
  have hkindAt : P.kindAt c j = (CExpr.varKinds c)[j.val] := by
    simp only [kindAt, List.getD_eq_getElem _ _ hlen]
  unfold decode
  rcases hkd : (CExpr.varKinds c)[j.val] with _ | a
  · rw [hkd] at hk
    obtain ⟨g, hg⟩ := getElem?_encode_of_kindIdx_zero P.code P.readers_le E ℓ _ hk
    have hzg := henc _ hg
    have hns : ¬ (P.kindAt c j).isSome := by rw [hkindAt, hkd]; simp
    rw [dif_neg hns, hzg]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hcov.leaf g)
    rw [ht]
    exact ⟨_, rfl⟩
  · rw [hkd] at hk
    obtain ⟨t, ht, hlt⟩ := getElem?_encode_of_kindIdx P.code P.readers_le E ℓ _ a hk
    have hzt := henc _ ht
    have hs : (P.kindAt c j).isSome := by rw [hkindAt, hkd]; simp
    rw [dif_pos hs, hzt]
    have hget : (P.kindAt c j).get hs = a := by simp [hkindAt, hkd]
    rw [hget]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hcov.start a t hlt)
    rw [hy]
    exact ⟨_, rfl⟩

/-- **The table sums to the value of the expansion** (Lemma 14.34): when the decoders cover the labels of their
kinds, `∑_z F(z) = ι(value of the closed expansion)`. -/
theorem sum_F (hcov : P.DecodersCover) (ws : WordProgram) (c : CExpr P.R.signature)
    {E : Expr P.R.signature [] []} {ps : List ℕ} (h : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps)) :
    ∑ z, P.F ws c h z = P.ι (Expr.value P.R.letterDim P.R.signatureMat E () ()) := by
  unfold F
  rw [← map_sum]
  congr 1
  rw [sum_blockRecord (fun j => decode_injective c j) _ (fun z hz j => decode_support hcov ws c h z hz j),
    sum_marginal, Expr.tupleRecord_sum P.code P.readers_le, P.recOf_sum]

end PlusData

/-! ## The decoders at the entrance of the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

attribute [local instance] PlanarCounting.Statement.ExactFieldPresentation.numberField

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The decoders of the data of the expansion cover the labels of their kinds**: the code of every slot list is
decoded as its slot images, and every reader of a letter as a global slot. -/
theorem plusDataAt_decodersCover : (plusDataAt X R ex).DecodersCover where
  leaf g := by
    change (plusDecodeLeaf X R ex (textLabelCode (plusTDatum X R ex) g)).isSome
    unfold plusDecodeLeaf
    rw [dif_pos ⟨g, rfl⟩]
    rfl
  start a i hi := by
    change i.val < (plusRD X R ex).readerCount a at hi
    change (plusDecodeStart X R ex a i).isSome
    have e := plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) 1 a
    unfold plusDecodeStart
    rw [dif_pos (by rw [e]; exact hi)]
    rfl

end Route

end SymPlGH.Paper.Section14Record
