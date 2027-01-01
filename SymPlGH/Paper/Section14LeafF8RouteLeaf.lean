module

public import SymPlGH.Paper.Section14LeafF8AssemblyInterface
public import SymPlGH.Paper.Section14LeafF8Passages
public import SymPlGH.Paper.Section14LeafF8PermitFacts

/-!
# The route data of the leaf of `F₈` (Section 14, "A leaf with two lists")

At a decoder coupon of the constant weight at the half-degree one, the output word is the dual field current of a
label `x` of `Bank_L` whose carried atom chart reaches `T`, the dual carrier and the strand `A_R`. In the coordinates of
these three letters:

* the blocks of the letters along the slots of the regular tuples are hermitian, commute along the slots when the fused
  crossing is monomial (`slotBlock_herm`, `slotBlock_comm`), and on the slots of the copies `D_{c_{t₁}}`, `D_{c_{t₃}}`
  follow the laws of the leaf (`law_current`, `law_mate`, `law_strand`): the lifts of the letters keep the variants of
  the sources (`KeepsSources`, `keepsSources_inv`, `keepsSources_wordPerm`);
* the blocks of the word are the passage of the word of three letters (`wordW`);
* the coupon is the readout `Σ t_σ ⊗ λ_y ⊗ e_y` (`decoder_entry`), and the readout is live;

so the route data of the leaf hold (`routeLeafInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner
  SymPlGH.Decision.Even.Exist SymPlGH.Paper.MonoFrame SymPlGH.Paper.LeafF8.Column SymPlGH.Paper.LeafF8.Leaf
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

/-! ## The lifts keep the variants of the sources -/

/-- A permutation of the variants sending every variant of a source to the variant of a source. -/
def KeepsSources (g : Equiv.Perm (ClassVariant D DL DR C)) : Prop :=
  ∀ u : NativeSourceUnit period phasePeriod, ∃ u', g (sourceVariant D DL DR C u) = sourceVariant D DL DR C u'

theorem keepsSources_mul {g h : Equiv.Perm (ClassVariant D DL DR C)} (hg : KeepsSources g) (hh : KeepsSources h) :
    KeepsSources (g * h) := by
  intro u
  obtain ⟨u₁, h₁⟩ := hh u
  obtain ⟨u₂, h₂⟩ := hg u₁
  exact ⟨u₂, by rw [Equiv.Perm.mul_apply, h₁, h₂]⟩

/-- **The inverse of a permutation keeping the variants of the sources keeps them**: the variants of the sources are
finitely many. -/
theorem keepsSources_inv {g : Equiv.Perm (ClassVariant D DL DR C)} (hg : KeepsSources g) : KeepsSources g⁻¹ := by
  classical
  intro u
  let S : Finset (ClassVariant D DL DR C) :=
    Finset.univ.filter fun v => ∃ u : NativeSourceUnit period phasePeriod, v = sourceVariant D DL DR C u
  have hsub : S.map g.toEmbedding ⊆ S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨u₀, rfl⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨u', hu'⟩ := hg u₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'⟩
  have heq : S.map g.toEmbedding = S := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])
  have hmem : sourceVariant D DL DR C u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩
  rw [← heq] at hmem
  obtain ⟨v, hv, hgv⟩ := Finset.mem_map.mp hmem
  obtain ⟨u', rfl⟩ := (Finset.mem_filter.mp hv).2
  refine ⟨u', ?_⟩
  rw [← hgv]
  simp

include fourier in
/-- Every letter of the lifted letters of the route keeps the variants of the sources. -/
theorem keepsSources_sigma (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :
    KeepsSources ((lifted X).σ a) :=
  fun u => sourceVariants_closed D DL DR C X.fixed X.finite fourier _ u

include fourier in
theorem keepsSources_wordPerm :
    ∀ w : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)), KeepsSources (wordPerm (lifted X).σ w)
  | [] => fun u => ⟨u, rfl⟩
  | a :: w => keepsSources_mul (keepsSources_wordPerm w) (keepsSources_sigma X fourier a)

/-! ## The blocks of a lifted letter -/

theorem labelledName_block_congr {n n' : ℕ} (h : n' = n) (hn : n ∈ (routeKeyData X (routeTyping X)).names)
    (hn' : n' ∈ (routeKeyData X (routeTyping X)).names) (o : Bool) (c : VariantCode D DL DR C) (a b) :
    passageBlock (((routeLabelledName X (routeTyping X) n' hn').carrier o).pass c) a b =
      (passageBlock (((routeLabelledName X (routeTyping X) n hn).carrier o).pass c) a b).submatrix
        (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim h))
        (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim h)) := by
  subst h
  rfl

/-- **The block of a lifted letter at a copy** is the block of its name at the copy moved by the lift. -/
theorem letterCarrier_block (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) {n : ℕ}
    (hn : n ∈ (routeKeyData X (routeTyping X)).names) (hj : (routeKeyData X (routeTyping X)).names[nameOf j] = n)
    (v : ClassVariant D DL DR C) (a b) :
    passageBlock ((letterCarrier X l j).pass (.inl v)) a b =
      (passageBlock (((routeLabelledName X (routeTyping X) n hn).carrier (orientOf j)).pass (.inl (l v))) a b).submatrix
        (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj))
        (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj)) :=
  labelledName_block_congr X hj hn _ (orientOf j) (.inl (l v)) a b


/-! ## The laws of the three letters at the copies -/


include fourier in
/-- **The dual field current at a copy of a source**: a label is kept on `t_false` and displaced by `2` on `t_true`. -/
theorem law_current (x : DL.Label) (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (hj : (routeKeyData X (routeTyping X)).names[nameOf j] = currentLetter X x) (ho : orientOf j = true)
    (c : VariantCode D DL DR C) (a b : (routeFamily X).X c) (v : ClassVariant D DL DR C) (hc : c = .inl v)
    (hv : ∃ u, l v = sourceVariant D DL DR C u) (σ : Bool) :
    passageBlock ((letterCarrier X l j).pass c) a b *ᵥ
        (fun y => pieceVec X x σ (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) y)) =
      if ptLabel X ⟨c, b⟩ = ptLabel X ⟨c, a⟩ + (if σ then 2 else 0) then
        (fun y => pieceVec X x σ (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) y)) else 0 := by
  subst hc
  obtain ⟨u, hu⟩ := hv
  rw [letterCarrier_block X l j (letter_mem_names X _) hj v a b, ho, cast_mulVec,
    pieceMoves X fourier u u x (l v) (Or.inl hu) σ a b]
  show _ = if classNum DR.control.conjugate b = classNum DR.control.conjugate a + _ then _ else _
  split_ifs <;> rfl

include fourier in
/-- **The dual carrier at a copy of a source**: a label is reflected at the class of the colour on `λ_y`. -/
theorem law_mate (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (hj : (routeKeyData X (routeTyping X)).names[nameOf j] = mateLetter X) (ho : orientOf j = true)
    (c : VariantCode D DL DR C) (a b : (routeFamily X).X c) (v : ClassVariant D DL DR C) (hc : c = .inl v)
    (hv : ∃ u, l v = sourceVariant D DL DR C u) (y : Fin 8) :
    passageBlock ((letterCarrier X l j).pass c) a b *ᵥ
        (fun i => carrierVec X y (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) i)) =
      if ptLabel X ⟨c, b⟩ = 2 * (y.val : ZMod 4) - ptLabel X ⟨c, a⟩ then
        (fun i => carrierVec X y (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) i)) else 0 := by
  subst hc
  obtain ⟨u, hu⟩ := hv
  rw [letterCarrier_block X l j (letter_mem_names X _) hj v a b, ho, cast_mulVec,
    carrierReflects X fourier u u (l v) (Or.inl hu) y a b]
  show _ = if classNum DR.control.conjugate b = 2 * (y.val : ZMod 4) - classNum DR.control.conjugate a then _ else _
  split_ifs <;> rfl

include fourier in
/-- **The strand `A_R` at a copy of a source**: a label is kept at every colour. -/
theorem law_strand (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (hj : (routeKeyData X (routeTyping X)).names[nameOf j] = (routeTable X (routeTyping X)).L.strandR)
    (ho : orientOf j = false)
    (c : VariantCode D DL DR C) (a b : (routeFamily X).X c) (v : ClassVariant D DL DR C) (hc : c = .inl v)
    (hv : ∃ u, l v = sourceVariant D DL DR C u) (y : Fin ((routeTable X (routeTyping X)).alphabet.dim (routeKeyData X (routeTyping X)).names[nameOf j])) :
    passageBlock ((letterCarrier X l j).pass c) a b *ᵥ Pi.single y 1 =
      if ptLabel X ⟨c, a⟩ = ptLabel X ⟨c, b⟩ then Pi.single y 1 else 0 := by
  subst hc
  obtain ⟨u, hu⟩ := hv
  have hs : (Pi.single y 1 : Fin ((routeTable X (routeTyping X)).alphabet.dim (routeKeyData X (routeTyping X)).names[nameOf j]) → ℂ) =
      fun i => (Pi.single (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) y) 1 : Fin ((routeTable X (routeTyping X)).alphabet.dim (routeTable X (routeTyping X)).L.strandR) → ℂ)
        (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) i) := by
    funext i
    by_cases h : i = y
    · subst h; simp
    · rw [Pi.single_apply, if_neg h, Pi.single_apply, if_neg (fun e => h (Fin.cast_injective _ e))]
  have hy : Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) y = Fin.cast (dim_strandR X).symm (Fin.cast (dim_strandR X)
      (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj) y)) := by ext; rfl
  rw [hs, letterCarrier_block X l j (strandR_mem_names X) hj v a b, ho, cast_mulVec, hy,
    strandExchanges X fourier u u (l v) (Or.inl hu) _ a b, ← hy]
  have hiff : (a = b) ↔ classNum DR.control.conjugate a = classNum DR.control.conjugate b :=
    ⟨fun h => h ▸ rfl, fun h => classNum_injective D.presentation.field.complexEmbedding DR.control.conjugate
      DR.control.compatible fourier h⟩
  show _ = if classNum DR.control.conjugate a = classNum DR.control.conjugate b then _ else _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl


/-! ## Hermitian commuting blocks -/

/-- The blocks of a lifted letter along the slots of two regular tuples. -/
abbrev slotBlock (l : Equiv.Perm (ClassVariant D DL DR C)) (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
    (s' s : RegTup X) (i : Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) :
    Matrix (Fin ((lifted X).dim j)) (Fin ((lifted X).dim j)) ℂ :=
  passageBlock ((letterCarrier X l j).pass (routeSort X i)) (s'.1 i) (s.1 i)

theorem slotBlock_herm (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (s' s : RegTup X)
    (i : Fin (Fintype.card (routeFamily X).Pt - 2 + 2)) : (slotBlock X l j s' s i)ᴴ = slotBlock X l j s' s i :=
  (((letterCarrier X l j).magic (routeSort X i)).hermitian (s'.1 i) (s.1 i)).eq

/-- **The blocks of a lifted letter at distinct slots commute** when the fused crossing is monomial: the points of a
regular tuple at distinct slots are distinct. -/
theorem slotBlock_comm (hmono : FusedMono (routeFamily X)) (l : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (s' s : RegTup X) :
    (List.ofFn fun i => slotBlock X l j s' s i).Pairwise Commute := by
  rw [List.pairwise_ofFn]
  intro i i' hii'
  have hne : i ≠ i' := ne_of_lt hii'
  have h := monoBlocksCommute (routeFamily X) hmono (letterCarrier X l j) ⟨routeSort X i, s.1 i⟩
    ⟨routeSort X i, s'.1 i⟩ ⟨routeSort X i', s.1 i'⟩ ⟨routeSort X i', s'.1 i'⟩ (fun e => hne (s.2 e))
    (fun e => hne (s'.2 e))
  have e : ∀ i, (routeFamily X).carrierBlock (letterCarrier X l j) ⟨routeSort X i, s'.1 i⟩ ⟨routeSort X i, s.1 i⟩ =
      slotBlock X l j s' s i := fun i =>
    (routeFamily X).carrierBlock_mk (letterCarrier X l j) (routeSort X i) (s'.1 i) (s.1 i)
  rw [e, e] at h
  exact h


/-! ## The readout of the decoder -/

theorem sum_fin_append {Z : Type} [Fintype Z] [DecidableEq Z] (F : (Fin (1 + 2) → Z) → ℂ) :
    ∑ c, F c = ∑ a : Fin 1 → Z, ∑ b : Fin 2 → Z, F (Fin.append a b) := by
  rw [← (Fin.appendEquiv 1 2).sum_comp, Fintype.sum_prod_type]
  rfl

theorem matT_star (u w : Fin 8) : star (matT u w) = matT u w := by
  simp only [matT]
  split_ifs <;> simp

theorem fine_length (k : EntranceTableKey D period phasePeriod DL DR) :
    ((routeLetters X).fine (tableLetterIndex D DL DR k)).length = (entranceTableSegment D DL DR C k).arity := by
  rw [(routeLetters X).fine_index k]
  change ((routeLetters X).letter k).fine.length = _
  rw [(routeLetters X).fine_segment k, List.length_ofFn]

include fourier in
/-- **The readout of the constant weight at the half-degree one, entry by entry** (Section 14, "A leaf with two lists"):
the decoder of `m` is read on a label `x` of `Bank_L` whose carried atom chart reaches `T`, its field word is the dual
field current of `x` followed by the dual carrier, and its entry at the coordinates `i₁` of the current, `i₂` of the
carrier and the colour `y` is `(t_false + t_true)(i₁) λ_y(i₂)`. -/
theorem decoder_entry (m : NormalState D period true) (hm : m.1.2.val = 0)
    (hf : ∀ k, D.presentation.field.complexEmbedding (D.presentation.rightFields.get
      ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k) = 1) :
    ∃ x : DL.Label,
      ((L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ) *ᵥ (fun p => matT p.1 p.2) =
        (fun p => matT p.1 p.2)) ∧
      (routeTableInputs X).fieldWord true m = [(currentLetter X x, true), (mateLetter X, true)] ∧
      ∀ (i₁ : Fin ((routeTable X (routeTyping X)).alphabet.dim (currentLetter X x)))
        (i₂ : Fin ((routeTable X (routeTyping X)).alphabet.dim (mateLetter X))) (y : Fin 8),
        (routeLetters X).K.complexEmbedding ((routeDD X true m).entry [i₁.val, i₂.val, y.val]) =
          (pieceVec X x false i₁ + pieceVec X x true i₁) * carrierVec X y i₂ := by
  obtain ⟨x, rows, mass, inst, chart, positive, contained, htag, hmass, rowsT, -, hword, hentry, hplaced⟩ :=
    SymPlGH.Paper.LeafF8.routeDecoder_F8 DR.control.compatible fourier X (period_gt_three (C := C) fourier) m hm hf
  rw [htag] at hword hentry hplaced
  subst hmass
  refine ⟨x, ?_, ?_, ?_⟩
  · set sc : ℂ := ((Real.sqrt ((8 : ℕ) : ℝ) : ℝ) : ℂ) with hsc
    have hsc0 : sc ≠ 0 := by
      rw [hsc]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcol : ∀ p : Fin 8 × Fin 8, fieldRangeInclusion D.presentation.field.complexEmbedding rows 8 p
        (fieldReaderClass rows 0) = sc⁻¹ * matT p.1 p.2 := by
      rintro ⟨u, w⟩
      simp only [fieldRangeInclusion, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, rowsT, matT_star]
      rw [hsc]
    funext p
    have h := congrFun (congrFun contained p) (fieldReaderClass rows 0)
    rw [Matrix.mul_apply, hcol] at h
    simp only [hcol] at h
    have h' : ∑ q, (L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ) p q * matT q.1 q.2 = matT p.1 p.2 := by
      have := congrArg (fun z => sc * z) h
      simp only [Finset.mul_sum] at this
      rw [← mul_assoc, mul_inv_cancel₀ hsc0, one_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, mul_comm sc, mul_assoc, ← mul_assoc sc, mul_inv_cancel₀ hsc0, one_mul]
    exact h'
  · rw [EvenTableInputs.ofData_fieldWord, hword]
    rfl
  · intro i₁ i₂ y
    obtain ⟨u, hk⟩ := currentKey_eq X fourier x
    have hL₂ : ((routeLetters X).fine (mateLetter X)).length = 1 := (fine_length X _).trans rfl
    have hL₁ : ((routeLetters X).fine (currentLetter X x)).length = 2 := by
      show ((routeLetters X).fine (tableLetterIndex D DL DR (fieldCurrentKey D DL DR false x _))).length = 2
      rw [hk, fine_length]
      rfl
    have hW : ∀ (a : Fin 1 → Fin 8 ⊕ Fin 8) (b : Fin 2 → Fin 8 ⊕ Fin 8),
        wordEmbed (routeLetters X).fine (routeLetters X).embed [(mateLetter X, false), (currentLetter X x, false)]
          [i₂.val, i₁.val] (List.ofFn (Fin.append a b)) =
        (routeLetters X).embed (mateLetter X) i₂.val (List.ofFn a) *
          (routeLetters X).embed (currentLetter X x) i₁.val (List.ofFn b) := by
      intro a b
      simp only [wordEmbed, orFine, orEmbed, Bool.false_eq_true, ite_false, List.ofFn_fin_append, hL₂, hL₁]
      rw [List.take_left' (by simp), List.drop_left' (by simp), List.take_of_length_le (by simp),
        List.drop_of_length_le (by simp)]
      simp [wordEmbed]
    have he := hentry [i₁.val, i₂.val] y
    rw [hword] at he
    change (routeLetters X).K.complexEmbedding ((routeDD X true m).entry ([i₁.val, i₂.val] ++ [y.val])) = _
    rw [he, map_sum, sum_fin_append]
    simp only [map_mul, (routeLetters X).ι_emb, hplaced, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, hW, Fin.append_left, Fin.append_right]
    have hS : ∑ b : Fin 2 → Fin 8 ⊕ Fin 8, (∑ p : Fin 8 × Fin 8, if b = leftPins p then matT p.1 p.2 else 0) *
        (routeLetters X).K.complexEmbedding ((routeLetters X).embed (currentLetter X x) i₁.val (List.ofFn b)) =
        pieceVec X x false i₁ + pieceVec X x true i₁ := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [pieceVec, orEmbed, Bool.false_eq_true, ite_false, ← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [matT_eq]
      rfl
    rw [← hS]
    simp only [carrierVec, orEmbed, Bool.false_eq_true, ite_false, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
    ring


/-! ## The route data at the words of a decoder coupon -/

theorem lift_keeps {l : Equiv.Perm (ClassVariant D DL DR C)} (hl : KeepsSources l)
    {ρ : Equiv.Perm (ClassVariant D DL DR C)} {t₁ t₃ : NativeSourceUnit period phasePeriod}
    (hρ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ρ v = sourceVariant D DL DR C t₁ ∨ ρ v = sourceVariant D DL DR C t₃)
    (v : ClassVariant D DL DR C) (hv : v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) :
    ∃ u, (l * ρ) v = sourceVariant D DL DR C u := by
  rw [Equiv.Perm.mul_apply]
  rcases hρ v hv with h | h <;> rw [h] <;> exact hl _

include fourier in
/-- **The route data of the leaf at the words of a decoder coupon**: for an input word `wi = []`, an output word `wo`,
the dual field current of a label `x` of `Bank_L` reaching `T`, the dual carrier and the strand `A_R`, and a matrix `M`
of the coupon whose entries are those of the decoder. -/
theorem leafInputs_words (m : NormalState D period true) (t₁ t₃ : NativeSourceUnit period phasePeriod)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hmono : FusedMono (routeFamily X))
    (hρ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ρ v = sourceVariant D DL DR C t₁ ∨ ρ v = sourceVariant D DL DR C t₃)
    (x : DL.Label)
    (hP : (L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ) *ᵥ (fun p => matT p.1 p.2) =
        (fun p => matT p.1 p.2))
    (hE : ∀ (i₁ : Fin ((routeTable X (routeTyping X)).alphabet.dim (currentLetter X x)))
        (i₂ : Fin ((routeTable X (routeTyping X)).alphabet.dim (mateLetter X))) (y : Fin 8),
        (routeLetters X).K.complexEmbedding ((routeDD X true m).entry [i₁.val, i₂.val, y.val]) =
          (pieceVec X x false i₁ + pieceVec X x true i₁) * carrierVec X y i₂)
    (wi wo : List (Fin (2 * (routeKeyData X (routeTyping X)).names.length)))
    (M : Matrix (WordIdx (lifted X).dim wo) (WordIdx (lifted X).dim wi) (routeLetters X).K.K)
    (hwi : wi = [])
    (hwo : wo = [(routeDatumAt X (routeTyping X)).lo (currentLetter X x, true),
      (routeDatumAt X (routeTyping X)).lo (mateLetter X, true),
      (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.strand true, false)])
    (hM : ∀ o i, M o i = (routeDD X true m).entry (idxList (routeDatumAt X (routeTyping X)).dim wo o)) :
    ∃ (Y₁ Y₂ Col : Type) (_ : Fintype Y₁) (_ : DecidableEq Y₁) (_ : Fintype Y₂) (_ : DecidableEq Y₂)
      (_ : Fintype Col) (_ : DecidableEq Col)
      (e : WordIdx (lifted X).dim wo ≃ Y₁ × (Y₂ × (Col × Unit)))
      (B₁ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₁ Y₁ ℂ)
      (B₂ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Y₂ Y₂ ℂ)
      (B₃ : RegTup X → RegTup X → Fin (Fintype.card (routeFamily X).Pt - 2 + 2) → Matrix Col Col ℂ)
      (cls : Col → ZMod 4) (t : Bool → Y₁ → ℂ) (lam : Col → Y₂ → ℂ),
      LeafLaws B₁ B₂ B₃ (DSlots X t₁ t₃) (labelOf X) cls t lam ∧
      (∀ q s, wordBlocks (lifted X).σ (letterW X) wo (leftLift (lifted X).σ wo ρ) q s =
        (wordW B₁ B₂ B₃ q s).submatrix e e) ∧
      (letI := wordIdxFintype (lifted X).dim wi; letI := wordIdxDecEq (lifted X).dim wi
       ∀ (q : RegTup X) (y : WordIdx (lifted X).dim wi),
        embMat (M ⊗ₖ (1 : Matrix (routeTDatum X).Reg (routeTDatum X).Reg _)) *ᵥ
          (embMat (wordPassageAt (lifted X).σ ((lifted X).passage (routeTD_laws X (routeTyping X))) wi
            (leftLift (lifted X).σ wi ρ)).c *ᵥ ev (rb X q) y) =
        fun p => (∑ y', ∑ σ, comp t lam σ y') (e p.1) * rb X q p.2) ∧
      (∃ y, lam y ≠ 0) ∧ ∀ σ, t σ ≠ 0 := by
  subst hwi hwo
  set C₀ := routeDatumAt X (routeTyping X) with hC₀
  set a₁ := C₀.lo (currentLetter X x, true) with ha₁
  set a₂ := C₀.lo (mateLetter X, true) with ha₂
  set a₃ := C₀.lo ((routeTable X (routeTyping X)).L.strand true, false) with ha₃
  have u₁ := untypedLetter_lo C₀ (x := (currentLetter X x, true)) (letter_mem_names X _)
  have u₂ := untypedLetter_lo C₀ (x := (mateLetter X, true)) (letter_mem_names X _)
  have u₃ := untypedLetter_lo C₀ (x := ((routeTable X (routeTyping X)).L.strand true, false)) (strandR_mem_names X)
  have hj₁ : (routeKeyData X (routeTyping X)).names[nameOf a₁] = currentLetter X x := congrArg Prod.fst u₁
  have ho₁ : orientOf a₁ = true := congrArg Prod.snd u₁
  have hj₂ : (routeKeyData X (routeTyping X)).names[nameOf a₂] = mateLetter X := congrArg Prod.fst u₂
  have ho₂ : orientOf a₂ = true := congrArg Prod.snd u₂
  have hj₃ : (routeKeyData X (routeTyping X)).names[nameOf a₃] = (routeTable X (routeTyping X)).L.strandR :=
    congrArg Prod.fst u₃
  have ho₃ : orientOf a₃ = false := congrArg Prod.snd u₃
  have h₃ : (lifted X).dim a₃ = 8 := (congrArg (routeTable X (routeTyping X)).alphabet.dim hj₃).trans (dim_strandR X)
  set l₀ := leftLift (lifted X).σ [a₁, a₂, a₃] ρ with hl₀
  set l₁ := (lifted X).σ a₁ * l₀ with hl₁
  set l₂ := (lifted X).σ a₂ * l₁ with hl₂
  have k₀ : KeepsSources (wordPerm (lifted X).σ [a₁, a₂, a₃])⁻¹ :=
    keepsSources_inv (keepsSources_wordPerm X fourier _)
  have hv₀ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ∃ u, l₀ v = sourceVariant D DL DR C u := fun v hv => lift_keeps k₀ hρ v hv
  have hv₁ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ∃ u, l₁ v = sourceVariant D DL DR C u := fun v hv => by
    obtain ⟨u, hu⟩ := hv₀ v hv
    obtain ⟨u', hu'⟩ := keepsSources_sigma X fourier a₁ u
    exact ⟨u', by rw [hl₁, Equiv.Perm.mul_apply, hu, hu']⟩
  have hv₂ : ∀ v, (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) →
      ∃ u, l₂ v = sourceVariant D DL DR C u := fun v hv => by
    obtain ⟨u, hu⟩ := hv₁ v hv
    obtain ⟨u', hu'⟩ := keepsSources_sigma X fourier a₂ u
    exact ⟨u', by rw [hl₂, Equiv.Perm.mul_apply, hu, hu']⟩
  have hslot : ∀ i ∈ DSlots X t₁ t₃, ∃ v, routeSort X i = .inl v ∧
      (v = sourceVariant D DL DR C t₁ ∨ v = sourceVariant D DL DR C t₃) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  refine ⟨Fin ((lifted X).dim a₁), Fin ((lifted X).dim a₂), Fin ((lifted X).dim a₃), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Equiv.refl _,
    slotBlock X l₀ a₁, slotBlock X l₁ a₂, slotBlock X l₂ a₃, fun y => (y.val : ZMod 4),
    fun σ y => pieceVec X x σ (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj₁) y),
    fun y i => carrierVec X (Fin.cast h₃ y) (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj₂) i),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨slotBlock_herm X l₀ a₁, slotBlock_herm X l₁ a₂, slotBlock_herm X l₂ a₃, slotBlock_comm X hmono l₀ a₁,
      slotBlock_comm X hmono l₁ a₂, slotBlock_comm X hmono l₂ a₃, ?_, ?_, ?_⟩
    · intro s' s i hi σ
      obtain ⟨v, hc, hv⟩ := hslot i hi
      exact law_current X fourier x l₀ a₁ hj₁ ho₁ _ (s'.1 i) (s.1 i) v hc (hv₀ v hv) σ
    · intro s' s i hi y
      obtain ⟨v, hc, hv⟩ := hslot i hi
      exact law_mate X fourier l₁ a₂ hj₂ ho₂ _ (s'.1 i) (s.1 i) v hc (hv₁ v hv) (Fin.cast h₃ y)
    · intro s' s i hi y
      obtain ⟨v, hc, hv⟩ := hslot i hi
      exact law_strand X fourier l₂ a₃ hj₃ ho₃ _ (s'.1 i) (s.1 i) v hc (hv₂ v hv) y
  · intro q s
    rfl
  · intro q y
    funext ⟨o, r⟩
    simp only [embMat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    simp only [wordPassageAt, RefPassage.trivial, Matrix.of_apply, ev, map_mul, apply_ite (routeLetters X).K.complexEmbedding,
      map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Fintype.sum_unique, Equiv.refl_apply]
    rw [one_mul]
    congr 1
    obtain ⟨o₁, o₂, o₃, ⟨⟩⟩ := o
    rw [hM]
    change (routeLetters X).K.complexEmbedding ((routeDD X true m).entry [o₁.val, o₂.val, o₃.val]) = _
    refine (hE (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj₁) o₁)
      (Fin.cast (congrArg (routeTable X (routeTyping X)).alphabet.dim hj₂) o₂) (Fin.cast h₃ o₃)).trans ?_
    simp only [comp, Fintype.sum_bool, Finset.sum_apply, Pi.add_apply]
    simp only [tens, Pi.single_apply, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · obtain ⟨⟨y₀, hy₀⟩, -⟩ := vectorsLive X fourier x hP
    refine ⟨Fin.cast h₃.symm y₀, ?_⟩
    have hc : Fin.cast h₃ (Fin.cast h₃.symm y₀) = y₀ := by ext; rfl
    simp only [hc]
    exact cast_ne_zero _ _ hy₀
  · intro σ
    exact cast_ne_zero _ _ ((vectorsLive X fourier x hP).2 σ)


/-! ## The route data of the leaf -/

include fourier in
/-- **The route data of the leaf** (Section 14, "A leaf with two lists"): at every entrance of the route of an `F₈`
datum, at the normalized state `m` of the shore `R` of a weight `f` equal to `1` at every colour at the grade one (the
half-degree one), for all sources `t₁`, `t₃` and every right lift `ρ`, the route data of the leaf hold. -/
theorem routeLeafInputs (m : NormalState D period true) (hm : m.1.2.val = 0)
    (hf : ∀ k, D.presentation.field.complexEmbedding (D.presentation.rightFields.get
      ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k) = 1)
    (t₁ t₃ : NativeSourceUnit period phasePeriod) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    RouteLeafInputs X m t₁ t₃ ρ := by
  intro hmono hρ k hk
  obtain ⟨x, hP, hfw, hE⟩ := decoder_entry X fourier m hm hf
  obtain ⟨h, hw, -⟩ := id hk
  have hin : inWord X k = [] := routeSignature_input_nil (routeDatumAt X (routeTyping X)) k h (by rw [hw])
  have hout : outWord X k = [(routeDatumAt X (routeTyping X)).lo (currentLetter X x, true),
      (routeDatumAt X (routeTyping X)).lo (mateLetter X, true),
      (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.strand true, false)] := by
    refine (RecordDatum.signature_output_lt (R := (routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) k h).trans ?_
    show ((routeDatumAt X (routeTyping X)).couponWords ⟨k.val, h⟩).2.map (routeDatumAt X (routeTyping X)).lo = _
    rw [hw, hfw]
    rfl
  exact leafInputs_words X fourier m t₁ t₃ ρ hmono hρ x hP hE (inWord X k) (outWord X k)
    (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) k)
    hin hout (fun o i => routeMat_decoder X hk o i)

end SymPlGH.Paper.LeafF8.Permit
