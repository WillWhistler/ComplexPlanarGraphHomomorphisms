module

public import SymPlGH.Paper.Section14LeafF8PassagesNames
public import SymPlGH.Paper.Section14LeafF8PassagesBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the copies `D_{c₁}`, `D_{c₃}` through the letters of the readout of `F₈` (Section 14)

The four statements of the passages of the decoder word `M̂_f^∨ W^{(3)} A_R` of the readout of the constant weight at
the half-degree one ("A leaf with two lists"), at every entrance of the route of an `F₈` datum:

* `carrierReflects`: a label `K` passing the dual carrier on `λ_y` returns as `2J - K`, `J` the class of `y`: the dual
  carrier has odd half-degree, its class passage is the reflection on each line of the carrier, and `λ_y` lives on the
  line of `y`;
* `pieceMoves`: a label passing the dual field current of any label `x` of `Bank_L` on `t_s` is kept (`s` false) or
  displaced by `2`: the block of the restricted cable slides along the carried atom chart, and the transposed cable of
  `c_t` is the cable from the other side, which keeps or displaces the labels on the two pieces of `T`;
* `strandExchanges`: a label passes the strand `A_R` at a colour unchanged;
* `vectorsLive`: some `λ_y` is nonzero, and, when the carried atom chart of `x` reaches `T`, both `t_s` are nonzero,
  since each piece of `T` meets `T`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped Matrix

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## Vectors in the coordinates of a letter -/

/-- The chart of the packet of a key against the adjoint of the coordinates of its letter is the chart `J` of the
letter. -/
theorem chart_mul_letterChange (k : EntranceTableKey D period phasePeriod DL DR) :
    (entranceTableSegment D DL DR C k).packet.cut.chart * (letterChange (routeLetters X) k)ᴴ =
      ((routeLetters X).J k).submatrix id (letterCoordEquiv (routeLetters X) k) := by
  have h : (entranceTableSegment D DL DR C k).packet.cut.chart *
      ((entranceTableSegment D DL DR C k).packet.cut.chartᴴ * (routeLetters X).J k) = (routeLetters X).J k := by
    rw [← Matrix.mul_assoc, ← (routeLetters X).range k, Matrix.mul_assoc, (routeLetters X).iso k, Matrix.mul_one]
  rw [letterChange, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  ext i j
  exact congrFun (congrFun h i) _

/-- **A vector read against the coordinates of a letter** is the conjugate coordinates of the letter applied to the
transposed chart of its packet. -/
theorem letterVec (k : EntranceTableKey D period phasePeriod DL DR)
    (w : (Fin (entranceTableSegment D DL DR C k).arity → Fin 8 ⊕ Fin 8) → ℂ) :
    (fun b : Fin ((routeLetters X).dim (tableLetterIndex D DL DR k)) => ∑ c, w c *
        (routeLetters X).K.complexEmbedding ((routeLetters X).embed (tableLetterIndex D DL DR k) b.val (List.ofFn c))) =
      (letterChange (routeLetters X) k).map star *ᵥ ((entranceTableSegment D DL DR C k).packet.cut.chartᵀ *ᵥ w) := by
  have hT : (letterChange (routeLetters X) k).map star * (entranceTableSegment D DL DR C k).packet.cut.chartᵀ =
      (((routeLetters X).J k).submatrix id (letterCoordEquiv (routeLetters X) k))ᵀ := by
    rw [← chart_mul_letterChange X k, Matrix.transpose_mul]
    rfl
  rw [Matrix.mulVec_mulVec, hT]
  funext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  congr 1
  exact (routeLetters X).embed_read k (Fin.cast ((routeLetters X).dim_index k) b) c

/-- A conjugated block applied to a conjugated vector. -/
theorem conj_mulVec_conj {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ) (hU : Uᴴ * U = 1)
    (N : Matrix n n ℂ) (y : n → ℂ) : (U * N * Uᴴ) *ᵥ (U *ᵥ y) = U *ᵥ (N *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- A renumbered block applied to a renumbered vector. -/
theorem cast_mulVec {m n : ℕ} (e : n = m) (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    M.submatrix (Fin.cast e) (Fin.cast e) *ᵥ (fun b => v (Fin.cast e b)) = fun b => (M *ᵥ v) (Fin.cast e b) := by
  subst e
  rfl


/-! ## The dual carrier -/

variable (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

/-- The range projector of the carrier read at a colour `y`, in the classes of the carrier: the row `y` of the carry
chart. -/
abbrev carryRow (y : Fin 8) : carrierFine D DR → ℂ := fun f =>
  (D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
    (C.coarse (mateTag X).power)).carryChart y f

/-- **The vector `λ_y` is the row `y` of the carry chart** in the conjugate coordinates of the letter of the dual
carrier. -/
theorem carrierVec_eq (y : Fin 8) :
    carrierVec X y = fun b => ((carrierChange X (mateTag X)).map star *ᵥ carryRow X y) (Fin.cast (dim_letter X _) b) := by
  have hcut : (entranceTableSegment D DL DR C (.inl (.inl (mateTag X)))).packet.cut.chartᵀ *ᵥ
      (fun c => ((D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse (mateTag X).power)).carryChart * (C.packetAt DL.control (mateTag X)).val.cut.chartᴴ) y c) =
      carryRow X y := by
    have hiso : (D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse (mateTag X).power)).carryChart * (C.packetAt DL.control (mateTag X)).val.cut.chartᴴ *
        (C.packetAt DL.control (mateTag X)).val.cut.chart =
        (D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
          (C.coarse (mateTag X).power)).carryChart := by
      rw [Matrix.mul_assoc, (C.packetAt DL.control (mateTag X)).val.cut.isometry, Matrix.mul_one]
    funext f
    have hf := congrFun (congrFun hiso y) f
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hf
  have h := letterVec X (.inl (.inl (mateTag X)))
    (fun c => ((D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
        (C.coarse (mateTag X).power)).carryChart * (C.packetAt DL.control (mateTag X)).val.cut.chartᴴ) y c)
  rw [hcut] at h
  funext b
  refine Eq.trans ?_ (congrFun h (Fin.cast (dim_letter X _) b))
  simp only [carrierVec, orEmbed, Bool.false_eq_true, ite_false]
  rfl


include C fourier in
theorem period_gt_three : 3 < period := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  obtain ⟨m, hm⟩ := h8
  have := C.large
  omega

include fourier in
/-- The dual carrier has odd half-degree: its power is `period - 1`, and `8` divides the period. -/
theorem mateTag_odd : (mateTag X).power.val % 2 = 1 := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have hp := period_gt_three (C := C) fourier
  rw [(stringLabel_one (C := C) X.divides X.twoPower hp).2.2.2.1]
  omega

include fourier in
/-- The row `y` of the carry chart lives on the class of `y`. -/
theorem carryRow_support (y : Fin 8) (f : carrierFine D DR) (hf : carryRow X y f ≠ 0) :
    classNum DR.control.conjugate f = (y.val : ZMod 4) := by
  have hy : fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y = f := by
    by_contra hne
    apply hf
    show (if fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y = f then _
      else _) = _
    rw [if_neg hne]
  rw [← hy, classNum_fieldReaderClass D.presentation.field.complexEmbedding DR.control.conjugate
    DR.control.compatible fourier]

include fourier in
/-- **The transposed class passage of the dual carrier on the row `y`**: a label `K` returns as `2J - K`, `J` the
class of `y`. -/
theorem carrierBlock_row (y : Fin 8)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    (passageBlock (SymPlGH.Paper.LeafF8.carrierPass D DL DR C (mateTag X)) K' K)ᵀ *ᵥ carryRow X y =
      if classNum DR.control.conjugate K' = 2 * (y.val : ZMod 4) - classNum DR.control.conjugate K then
        carryRow X y else 0 := by
  have hodd := mateTag_odd X fourier
  funext f
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, passageBlock]
  simp only [carrierClassPassage_any D DL DR C fourier, hodd, if_true]
  rw [Finset.sum_eq_single f (fun b _ hb => by rw [if_neg (fun h => hb h.1), zero_mul])
    (fun h => absurd (Finset.mem_univ f) h)]
  by_cases hz : carryRow X y f = 0
  · split_ifs <;> simp [hz]
  · have hc := carryRow_support X fourier y f hz
    rw [hc]
    by_cases hK : classNum DR.control.conjugate K' = 2 * (y.val : ZMod 4) - classNum DR.control.conjugate K
    · rw [if_pos hK, if_pos ⟨rfl, by rw [hK]; ring⟩, one_mul]
    · rw [if_neg hK, if_neg (fun h => hK (by rw [← h.2]; ring))]
      simp

include fourier in
/-- **A label passing the dual carrier on `λ_y` returns as `2J - K`** (Section 14, "A leaf with two lists"), for
every copy of the class code, so in particular for the copies of the variants of `t₁`, `t₃`. -/
theorem carrierReflects (t₁ t₃ : NativeSourceUnit period phasePeriod) : CarrierReflects X t₁ t₃ := by
  intro v _ y K K'
  rw [carrierVec_eq X y]
  erw [routeLabelledName_block X (.inl (.inl (mateTag X))) true (.inl v) K K']
  rw [cast_mulVec, carrierKey_block,
    conj_mulVec_conj ((carrierChange X (mateTag X)).map star) (map_star_iso (letterChange_iso (routeLetters X) _)),
    carrierBlock_row X fourier]
  split_ifs
  · rfl
  · funext b
    simp


/-! ## The strand `A_R` -/

include fourier in
/-- **A label passes the strand `A_R` at a colour unchanged** (Section 14, "A leaf with two lists"): every copy of the
class code passes `A_R` by `G_{wy} = [w = y] · 1`, so in particular the copies of the variants of `t₁`, `t₃`. -/
theorem strandExchanges (t₁ t₃ : NativeSourceUnit period phasePeriod) : StrandExchanges X t₁ t₃ := by
  intro v _ y K K'
  rw [strandName_block]
  have hB : passageBlock (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode) K K' =
      if K = K' then 1 else 0 := by
    ext u u₂
    simp only [passageBlock]
    rw [codeStrandR_classCode_F8 D DL DR C fourier]
    by_cases h : K = K' <;> by_cases h' : u = u₂ <;> simp [h, h', Matrix.one_apply]
  rw [hB]
  split_ifs
  · rw [Matrix.mul_one, physicalChange_coiso, Matrix.one_mulVec]
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]


/-! ## The dual field current -/

include fourier in
/-- The matrix cable of `c_t` through the two sites of the left colour wire, entry by entry. -/
theorem leftMixed_apply (t : NativeSourceUnit period phasePeriod) (u w a b : Fin 8)
    (J J' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t) ((u, w), J') (J, (a, b)) =
      (1 / 4 : ℂ) * ∑ d : ZMod 4, ii (((t.val.val : ℕ) : ZMod 4) *
        (classNum DR.control.conjugate J' - classNum DR.control.conjugate J) * d) *
          (if sh u d = a ∧ sh w d = b then 1 else 0) := by
  rw [← inducedPassage_F8 D DL DR C fourier t (fun i j => if i = a ∧ j = b then 1 else 0) J J' u w,
    Finset.sum_eq_single (a, b)]
  · simp
  · intro p _ hp
    rw [if_neg (fun h => hp (Prod.ext h.1 h.2)), mul_zero]
  · simp

include fourier in
/-- **The matrix cable of `c_t` is symmetric**: the entry from `(J, q)` to `(p, J')` is the entry from `(J', p)` to
`(q, J)`. -/
theorem leftMixed_symm (t : NativeSourceUnit period phasePeriod) (p q : Fin 8 × Fin 8)
    (J J' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t) (p, J') (J, q) =
      mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t) (q, J) (J', p) := by
  obtain ⟨u, w⟩ := p
  obtain ⟨a, b⟩ := q
  rw [leftMixed_apply fourier, leftMixed_apply fourier]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod 4))]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e1 : sh u d = a ↔ sh a (-d) = u := by rw [eq_comm, sh_iff_sh_neg, eq_comm]
  have e2 : sh w d = b ↔ sh b (-d) = w := by rw [eq_comm, sh_iff_sh_neg, eq_comm]
  simp only [Equiv.neg_apply, e1, e2]
  congr 2
  ring

theorem zmod4_add_two (a b : ZMod 4) : a = b + 2 ↔ b = a + 2 := by revert a b; decide

include fourier in
/-- **The transposed cable of `c_t` on the pieces of `T`**: a label is kept on `T (1 + X⁴)/2` and displaced by `2` on
`T (1 - X⁴)/2`. -/
theorem leftMixed_transpose_pieces (t : NativeSourceUnit period phasePeriod) (s : Bool)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    (passageBlock (mixedProbePassage (leftClassPass D DL DR C t) (leftClassPass D DL DR C t)) K' K)ᵀ *ᵥ
        (fun p => piece s p.1 p.2) =
      (if classNum DR.control.conjugate K' = classNum DR.control.conjugate K + (if s then 2 else 0) then 1 else 0 : ℂ) •
        (fun p => piece s p.1 p.2) := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, passageBlock, Pi.smul_apply, smul_eq_mul]
  simp_rw [leftMixed_symm fourier t _ (a, b) K K']
  cases s
  · simp only [piece]
    rw [(inducedPassage_pieces D DL DR C fourier t K' K a b).1]
    congr 2
    simp only [Bool.false_eq_true, ite_false, add_zero]
    exact propext ⟨fun h => h ▸ rfl,
      fun h => (classNum_injective D.presentation.field.complexEmbedding DR.control.conjugate
        DR.control.compatible fourier h).symm⟩
  · simp only [piece]
    rw [(inducedPassage_pieces D DL DR C fourier t K' K a b).2]
    congr 2
    simp only [ite_true]
    exact propext (zmod4_add_two _ _)


omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- The physical carried atom chart at the pins of a pair of left colours is the carried atom chart at the pair. -/
theorem physicalCarriedAtomChart_pins (W : Matrix (Fin 8) (Fin 8) ℂ) (r : Fin L.split.blockCount)
    (p : Fin 8 × Fin 8) (a : Fin L.split.blockCount) :
    L.physicalCarriedAtomChart W r (leftPins p) a = L.carriedAtomProbeChart W r p a := by
  simp only [NativeUniformCodeModel.physicalCarriedAtomChart, Matrix.mul_apply, physicalPinChart, Matrix.of_apply]
  rw [Finset.sum_eq_single p (fun q _ hq => by
    rw [if_neg (fun h => hq ((physicalChannelNumbering _).injective h).symm), zero_mul])
    (fun h => absurd (Finset.mem_univ p) h)]
  simp

theorem sum_ite_eq_self {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) (i : ι) :
    ∑ c, (if c = i then g c else 0) = g i := by
  rw [Finset.sum_ite_eq']
  simp

/-- **A matrix on the left colours read against the coordinates of a field current of `Bank_L`** is the transposed
carried atom chart applied to the matrix, in the conjugate coordinates of the letter. -/
theorem currentVec_eq (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (w : Fin 8 × Fin 8 → ℂ) :
    (fun b : Fin ((routeTable X (routeTyping X)).alphabet.dim (tableLetterIndex D DL DR (.inr (.inr (.inl (x, u)))))) =>
      ∑ p : Fin 8 × Fin 8, w p * (routeLetters X).K.complexEmbedding (orEmbed (routeLetters X).embed
        (tableLetterIndex D DL DR (.inr (.inr (.inl (x, u)))), false) b.val (List.ofFn (leftPins p)))) =
      fun b => ((currentChange X x u).map star *ᵥ
        ((L.carriedAtomProbeChart x.selected.representative DL.root)ᵀ *ᵥ w)) (Fin.cast (dim_letter X _) b) := by
  have hcut : (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet.cut.chartᵀ *ᵥ
      (fun c : Fin 2 → Fin 8 ⊕ Fin 8 => ∑ p : Fin 8 × Fin 8, if c = leftPins p then w p else 0) =
      (L.carriedAtomProbeChart x.selected.representative DL.root)ᵀ *ᵥ w := by
    rw [(segment_fieldCurrentKey_left D DL DR C x u).1]
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (sum_ite_eq_self (ι := Fin 2 → Fin 8 ⊕ Fin 8) _ (leftPins p)).trans ?_
    congr 1
    exact physicalCarriedAtomChart_pins _ _ p a
  have h := letterVec X (.inr (.inr (.inl (x, u)))) (fun c : Fin 2 → Fin 8 ⊕ Fin 8 => ∑ p : Fin 8 × Fin 8, if c = leftPins p then w p else 0)
  rw [hcut] at h
  funext b
  refine Eq.trans ?_ (congrFun h (Fin.cast (dim_letter X _) b))
  simp only [orEmbed, Bool.false_eq_true, ite_false, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (sum_ite_eq_self (ι := Fin 2 → Fin 8 ⊕ Fin 8) (fun c => w p * (routeLetters X).K.complexEmbedding
    ((routeLetters X).embed (tableLetterIndex D DL DR (.inr (.inr (.inl (x, u))))) b.val (List.ofFn c)))
    (leftPins p)).symm


include fourier in
/-- The field current of a label of `Bank_L` on the path `3 → 1` of the carrier of the string of grade one is a field
current off the source one. -/
theorem currentKey_eq (x : DL.Label) :
    ∃ u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1},
      fieldCurrentKey D DL DR false x (stringLabel C X.divides X.twoPower 1).start = .inr (.inr (.inl (x, u))) := by
  have h3 := (stringLabel_one (C := C) X.divides X.twoPower (period_gt_three (C := C) fourier)).2.1
  have h : (stringLabel C X.divides X.twoPower 1).start.val.val ≠ 1 := by omega
  exact ⟨⟨_, h⟩, by simp only [fieldCurrentKey, dif_neg h]⟩

include X in
/-- **A block of a restricted cable, transposed, on a transposed chart**: by the slide of the cable along the carried
atom chart, it is the transposed chart applied to the transposed block of the cable. -/
theorem restrict_transpose_mulVec (x : DL.Label) (v : ClassVariant D DL DR C)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
    (w : Fin 8 × Fin 8 → ℂ) :
    (passageBlock (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage v.val v.val)) K' K)ᵀ *ᵥ ((L.carriedAtomProbeChart x.selected.representative DL.root)ᵀ *ᵥ w) =
      (L.carriedAtomProbeChart x.selected.representative DL.root)ᵀ *ᵥ
        ((passageBlock (mixedProbePassage v.val v.val) K' K)ᵀ *ᵥ w) := by
  haveI : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := ⟨K⟩
  have hs := DL.matrixCable_slide D x (variantProbe D DL DR C X.fixed v) K' K
  rw [variantProbe_passage] at hs
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hs]

include fourier in
/-- **The passage of the dual field current of a key off the source one on `t_s`.** -/
theorem pieceMoves_key (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (k : EntranceTableKey D period phasePeriod DL DR) (hk : k = .inr (.inr (.inl (x, u))))
    (t : NativeSourceUnit period phasePeriod) (s : Bool)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    passageBlock (((routeLabelledName X (routeTyping X) (tableLetterIndex D DL DR k)
        (letter_mem_names X k)).carrier true).pass (.inl (sourceVariant D DL DR C t))) K K' *ᵥ
        (fun b : Fin ((routeTable X (routeTyping X)).alphabet.dim (tableLetterIndex D DL DR k)) =>
          ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * (routeLetters X).K.complexEmbedding
          (orEmbed (routeLetters X).embed (tableLetterIndex D DL DR k, false) b.val (List.ofFn (leftPins p)))) =
      if classNum DR.control.conjugate K' = classNum DR.control.conjugate K + (if s then 2 else 0) then
        (fun b : Fin ((routeTable X (routeTyping X)).alphabet.dim (tableLetterIndex D DL DR k)) =>
          ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * (routeLetters X).K.complexEmbedding
          (orEmbed (routeLetters X).embed (tableLetterIndex D DL DR k, false) b.val (List.ofFn (leftPins p))))
      else 0 := by
  subst hk
  rw [routeLabelledName_block X _ true (.inl (sourceVariant D DL DR C t)) K K',
    currentVec_eq X x u (fun p => piece s p.1 p.2), cast_mulVec, currentKey_block,
    conj_mulVec_conj ((currentChange X x u).map star) (map_star_iso (letterChange_iso (routeLetters X) _)),
    restrict_transpose_mulVec X, sourceVariant_val]
  rw [show codeStrandL D DL DR C t .classCode = leftClassPass D DL DR C t from rfl]
  erw [leftMixed_transpose_pieces fourier t s K K']
  by_cases hc : classNum DR.control.conjugate K' = classNum DR.control.conjugate K + (if s then 2 else 0)
  · rw [if_pos hc, if_pos hc, one_smul]
  · rw [if_neg hc, if_neg hc, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rfl

include fourier in
/-- **A label passing the dual field current on `t_s` is kept or displaced by `2`** (Section 14, "A leaf with two
lists"), for the copies of the variants of the sources `t₁`, `t₃`, at every label `x` of `Bank_L`. -/
theorem pieceMoves (t₁ t₃ : NativeSourceUnit period phasePeriod) (x : DL.Label) : PieceMoves X t₁ t₃ x := by
  intro v hv s K K'
  obtain ⟨u, hk⟩ := currentKey_eq X fourier x
  obtain ⟨t, rfl⟩ : ∃ t, v = sourceVariant D DL DR C t := hv.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  exact pieceMoves_key X fourier x u _ hk t s K K'


/-! ## The vectors of the readout are live -/

theorem c0_iff (u w : Fin 8) : c0 u w ↔ ((u.val : ZMod 8) = 3 * w.val) := Iff.rfl

theorem c4_iff (u w : Fin 8) : c4 u w ↔ ((u.val : ZMod 8) = 3 * w.val + 4) := Iff.rfl

/-- **Each piece of `T` meets `T`**: `∑ T_s ∘ T = 4`. -/
theorem piece_dot_matT (s : Bool) : ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * matT p.1 p.2 = 4 := by
  have h : ∀ p : Fin 8 × Fin 8, piece s p.1 p.2 * matT p.1 p.2 =
      if ((p.1.val : ZMod 8) = 3 * p.2.val) then 1 / 2 else 0 := by
    intro p
    have hx : ∀ u w : Fin 8, (u.val : ZMod 8) = 3 * w.val → ¬ ((u.val : ZMod 8) = 3 * w.val + 4) := by decide
    by_cases h0 : (p.1.val : ZMod 8) = 3 * p.2.val
    · have h4 := hx _ _ h0
      cases s <;> simp only [piece, matTkeep, matTshift, matT, c0_iff, c4_iff, if_pos h0, if_neg h4] <;> norm_num
    · cases s <;> simp only [piece, matTkeep, matTshift, matT, c0_iff, c4_iff, if_neg h0] <;> simp
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hc : (Finset.univ.filter fun p : Fin 8 × Fin 8 => ((p.1.val : ZMod 8) = 3 * p.2.val)).card = 8 := by decide
  rw [hc]
  norm_num


/-- The pieces of `T` are real. -/
theorem piece_star (s : Bool) (p : Fin 8 × Fin 8) : star (piece s p.1 p.2) = piece s p.1 p.2 := by
  cases s <;> simp only [piece, matTkeep, matTshift] <;> split_ifs <;> simp

/-- An isometry sends a nonzero vector to a nonzero vector. -/
theorem mulVec_ne_zero_of_iso {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ)
    (hU : Uᴴ * U = 1) {g : n → ℂ} (hg : g ≠ 0) : U *ᵥ g ≠ 0 := by
  intro h
  apply hg
  rw [← Matrix.one_mulVec g, ← hU, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem cast_ne_zero {n m : ℕ} (e : n = m) (v : Fin m → ℂ) (hv : v ≠ 0) : (fun b : Fin n => v (Fin.cast e b)) ≠ 0 := by
  subst e
  exact hv

/-- **No piece of `T` is orthogonal to a chart reaching `T`**: if the range projector `V Vᴴ` of an isometric chart
fixes `T`, then the transposed chart does not vanish on either piece of `T`, because each piece meets `T`. -/
theorem chart_piece_ne_zero {A : Type} [Fintype A] (V : Matrix (Fin 8 × Fin 8) A ℂ)
    (hP : (V * Vᴴ) *ᵥ (fun p => matT p.1 p.2) = fun p => matT p.1 p.2) (s : Bool) :
    Vᵀ *ᵥ (fun p => piece s p.1 p.2) ≠ 0 := by
  intro h
  have hH : Vᴴ *ᵥ (fun p => piece s p.1 p.2) = 0 := by
    funext a
    have ha := congrFun h a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at ha ⊢
    calc ∑ p, Vᴴ a p * piece s p.1 p.2 = star (∑ p, V p a * piece s p.1 p.2) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [star_mul', piece_star, Matrix.conjTranspose_apply, mul_comm]
      _ = 0 := by rw [ha, star_zero]
  have hPs : (V * Vᴴ) *ᵥ (fun p => piece s p.1 p.2) = 0 := by
    rw [← Matrix.mulVec_mulVec, hH, Matrix.mulVec_zero]
  have hself : (V * Vᴴ)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hstar : star (fun p : Fin 8 × Fin 8 => piece s p.1 p.2) = fun p => piece s p.1 p.2 := by
    funext p
    exact piece_star s p
  have key : ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * matT p.1 p.2 = 0 := by
    calc ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * matT p.1 p.2 =
          star (fun p : Fin 8 × Fin 8 => piece s p.1 p.2) ⬝ᵥ (fun p => matT p.1 p.2) := by
          rw [hstar]
          rfl
      _ = star (fun p : Fin 8 × Fin 8 => piece s p.1 p.2) ⬝ᵥ ((V * Vᴴ) *ᵥ fun p => matT p.1 p.2) := by rw [hP]
      _ = star ((V * Vᴴ)ᴴ *ᵥ fun p : Fin 8 × Fin 8 => piece s p.1 p.2) ⬝ᵥ (fun p => matT p.1 p.2) := by
          rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [hself, hPs, star_zero, zero_dotProduct]
  rw [piece_dot_matT] at key
  norm_num at key

/-- At a key off the source one, the image of a piece of `T` in the coordinates of the field current is nonzero once
the carried atom chart reaches `T`. -/
theorem pieceVec_key_ne_zero (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (k : EntranceTableKey D period phasePeriod DL DR) (hk : k = .inr (.inr (.inl (x, u)))) (s : Bool)
    (hP : (L.carriedAtomProbeChart x.selected.representative DL.root *
      (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ) *ᵥ (fun p => matT p.1 p.2) =
      (fun p => matT p.1 p.2)) :
    (fun b : Fin ((routeTable X (routeTyping X)).alphabet.dim (tableLetterIndex D DL DR k)) =>
      ∑ p : Fin 8 × Fin 8, piece s p.1 p.2 * (routeLetters X).K.complexEmbedding
        (orEmbed (routeLetters X).embed (tableLetterIndex D DL DR k, false) b.val (List.ofFn (leftPins p)))) ≠ 0 := by
  subst hk
  rw [currentVec_eq X x u (fun p => piece s p.1 p.2)]
  exact cast_ne_zero _ _ (mulVec_ne_zero_of_iso _ (map_star_iso (letterChange_iso (routeLetters X) _))
    (chart_piece_ne_zero _ hP s))

/-- Some row of the carry chart is nonzero. -/
theorem exists_carryRow_ne_zero : ∃ y, carryRow X y ≠ 0 := by
  let f₀ : carrierFine D DR := fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) 0
  have hiso := (D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard C.fine
    (C.coarse (mateTag X).power)).carryChart_isometry
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h1 := congrFun (congrFun hiso f₀) f₀
  have h0 : ∀ y, (D.rightCarryChartForControl (half := (mateTag X).power.val) DR.control C.positive C.hadamard
      C.fine (C.coarse (mateTag X).power)).carryChart y f₀ = 0 := fun y => congrFun (hne y) f₀
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h0, star_zero, zero_mul, Finset.sum_const_zero,
    Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

include fourier in
/-- **The vectors of the readout are live** (Section 14, "A leaf with two lists"): some `λ_y` is nonzero, and, at a
label `x` of `Bank_L` whose carried atom chart reaches `T`, so are both images `t_s` of the pieces of `T`. -/
theorem vectorsLive (x : DL.Label) : VectorsLive X x := by
  intro hP
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨y, hy⟩ := exists_carryRow_ne_zero X
    refine ⟨y, ?_⟩
    rw [carrierVec_eq X y]
    exact cast_ne_zero _ _ (mulVec_ne_zero_of_iso ((carrierChange X (mateTag X)).map star)
      (map_star_iso (letterChange_iso (routeLetters X) _)) hy)
  · obtain ⟨u, hk⟩ := currentKey_eq X fourier x
    exact pieceVec_key_ne_zero X x u _ hk s hP

end SymPlGH.Paper.LeafF8.Permit