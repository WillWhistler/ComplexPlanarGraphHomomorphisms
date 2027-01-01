module

public import SymPlGH.Paper.SharpCertificate.GradeOne
public import SymPlGH.Paper.SharpCertificate.Gauges

/-!
# The junction of the column strings at grade one, at `h` grades

The entrance of the sharper certificate has `h` grades, `2 h` the period of the phases of the block. Its column
junction of grade one takes the column string of degree one to the strings of degrees one and `h`. The graded coproduct
of the period splits the carry of degree `1 + h` into the carries of degrees one and `h` (`degreeSplit`). The carry of
degree `1 + h` has the cut of the carry of degree one: the chart of the cut of a power `k` is the fixed fine chart with
the phases `phase ^ k`, the fine phase is an `h`-th root of unity (`FramedProductData.rightFinePhase_pow_half`), and the
charges of the two powers agree modulo the orders of the palette, which divide `2 h` (`column_charge_at`). So the cut of
degree one is carried to the cut of degree `1 + h` by its projector (`columnIdentifyAt`), and the split read from it
is the junction.

* `column_charge_at`, `columnIdentifyAt`, `degreeSplitAt`: the split of the carry of degree one into degrees one and `h`.
* `EvenTableLetters.chainSplitAt`, `junctionPacketAt`, `junctionStateAt`, `junctionAt_stateEntry_read`: the junction
  state on its word packet and its entries.
* `column_grade_one_junction`: the junction identity of grade one in the table field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "phase" => fieldReaderPhase DR.control.conjugate
  (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q

section Split

variable (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
  {h : ℕ} (hph : phasePeriod = 2 * h) (hL : D.residuePalette.leftOrder ∣ 2 * h)
  (hR : D.residuePalette.rightOrder ∣ 2 * h)

include divides hph in
/-- The powers of the carries of degrees one and `1 + h` agree modulo `h`. -/
theorem stringPower_mod_half :
    (stringLabel C divides twoPower 1).power.val % h = (stringLabel C divides twoPower (1 + h)).power.val % h := by
  have hdvd : h ∣ period := (Dvd.intro_left 2 rfl).trans (hph ▸ divides)
  change 1 % period % h = (1 + h) % period % h
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

include divides hph hL hR in
/-- The charges of the carries of degrees one and `1 + h` agree, the orders of the palette dividing `2 h`. -/
theorem column_charge_at :
    (fun _ : Fin 1 => -((2 * (stringLabel C divides twoPower 1).power.val : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 =>
        -((2 * (stringLabel C divides twoPower (1 + h)).power.val : ℕ) : D.residuePalette.PortCurrent)) := by
  funext _
  have cong : (stringLabel C divides twoPower 1).power.val ≡ (stringLabel C divides twoPower (1 + h)).power.val
      [MOD h] := stringPower_mod_half C divides twoPower hph
  have mod (o : ℕ) (ho : o ∣ 2 * h) :
      ((2 * (stringLabel C divides twoPower 1).power.val : ℕ) : ZMod o) =
        ((2 * (stringLabel C divides twoPower (1 + h)).power.val : ℕ) : ZMod o) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (cong.mul_left' 2).of_dvd ho
  exact congrArg Neg.neg (Prod.ext (mod _ hL) (mod _ hR))

omit [Nonempty (Fin q)] in
/-- The gauge of the cut of the carries of a power: the normalization of the fine classes. -/
theorem cut_gauge_val (k : Fin period) : ((C.cut k).gauge : ℂ) = balancedCopyScale C.fine.width := rfl

omit [Nonempty (Fin q)] in
/-- **A cut of a carry read as the cut of another power**: when the phases of the two powers and their charges agree,
the projector of the first cut is a paid map into the second with the identity matrix. -/
def cutIdentify (k k' : Fin period)
    (charge : (fun _ : Fin 1 => -((2 * k.val : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => -((2 * k'.val : ℕ) : D.residuePalette.PortCurrent)))
    (phases : ∀ x, (D.presentation.field.complexEmbedding (phase x)) ^ k.val =
      (D.presentation.field.complexEmbedding (phase x)) ^ k'.val) :
    (C.cut k).PaidMap (C.cut k') 1 := by
  let W := (C.cut k).retypeCurrents charge
  let Y := C.cut k'
  have chart : W.chart = Y.chart := by
    rw [NativePacketCut.retypeCurrents_chart, C.cut_chart, C.cut_chart]
    congr 2
    funext x
    exact phases x
  have range : Y.chart * Y.chartᴴ * W.chart = W.chart := by
    rw [chart, Matrix.mul_assoc, Y.isometry, Matrix.mul_one]
  refine (NativePacketCut.PaidMap.onOriginalCurrents charge rfl
    (NativePacketCut.PaidMap.ofRangeGauge W Y range)).castMatrix ?_
  have gauge : W.gauge = Y.gauge := by
    apply Units.ext
    rw [NativePacketCut.retypeCurrents_gauge]
    exact (cut_gauge_val C k).trans (cut_gauge_val C k').symm
  rw [gauge, div_self', Units.val_one, one_smul, ← chart, W.isometry]

include divides hph in
/-- The phases of the carries of degrees one and `1 + h` agree, the fine phase being an `h`-th root of unity. -/
theorem column_phase_at (x : Fin q) :
    (D.presentation.field.complexEmbedding (phase x)) ^ (stringLabel C divides twoPower 1).power.val =
      (D.presentation.field.complexEmbedding (phase x)) ^ (stringLabel C divides twoPower (1 + h)).power.val := by
  have root : (D.presentation.field.complexEmbedding (phase x)) ^ h = 1 := by
    rw [← map_pow, D.rightFinePhase_pow_half C.fine C.positive h (fun i j => hph ▸ C.phaseTorsion i j), map_one]
  rw [pow_eq_pow_mod _ root, pow_eq_pow_mod (stringLabel C divides twoPower (1 + h)).power.val root,
    stringPower_mod_half C divides twoPower hph]

omit [Nonempty (Fin q)] in
/-- **The carry of degree one read as the carry of degree `1 + h`**: the two cuts have the same chart and gauge, and
the same charge modulo the orders of the palette, so the projector of the first is a paid map into the second with the
identity matrix. -/
def columnIdentifyAt :
    (C.packetAt DL.control (stringLabel C divides twoPower 1)).val.cut.PaidMap
      (C.packetAt DL.control (stringLabel C divides twoPower (1 + h))).val.cut 1 := by
  rw [(C.packetAt DL.control (stringLabel C divides twoPower 1)).property,
    (C.packetAt DL.control (stringLabel C divides twoPower (1 + h))).property]
  exact cutIdentify C _ _ (column_charge_at C divides twoPower hph hL hR) (column_phase_at C divides twoPower hph)

/-- **The split of the carry of degree one into the carries of degrees one and `h`**: the carry of degree one read as
the carry of degree `1 + h`, then the graded coproduct of the degrees one and `h`. -/
def degreeSplitAt :
    (C.packetAt DL.control (stringLabel C divides twoPower 1)).val.cut.PaidMap
      ((C.packetAt DL.control (stringLabel C divides twoPower 1)).val.cut.tensor
        (C.packetAt DL.control (stringLabel C divides twoPower h)).val.cut)
      (coordinateCopy (C := Fine)) :=
  ((columnIdentifyAt C divides twoPower hph hL hR).series (degreeSplit C divides twoPower 1 h)).castMatrix
    (Matrix.mul_one _)

end Split

variable {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
  {h : ℕ} (hph : phasePeriod = 2 * h) (hL : D.residuePalette.leftOrder ∣ 2 * h)
  (hR : D.residuePalette.rightOrder ∣ 2 * h)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The matrix of the split of grade one on the padded strings: `ι ⊗ ι` after the class copy after `ι^*`, `ι` the
insertion of the two vacua. -/
def splitMatrixAt (h : ℕ) :
    Matrix ((E.paddedChain (stringLabel C divides twoPower 1)).Index ×
        (E.paddedChain (stringLabel C divides twoPower h)).Index)
      (E.paddedChain (stringLabel C divides twoPower 1)).Index ℂ :=
  (padInsert D DL DR ⊗ₖ padInsert D DL DR) * coordinateCopy (C := Fine) * (padInsert D DL DR)ᴴ

/-- **The split of grade one on the padded strings**: the vacua of the input string removed, the carry of degree one
split into the carries of degrees one and `h`, the vacua of the two output strings inserted. -/
def chainSplitAt :
    (E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.PaidMap
      ((E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.tensor
        (E.paddedChain (stringLabel C divides twoPower h)).packet.cut)
      (E.splitMatrixAt divides twoPower h) :=
  (E.paddedRead _).series ((degreeSplitAt C divides twoPower hph hL hR).series
    ((E.paddedWrite _).tensor (E.paddedWrite _)))

/-- **The word packet of the junction of grade one**: the dual of the padded carry of degree one followed by the
padded carries of degrees one and `h`. -/
def junctionPacketAt (h : ℕ) :
    E.WordPacket (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1)) ++
      (paddedWord D DL DR C (stringLabel C divides twoPower 1) ++
        paddedWord D DL DR C (stringLabel C divides twoPower h))) :=
  E.appendChain (WordChain.dual (E.paddedWord_old _) (E.paddedChain _))
    (E.appendChain (E.paddedChain _) (E.paddedChain _))

/-- The vector of the junction state of grade one: the matrix of the split read at the input index. -/
def junctionVectorAt (h : ℕ) (x : (E.paddedChain (stringLabel C divides twoPower 1)).Index ×
    ((E.paddedChain (stringLabel C divides twoPower 1)).Index ×
      (E.paddedChain (stringLabel C divides twoPower h)).Index)) : ℂ :=
  E.splitMatrixAt divides twoPower h x.2 x.1

/-- **The junction state of grade one**: the split on the padded strings bent along its input by the genuine cup of
the input string, an actual state on the cut of the word packet of the junction. -/
def junctionStateAt :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      ((E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.dual.tensor
        ((E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.tensor
          (E.paddedChain (stringLabel C divides twoPower h)).packet.cut))
      (Matrix.of fun x (_ : Unit) => E.junctionVectorAt divides twoPower h x) := by
  let F := ((E.paddedChain (stringLabel C divides twoPower 1)).packet.cut.oppositeGenuineCup DL.control).series
    ((NativePacketCut.PaidMap.identity _).tensor (E.chainSplitAt divides twoPower hph hL hR))
  refine F.castMatrix ?_
  ext ⟨x, y⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, pairingRow,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, junctionVectorAt]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hz]
  · simp

/-- **The vector of the junction state of grade one**: at the dual input index `x` and the output indices `(y, z)`,
`Σ_c conj(ι(x, c)) ι(y, c) ι(z, c)`, `ι` the insertion of the two vacua. -/
theorem junctionVectorAt_apply (h : ℕ) (x : (E.paddedChain (stringLabel C divides twoPower 1)).Index)
    (y : (E.paddedChain (stringLabel C divides twoPower 1)).Index)
    (z : (E.paddedChain (stringLabel C divides twoPower h)).Index) :
    E.junctionVectorAt divides twoPower h (x, (y, z)) =
      ∑ c : Fine, padInsert D DL DR y c * padInsert D DL DR z c * star (padInsert D DL DR x c) := by
  simp only [junctionVectorAt, splitMatrixAt, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, coordinateCopy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [hd]
  · simp

/-- **The junction state of grade one in the coordinates of the table**: at the reversed assignment of the input
string and the assignments of the two output strings, the compressed junction state is its payment times
`Σ_c conj(u_1(c)) u_1(c) u_h(c)`, `u_k(c)` the coordinates of the encoded class vector of `c`. -/
theorem junctionAt_stateEntry_read
    (t₀ : WordAssign E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))))
    (t₁ : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower 1)))
    (t₂ : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower h))) :
    E.K.complexEmbedding ((E.junctionPacketAt divides twoPower h).stateEntry
      (E.junctionStateAt divides twoPower hph hL hR)
      (WordAssign.toList _ ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (t₁, t₂))))) =
      (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
          (E.junctionPacketAt divides twoPower h).packet.cut (E.junctionStateAt divides twoPower hph hL hR).scale *
        ∑ c : Fine, star (E.classCoord divides twoPower 1 c (WordAssign.dualEquiv _ t₀)) *
          E.classCoord divides twoPower 1 c t₁ * E.classCoord divides twoPower h c t₂ := by
  rw [WordChain.stateEntry_read]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  change ∑ x : (E.paddedChain (stringLabel C divides twoPower 1)).Index ×
      ((E.paddedChain (stringLabel C divides twoPower 1)).Index ×
        (E.paddedChain (stringLabel C divides twoPower h)).Index),
      ((WordChain.dual (E.paddedWord_old _) (E.paddedChain _)).coord ⊗ₖ
      (((E.paddedChain (stringLabel C divides twoPower 1)).coord ⊗ₖ
        (E.paddedChain (stringLabel C divides twoPower h)).coord).submatrix (assignAppend _ _) id))
        ((assignAppend _ _) ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (t₁, t₂)))) x *
      E.junctionVectorAt divides twoPower h x = _
  simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    WordChain.dual_coord, Fintype.sum_prod_type, classCoord, Matrix.mulVec, dotProduct, junctionVectorAt_apply]
  exact sum_junction_regroup _ _ _ _ _ _

end EvenTableLetters

end SymPlGH.Record.Direct

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2

set_option maxHeartbeats 300000 in
/-- **The junction of the column strings of grade one, at `h` grades**: with `2 h` the phase period and the orders of
the palette dividing `2 h`, the split of the carry of degree one into the carries of degrees one and `h`, bent along its
input, takes the column string of degree one to the column strings of degrees one and `h`. -/
theorem column_grade_one_junction (h : ℕ) (hph : phasePeriod = 2 * h)
    (hL : D.residuePalette.leftOrder ∣ 2 * h) (hR : D.residuePalette.rightOrder ∣ 2 * h) :
    ColumnGradeOneJunction E divides twoPower h := by
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.junctionPacketAt divides twoPower h).packet.cut (E.junctionStateAt divides twoPower hph hL hR).scale
    with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set lam := EvenTableLetters.columnVecScale (DL := DL) (C := C) with hlam_def
  have hlam : lam ≠ 0 := EvenTableLetters.columnVecScale_ne_zero
  let X := {p : ℕ × List ℕ × List ℕ // p.1 < q ∧
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) p.2.1 ∧
    Valid E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower h))) p.2.2}
  let f : X → E.K.K := fun p =>
    sumOver E.dim (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))) (fun y =>
      (E.junctionPacketAt divides twoPower h).stateEntry (E.junctionStateAt divides twoPower hph hL hR)
        (y ++ (p.1.2.1.reverse ++ p.1.2.2.reverse)) * E.columnVec divides twoPower 1 p.1.1 y)
  let g : X → E.K.K := fun p =>
    E.columnVec divides twoPower 1 p.1.1 p.1.2.1 * E.columnVec divides twoPower h p.1.1 p.1.2.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * lam⁻¹ * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hfg⟩ := exists_fieldConstant E.K.complexEmbedding f g (mult * lam⁻¹)
      (mul_ne_zero hmult (inv_ne_zero hlam)) key
    refine ⟨_, E.junctionPacketAt divides twoPower h, _, E.junctionStateAt divides twoPower hph hL hR, ?_, ?_, κ, hκ,
      fun x hx w y'' vw vy => hfg ⟨(x, w, y''), hx, vw, vy⟩⟩
    · exact append_old E (dualWord_old E (E.paddedWord_old _))
        (append_old E (E.paddedWord_old _) (E.paddedWord_old _))
    · rw [dualWord_dualWord, dualWord_dualWord]
  rintro ⟨⟨x, w, y''⟩, hx, vw, vy⟩
  obtain ⟨tb, htb⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vw)
  obtain ⟨ta, hta⟩ := exists_wordAssign_of_valid (valid_reverse_of_dualWord vy)
  have hw : w = (WordAssign.toList _ tb).reverse := by rw [htb, List.reverse_reverse]
  have hy : y'' = (WordAssign.toList _ ta).reverse := by rw [hta, List.reverse_reverse]
  subst hw hy
  simp only [f, g, List.reverse_reverse]
  have hlist : ∀ t₀ : WordAssign E.dim
      (WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower 1))),
      WordAssign.toList _ t₀ ++ (WordAssign.toList _ tb ++ WordAssign.toList _ ta) =
        WordAssign.toList _ ((assignAppend _ _).symm (t₀, (assignAppend _ _).symm (tb, ta))) := by
    intro t₀
    rw [toList_assignAppend_symm, toList_assignAppend_symm]
  have read := fun t₀ => E.junctionAt_stateEntry_read divides twoPower hph hL hR t₀ tb ta
  have v1 := fun t => E.columnVec_read divides twoPower 1 ⟨x, hx⟩ t
  have va := E.columnVec_read divides twoPower 1 ⟨x, hx⟩ tb
  have vb := E.columnVec_read divides twoPower h ⟨x, hx⟩ ta
  have orth := fun c c' => E.classCoord_orthonormal divides twoPower 1 c c'
  simp only at read v1 va vb
  rw [map_mul, va, vb, map_sumOver, sumOver_eq_sum_wordAssign,
    ← (WordAssign.dualEquiv (paddedWord D DL DR C (stringLabel C divides twoPower 1))).symm.sum_comp]
  simp only [map_mul, hlist, read]
  simp only [Equiv.apply_symm_apply, WordAssign.toList_dualEquiv_symm, v1]
  set ua := E.classCoord divides twoPower 1
  set ub := E.classCoord divides twoPower h
  set cx := fieldReaderClass fineRows ⟨x, hx⟩
  calc ∑ t, mult * (∑ c, star (ua c t) * ua c tb * ub c ta) * (lam * ua cx t)
      = mult * lam * ∑ c, ua c tb * ub c ta * ∑ t, star (ua c t) * ua cx t := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = mult * lam * (ua cx tb * ub cx ta) := by
        simp only [orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = mult * lam⁻¹ * (lam * ua cx tb * (lam * ub cx ta)) := by
        field_simp

end SymPlGH.Decision.Even.Exist
