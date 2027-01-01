module

public import SymPlGH.Even.Direct.RowDatumGadget
public import SymPlGH.Even.Direct.RowReaderNative
public import SymPlGH.Even.Direct.ColumnDecoderRange
public import SymPlGH.Problem.Native.NativeLeftMirrorSourceSign

@[expose] public section

attribute [local simp] Function.swap

/-!
# The row decoder datum placed by the native row reader gadget

Lemma 14.13 mirrored, Lemmas 14.13 and 14.21,
Theorem 14.1. The row decoder of grade `g` reads `g` letters of power one from the source one and ends at the unit
`u ≡ 1 - 2g` (`EvenTableLetters.rowFinalUnit_modEq`). A left field of the datum, read as a right field of the transposed
datum at the negated units `(-u, -1)` with a charge closing these units, has the grade `2g`. The native row reader
gadget
of the datum (`exists_nativeLeftReaderGadget`) at the period `N`, the charge `k = N - g` and the exponents `(1, 1 + 2k)`
then has `g` square letters, and its field rows are the field rows of the negated units with the two left colours
exchanged (`mixedRows_transpose_eq`). So it realizes the row decoder datum, which is placed on the ranges of its input
word and of `A_L` (`EvenTableLetters.rowDatum_placed`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette
local notation "pinsR" => physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)

namespace EvenTableLetters

/-- **The row decoder of grade `g` ends at `s - 2g`** (Section 14): each of its letters is a carry of power one. -/
theorem rowFinalUnit_modEq : ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod),
    (rowFinalUnit divides twoPower g s).val.val + 2 * g ≡ s.val.val [MOD period]
  | 0, s => by
      change s.val.val + 2 * 0 ≡ s.val.val [MOD period]
      rw [Nat.mul_zero, Nat.add_zero]
  | g + 1, s => by
      have ih := rowFinalUnit_modEq g (carryFrom divides twoPower s 1).finish
      have hc : s.val.val ≡ 2 * (1 % period) + (carryFrom divides twoPower s 1).finish.val.val [MOD period] :=
        (carryFrom divides twoPower s 1).property
      have hp : 1 % period ≡ 1 [MOD period] := Nat.mod_modEq 1 period
      change (rowFinalUnit divides twoPower g (carryFrom divides twoPower s 1).finish).val.val + 2 * (g + 1) ≡
        s.val.val [MOD period]
      rw [← ZMod.natCast_eq_natCast_iff] at ih hc hp ⊢
      push_cast at ih hc hp ⊢
      rw [hp] at hc
      linear_combination ih - hc

end EvenTableLetters

omit [Nonempty (Fin q)] in
/-- The class inclusion read against the field range is a nonzero multiple of the field rows (Lemma 14.13). -/
theorem exists_fieldClassInclusion_mul_rangeInclusion {Kf : Type} [Field Kf] {conjK : Kf →+* Kf}
    {rows : Fin q → Fin q × Fin q → Kf} {mass : ℕ} (chart : FieldReaderClassChart conjK rows mass)
    [Fintype (FieldReaderClass rows)] (embedK : Kf →+* ℂ) (positive : 0 < mass) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ c p, (fieldClassInclusion chart embedK * (fieldRangeInclusion embedK rows mass)ᴴ) c p =
      s * embedK (rows c p) := by
  refine ⟨(Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ * (Real.sqrt (mass : ℝ) : ℂ)⁻¹, ?_,
    fun c p => fieldClassInclusion_mul_rangeInclusion chart embedK c p⟩
  have hw : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr chart.width_pos)).ne'
  have hm : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  exact mul_ne_zero (inv_ne_zero hw) (inv_ne_zero hm)

omit [Nonempty (Fin q)] in
/-- **The mixed rows of the transposed palette are the requested rows of the transposed datum exchanged** (Lemma 14.13):
for exponents `a ≡ s` and `b ≡ t` modulo a period of the blocks, the mixed rows of a left field at `(a, b)` read with
its two left colours are the requested rows of the field, as a right field of the transposed datum, at the negated
exchanged units `(-t, -s)` read with the two colours exchanged. -/
theorem mixedRows_transpose_eq {N : ℕ} (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z)) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (mark : Fin D.presentation.leftFields.length) (a b : Fin N) (s t : NativeSourceUnit period phasePeriod)
    (ha : a.val ≡ s.val.val [MOD period]) (hb : b.val ≡ t.val.val [MOD period]) (x : Fin q) (p : Fin q × Fin q) :
    mixedRows (P := D.presentation.transpose) conj mark a b x p =
      rightRequestedRows (P := D.transpose.presentation) conj ((PT).rightFields.get mark) (t.negate divides).val
        (s.negate divides).val x p.swap := by
  have cc : ∀ z, conj (conj z) = z := conj_conj_of_compatible conj compatible
  have hT := congrFun (congrFun (transposedRows_fieldCurrentHost (P := D.transpose.presentation) conj cc
    (Matrix.of fun i j => (PT).block i j ^ (t.negate divides).val.val)
    (Matrix.of fun i j => (PT).block i j ^ (s.negate divides).val.val) ((PT).rightFields.get mark)) x) p
  have power : ∀ (e : Fin N) (w : NativeSourceUnit period phasePeriod), e.val ≡ w.val.val [MOD period] →
      (Matrix.of fun i j => (PT).block i j ^ (w.negate divides).val.val).map conj =
        Matrix.of fun i j => D.presentation.transpose.block i j ^ e.val := by
    intro e w he
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [D.transpose_block]
    change conj (D.presentation.block j i ^ ((period - w.val.val) % period)) = D.presentation.block j i ^ e.val
    rw [block_pow_negate conj compatible torsion w.val j i, cc]
    exact pow_eq_pow_of_modEq he.symm (torsion j i)
  change _ = transposedRows (fieldCurrentHost (P := D.transpose.presentation) conj
    (Matrix.of fun i j => (PT).block i j ^ (t.negate divides).val.val)
    (Matrix.of fun i j => (PT).block i j ^ (s.negate divides).val.val) ((PT).rightFields.get mark)) x p
  rw [hT]
  exact (congrArg₂ (fun A B => fieldCurrentHost (P := D.transpose.presentation) conj A B ((PT).rightFields.get mark) x
      p)
    (power a s ha) (power b t hb)).symm

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The row decoder datum is placed on the ranges** (Lemma 14.13 mirrored, Lemma 14.21): for a grade
`1 ≤ g ≤ N` and a left field `mark` of the datum, read as a right field of the transposed datum at the negated units of
the row decoder of grade `g` with a charge closing them, live and of modulus one on its support, the row decoder datum
of a field reading `κ` with its field rows at the pins is placed on the ranges of its input word and of `A_L`, for every
inputs of the table. The native row reader gadget at the charge `N - g` and the exponents `(1, 1 + 2(N - g))` realizes
it (`EvenTableInputs.rowDatumRange_of_gadget`). -/
theorem rowDatum_placed (g : ℕ) (hg : 1 ≤ g) (hgN : g ≤ period) (mark : Fin (PT).rightFields.length) (charge : ℕ)
    (markCharge : (RT).right_grade mark + charge ≡ 0 [MOD (RT).rightOrder])
    (difference : ((rowFinalUnit divides twoPower g (nativeSourceOne C.large)).negate divides).val.val + charge ≡
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val.val [MOD period])
    (live : ∃ y, (PT).rightFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, (PT).rightFields.get mark y ≠ 0 → ‖embed ((PT).rightFields.get mark y)‖ = 1)
    [Fintype (FieldReaderClass (rightRequestedRows (P := D.transpose.presentation) DR.control.conjugate
      ((PT).rightFields.get mark) ((rowFinalUnit divides twoPower g (nativeSourceOne C.large)).negate divides).val
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val))]
    (y : DR.Label) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρr : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    (hρ : ∀ x z, ρ x z = ∑ p : Fin q × Fin q, if z = pinsR p then rightRequestedRows (P := D.transpose.presentation)
      DR.control.conjugate ((PT).rightFields.get mark)
      ((rowFinalUnit divides twoPower g (nativeSourceOne C.large)).negate divides).val
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val x p else 0)
    {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat] (I : EvenTableInputs E St Cat)
    (FD : I.FieldDecoderSquares) (typing : RouteTyping) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      (E.rowDatum divides twoPower y g κ ρ hρr).word [((I.replayTable FD typing).L.strand false, false)]
      (fun o i => (E.rowDatum divides twoPower y g κ ρ hρr).entry (i.reverse ++ o)) := by
  classical
  have periodPositive : 0 < period := by have := C.large; omega
  have hu : (rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) C.large)).val.val + 2 * g ≡
      1 [MOD period] := rowFinalUnit_modEq divides twoPower g _
  -- the charge is `-2g`, so the field has the grade `2g`
  have hc : charge + 2 * g ≡ 0 [MOD period] := by
    have nu := (rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) C.large)).negate_modEq
      divides
    have n1 := (nativeSourceOne (phasePeriod := phasePeriod) C.large).negate_modEq divides
    have hone : (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val = 1 := rfl
    have hu' := hu
    rw [hone] at n1
    rw [← ZMod.natCast_eq_natCast_iff] at nu n1 hu' difference ⊢
    push_cast at nu n1 hu' difference ⊢
    linear_combination difference - nu + n1 + hu'
  have markL : D.residuePalette.left_grade mark + 2 * (period - g) ≡ 0 [MOD D.residuePalette.leftOrder] := by
    have m0 : D.residuePalette.left_grade mark + charge ≡ 0 [MOD D.residuePalette.leftOrder] := markCharge
    have c0 := hc.of_dvd C.leftDivides
    have hz : ((period : ℕ) : ZMod D.residuePalette.leftOrder) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr C.leftDivides
    rw [← ZMod.natCast_eq_natCast_iff] at m0 c0 ⊢
    push_cast [Nat.cast_sub hgN] at m0 c0 ⊢
    rw [hz]
    linear_combination m0 - c0
  -- the exponents `(1, 1 + 2(N - g))` of the reader
  have twoN : 0 < 2 * period := by omega
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * period), a.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (2 * period), b.val = (1 + 2 * (period - g)) % (2 * period) :=
    ⟨⟨(1 + 2 * (period - g)) % (2 * period), Nat.mod_lt _ twoN⟩, rfl⟩
  have hab : a.val + 2 * (period - g) ≡ b.val [MOD 2 * period] := by
    rw [ha, hb]
    exact (Nat.mod_modEq _ _).symm
  have hbu : b.val ≡ (rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) C.large)).val.val
      [MOD period] := by
    have h1 : b.val ≡ 1 + 2 * (period - g) [MOD period] := by
      rw [hb]
      exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_left period 2)
    have hz : ((period : ℕ) : ZMod period) = 0 := ZMod.natCast_self period
    have hu' := hu
    rw [← ZMod.natCast_eq_natCast_iff] at h1 hu' ⊢
    push_cast [Nat.cast_sub hgN] at h1 hu'
    rw [hz] at h1
    linear_combination h1 - hu'
  have bUnit : b.val.Coprime phasePeriod := by
    unfold Nat.Coprime
    rw [(hbu.of_dvd divides).gcd_eq]
    exact (rowFinalUnit divides twoPower g (nativeSourceOne (phasePeriod := phasePeriod) C.large)).property
  have aUnit : a.val.Coprime phasePeriod := by
    rw [ha]
    exact Nat.coprime_one_left _
  -- the native row reader gadget
  have finLeft : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))).Finite := by
    have e : operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) = fun _ : Fin 2 => false := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact C.finiteL
  have finRight : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour FieldReaderCycle.rightControl FieldReaderCycle.rightControl)).Finite := by
    have e : operatorContour FieldReaderCycle.rightControl FieldReaderCycle.rightControl = fun _ : Fin 2 => true := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact C.finiteR
  let M := DR.control.mirror
  have edge (x z : Fin q) : D.presentation.block x z ^ (M.period-1) = DR.control.conjugate (D.presentation.block x z) :=
    (embed).injective ((DR.control.edge x z).trans (DR.control.compatible _).symm)
  have left (m : Fin D.presentation.leftFields.length) (x : Fin q) :
      D.presentation.leftFields.get (M.leftLabel m) x = DR.control.conjugate (D.presentation.leftFields.get m x) :=
    (embed).injective ((DR.control.left m x).trans (DR.control.compatible _).symm)
  have right (m : Fin D.presentation.rightFields.length) (x : Fin q) :
      D.presentation.rightFields.get (M.rightLabel m) x = DR.control.conjugate (D.presentation.rightFields.get m x) :=
    (embed).injective ((DR.control.right m x).trans (DR.control.compatible _).symm)
  obtain ⟨n, hn1, hn2, -, G, fieldChart, κg, hκg, table⟩ :=
    exists_nativeLeftReaderGadget (P := D.presentation) (R := D.residuePalette) C.positive period (period - g)
      periodPositive (C.leftDivides.trans (dvd_mul_left _ _)) (C.rightDivides.trans (dvd_mul_left _ _))
      DR.control.conjugate DR.control.compatible C.hadamard
      (fun x z => by rw [pow_mul', C.torsion, one_pow]) M edge left right mark markL live unitOnSupport finLeft finRight
      phasePeriod C.phasePositive (divides.trans (dvd_mul_left _ _)) C.phaseTorsion a b aUnit bUnit hab
  -- the gadget has `g` letters
  have hng : n + 1 = g := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hn2
    have ht1 : t = 1 := by
      rcases Nat.lt_or_ge t 1 with h | h
      · have h0 : t = 0 := by omega
        subst h0
        omega
      · rcases Nat.lt_or_ge t 2 with h' | h'
        · omega
        · have : period * 2 ≤ period * t := Nat.mul_le_mul_left _ h'
          omega
    subst ht1
    omega
  subst hng
  obtain ⟨s, hs, hK⟩ := exists_fieldClassInclusion_mul_rangeInclusion fieldChart embed (by
    obtain ⟨z, hz⟩ := live
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩)
  refine I.rowDatumRange_of_gadget divides twoPower FD typing y (n + 1) κ ρ hρr _ hρ G (κg * s) (mul_ne_zero hκg hs)
    (mixedRows (P := D.presentation.transpose) DR.control.conjugate mark a b)
    (fun x p => mixedRows_transpose_eq divides DR.control.conjugate DR.control.compatible C.torsion mark a b
      (nativeSourceOne C.large) _ (by rw [ha]; rfl) hbu x p) ?_
  intro x c p
  rw [table x c p, hK x p]
  ring

end EvenTableLetters

end SymPlGH.Record.Direct
