module

public import SymPlGH.Evaluation.Odd.Structure.HostCornerChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host keeps the curries of the corner against the seed (Lemma 15.16)

Lemma 15.16 (`Y` is `End(Y)` applied to `|.⟩⟨w|`, and `ĉ(e_λ ⊗ |y⟩⟨w|) = c(e_λ ⊗ y) ⊗ ⟨w|` because `c` fixes
`w`; `c^S` equals the cable of `c` transported by `U`).

For a state `w` of the corner, `T_w(a,b)(y) = [a = y] w(b)` sends `e_y` to the matrix unit `|e_y⟩⟨w̄|`
(`seedColumns`).

* `cable_seedColumns`: if `∑_b w(b) c(b,k)(j,v) = [k = j] w(v)`, the cable of `c` through `End(Y)` maps
  `d ⊗ |e_y⟩⟨w̄|` to `c(d ⊗ e_y) ⊗ ⟨w̄|`: `ĉ (1 ⊗ T_w) = (T_w ⊗ 1) c`;
* `MaskedDoubleHadamardForm.chargedFineCrossing_star_fix`: the charged fine crossing with the conjugate
  state `c~ = c(star w)` satisfies this for a unimodular `w`;
* `sHostMatrix_isometry`: the S-host matrix of unitaries is an isometry;
* `SupportFinePalette.hostChart_coisometry`: the chart `K` of the corner (the left chart compressed by
  the masked source) is a coisometry, `K K^* = 1`;
* `SupportFinePalette.hostCurry_gram`, `SupportFinePalette.hostCorner_compress`: `t₀^* t₀ = |S|`, and
  `c~` is the compression `|S|⁻¹ (t₀^* ⊗ 1) c^S (1 ⊗ t₀)` of the S-host;
* `SupportFinePalette.hostCorner_keep`: at the fine palette of a support pair, the S-host keeps the
  curries `t₀ = K^* T_w` of the corner against the seed and acts on them as `c~`:
  `(I ⊗ S)(R_L ⊗ I)(1 ⊗ t₀) = (t₀ ⊗ 1) c~`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd
open scoped Classical Matrix Kronecker ComplexOrder

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- The curries `T_w(a,b)(y) = [a = y] w(b)` of the coordinate vectors against a state `w`: the matrix
units `|e_y⟩⟨w̄|` of `End(Y) = Y ⊗ Yᵛ`. -/
def seedColumns {Y : Type} [DecidableEq Y] (w : Y → ℂ) : Matrix (Y × Y) Y ℂ :=
  Matrix.of fun ab y => if ab.1 = y then w ab.2 else 0

/-- **The cable keeps the curries against a fixed state** (Lemma 15.16): if
`∑_b w(b) c(b,k)(j,v) = [k = j] w(v)`, then `ĉ (1 ⊗ T_w) = (T_w ⊗ 1) c`. -/
theorem cable_seedColumns {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Y) (Y × Y) ℂ)
    (w : Y → ℂ) (hfix : ∀ k j v, ∑ b, w b * c (b, k) (j, v) = if k = j then w v else 0) :
    reverseEndPassage (checkerboardMatePassage c) * ((1 : Matrix Y Y ℂ) ⊗ₖ seedColumns w) =
      (seedColumns w ⊗ₖ (1 : Matrix Y Y ℂ)) * c := by
  ext ⟨⟨x, x'⟩, a⟩ ⟨d, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, seedColumns,
    Matrix.of_apply, endCable_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single d (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
  simp only [ite_true]
  calc ∑ x_3, (∑ h, c (x, h) (d, y) * c (x_3, h) (a, x')) * w x_3
      = ∑ h, c (x, h) (d, y) * ∑ x_3, w x_3 * c (x_3, h) (a, x') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = w x' * 1 * c (x, a) (d, y) := by
        simp only [hfix, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- **The charged fine crossing with the conjugate state fixes the state** (Lemma 15.16, read on `c~`):
for a unimodular `w`, `∑_b w(b) c~(b,k)(j,v) = [k = j] w(v)`. -/
theorem MaskedDoubleHadamardForm.chargedFineCrossing_star_fix {C : MaskedHadamardClassNumbering H S}
    (F : MaskedDoubleHadamardForm C) (w : S → ℂ) (unit : ∀ s, star (w s) * w s = 1) (k j v : S) :
    ∑ b, w b * F.chargedFineCrossing (star w) (b, k) (j, v) = if k = j then w v else 0 := by
  set A := F.columnFactor C.referenceClass with hAdef
  have hA := F.columnHadamard C.referenceClass
  have um : ∀ x y, A x y * star (A x y) = 1 := fun x y => Unitary.mul_star_self_of_mem (hA.apply_mem x y)
  have row : ∀ j k : S, ∑ b, A j b * star (A k b) = if j = k then (Fintype.card S : ℂ) else 0 := by
    intro j k
    have e := congrFun (congrFun hA.mul_conjTranspose j) k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at e
    rw [← e]
  have hn : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨k⟩).ne'
  simp only [F.chargedFineCrossing_entry, Pi.star_apply, star_star, ← hAdef]
  have term : ∀ b, w b * (star (w b) * ((Fintype.card S : ℂ)⁻¹ * (A j b * star (A j v)) *
      star (A k b * star (A k v))) * w v) =
      ((Fintype.card S : ℂ)⁻¹ * (star (A j v) * A k v * w v)) * (A j b * star (A k b)) := by
    intro b
    have e := unit b
    simp only [star_mul', star_star]
    linear_combination ((Fintype.card S : ℂ)⁻¹ * (star (A j v) * A k v * w v) * (A j b * star (A k b))) * e
  rw [Finset.sum_congr rfl fun b _ => term b, ← Finset.mul_sum, row]
  by_cases hkj : k = j
  · subst hkj
    have e := um k v
    simp only [ite_true]
    field_simp
    linear_combination (w v) * e
  · simp [hkj, Ne.symm hkj]

/-- **The S-host matrix of two isometries is an isometry** (Lemma 15.16: `c^S = (I ⊗ S)(R_L ⊗ I)` is unitary). -/
theorem sHostMatrix_isometry {q : ℕ} {S : Finset (Fin q)} (r : Matrix (S × S) (S × S) ℂ)
    (s4 : Matrix (Fin q × S) (S × Fin q) ℂ) (hr : rᴴ * r = 1) (hs : s4ᴴ * s4 = 1) :
    (sHostMatrix r s4)ᴴ * sHostMatrix r s4 = 1 := by
  have hr' : ∀ d l d' l', ∑ a, ∑ e, star (r (a, e) (d, l)) * r (a, e) (d', l') =
      if d = d' ∧ l = l' then 1 else 0 := by
    intro d l d' l'
    have h := congrFun (congrFun hr (d, l)) (d', l')
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at h
    exact h
  have hs' : ∀ e z e' z', ∑ y, ∑ f, star (s4 (y, f) (e, z)) * s4 (y, f) (e', z') =
      if e = e' ∧ z = z' then 1 else 0 := by
    intro e z e' z'
    have h := congrFun (congrFun hs (e, z)) (e', z')
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at h
    exact h
  let Am : Matrix ((S × Fin q) × S) ((S × S) × Fin q) ℂ :=
    Matrix.of fun ayf aez => if ayf.1.1 = aez.1.1 then s4 (ayf.1.2, ayf.2) (aez.1.2, aez.2) else 0
  let Bm : Matrix ((S × S) × Fin q) (S × (S × Fin q)) ℂ :=
    Matrix.of fun aez dlz => if aez.2 = dlz.2.2 then r aez.1 (dlz.1, dlz.2.1) else 0
  have hfac : sHostMatrix r s4 = Am * Bm := by
    ext ⟨⟨a, y⟩, f⟩ ⟨d, l, z⟩
    simp only [sHostMatrix, Am, Bm, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hb]) (by simp)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    ring
  have hA : Amᴴ * Am = 1 := by
    ext ⟨⟨a, e⟩, z⟩ ⟨⟨a', e'⟩, z'⟩
    simp only [Am, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.one_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hb]) (by simp)]
    by_cases haa : a = a'
    · subst haa
      simp only [ite_true, true_and, hs']
    · simp [haa]
  have hB : Bmᴴ * Bm = 1 := by
    ext ⟨d, l, z⟩ ⟨d', l', z'⟩
    simp only [Bm, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hzz : z = z'
    · subst hzz
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr', and_true]
    · simp only [hzz, and_false, ite_false]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x1 _ => ?_
      split_ifs with h1 h2 <;> simp_all
  rw [hfac, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Amᴴ, hA, Matrix.one_mul, hB]

/-- The square modulus of the scale of the corner chart is `|S|`. -/
theorem hostChart_scale (CR : MaskedHadamardClassNumbering H S) [Nonempty S] :
    (hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
      star ((hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) =
      (Fintype.card S : ℂ) := by
  have hq := MaskedDoubleHadamardForm.card_mul_classCount CR
  rw [star_mul', star_inv₀, hadamardClassScale_adjoint, hadamardClassScale_adjoint]
  have e1 := hadamardClassScale_mul_self (D := Fin q)
  have e2 := hadamardClassScale_mul_self (D := Fin (Fintype.card (Fin q) / S.card))
  simp only [Fintype.card_fin] at hq
  have hqc : (q : ℂ) = (S.card : ℂ) * ((q / S.card : ℕ) : ℂ) := by exact_mod_cast hq.symm
  have h0 : ((q / S.card : ℕ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqc
    exact (Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary S).val).ne') hqc
  calc _ = ((hadamardClassScale (Fin q)) * hadamardClassScale (Fin q))⁻¹ *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
          hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) := by
        rw [mul_inv]; ring
    _ = _ := by
        rw [e1, e2, inv_inv]
        simp only [Fintype.card_fin, Fintype.card_coe]
        rw [hqc]
        field_simp

/-- **The chart of the corner is a coisometry** (Lemma 15.16: of the same dimension `a^2`, it is
`End(U Y)`): at the fine palette of a support pair, `K = (U_m ⊗ conj U_m)^* G_L` satisfies `K K^* = 1`. -/
theorem SupportFinePalette.hostChart_coisometry {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) [Nonempty S] :
    let K := (CR.maskedSource ⊗ₖ CR.maskedSource.map star)ᴴ * outerChartL H (fineIncidence CR)
    K * Kᴴ = 1 := by
  intro K
  have hadamard : H.IsHadamard := X.core ▸ X.hadamard
  set κ := (hadamardClassScale (Fin q))⁻¹ * hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))
    with hκdef
  have hK : ∀ s t l y, K (s, t) (l, y) = if y = CR.column.symm (CR.referenceClass, t) then
      κ * familyTranspose FR.referenceSourceEndInclusion (s, t) l else 0 := by
    intro s t l y
    refine (chart_corner CR hadamard s t l y).trans ?_
    rw [FR.fineSourceCorner_eq_transpose hadamard l]
    rfl
  have hinj : ∀ t t' : S, CR.column.symm (CR.referenceClass, t) = CR.column.symm (CR.referenceClass, t') ↔
      t = t' := by
    intro t t'
    constructor
    · intro h
      have := congrArg (fun y => (CR.column y).2) h
      simpa using this
    · rintro rfl; rfl
  ext ⟨s, t⟩ ⟨s', t'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hK, apply_ite (star : ℂ → ℂ),
    star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases htt : t = t'
  · subst htt
    simp only [ite_true, and_true]
    have e : ∀ l, κ * familyTranspose FR.referenceSourceEndInclusion (s, t) l *
        star (κ * familyTranspose FR.referenceSourceEndInclusion (s', t) l) =
        (κ * star κ) * (familyTranspose FR.referenceSourceEndInclusion (s, t) l *
          star (familyTranspose FR.referenceSourceEndInclusion (s', t) l)) := by
      intro l; rw [star_mul']; ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum, FR.familyTranspose_column, hκdef,
      hostChart_scale CR]
    have hn : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    split_ifs
    · field_simp
    · simp
  · have hne : ¬ CR.column.symm (CR.referenceClass, t') = CR.column.symm (CR.referenceClass, t) :=
      fun h => htt ((hinj t' t).mp h).symm
    simp [hne, htt]

/-- The curries of a unimodular state have Gram `|Y|`. -/
theorem seedColumns_gram {Y : Type} [Fintype Y] [DecidableEq Y] (w : Y → ℂ)
    (unit : ∀ s, star (w s) * w s = 1) : (seedColumns w)ᴴ * seedColumns w = (Fintype.card Y : ℂ) • 1 := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, seedColumns, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  simp only [ite_true]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp [h]

/-- **The S-host keeps the curries of the corner against the seed** (Lemma 15.16): at the fine
palette of a support pair, with `K = (U_m ⊗ conj U_m)^* G_L` the chart of the corner and
`t₀ = K^* T_w` the curries `|e_y⟩⟨w̄|` read in the host, `(I ⊗ S)(R_L ⊗ I)(1 ⊗ t₀) = (t₀ ⊗ 1) c~`. -/
theorem SupportFinePalette.hostCorner_keep {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) [Nonempty S] :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let ct := FR.chargedFineCrossing (star w)
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    let hadamard : H.IsHadamard := X.core ▸ X.hadamard
    let K := (CR.maskedSource ⊗ₖ CR.maskedSource.map star)ᴴ * outerChartL H (fineIncidence CR)
    let t₀ := Kᴴ * seedColumns w
    sHostMatrix RL (fourCycleS CR FR hadamard) * ((1 : Matrix S S ℂ) ⊗ₖ t₀) =
      (t₀ ⊗ₖ (1 : Matrix S S ℂ)) * ct := by
  intro w c ct V RL hadamard K t₀
  have flat (s : S) : star (w s) * w s = 1 := by
    apply X.unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have flat' (s : S) : star ((star w) s) * (star w) s = 1 := by
    simp only [Pi.star_apply, star_star]
    rw [mul_comm]; exact flat s
  have hct := (FR.chargedFineCrossing_blocks (star w) flat').unitary
  have hKK : K * Kᴴ = 1 := X.hostChart_coisometry CR FR
  have hRL := (X.restrict_unitary CR FR).1
  have hS4 : (fourCycleS CR FR hadamard)ᴴ * fourCycleS CR FR hadamard = 1 :=
    fourCycleS_isometry CR FR hadamard
  have hiso := sHostMatrix_isometry RL (fourCycleS CR FR hadamard) hRL hS4
  have hcable := X.hostCorner_eq_cable CR FR
  have hkeep := cable_seedColumns ct w (FR.chargedFineCrossing_star_fix w flat)
  set sH := sHostMatrix RL (fourCycleS CR FR hadamard) with hsH
  set Tw := seedColumns w with hTw
  have hKt : K * t₀ = Tw := by
    change K * (Kᴴ * Tw) = Tw
    rw [← Matrix.mul_assoc, hKK, Matrix.one_mul]
  have hPt : (Kᴴ * K) * t₀ = t₀ := by
    rw [Matrix.mul_assoc, hKt]
  have htt : t₀ᴴ * t₀ = (Fintype.card S : ℂ) • 1 := by
    change (Kᴴ * Tw)ᴴ * (Kᴴ * Tw) = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc K,
      hKK, Matrix.one_mul, hTw, seedColumns_gram w flat]
  set Xm := sH * ((1 : Matrix S S ℂ) ⊗ₖ t₀) with hXm
  set Ym := (t₀ ⊗ₖ (1 : Matrix S S ℂ)) * ct with hYm
  have h1 : (K ⊗ₖ (1 : Matrix S S ℂ)) * Xm = (K ⊗ₖ (1 : Matrix S S ℂ)) * Ym := by
    have e : (1 : Matrix S S ℂ) ⊗ₖ t₀ = ((1 : Matrix S S ℂ) ⊗ₖ Kᴴ) * ((1 : Matrix S S ℂ) ⊗ₖ Tw) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hXm, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcable, hkeep, hYm, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hKt]
  have h2 : ((Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ)) * Ym = Ym := by
    rw [hYm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPt]
  have hP : ((Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ))ᴴ = (Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
  have hXX : Xmᴴ * Xm = (Fintype.card S : ℂ) • 1 := by
    rw [hXm, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc sHᴴ, hiso, Matrix.one_mul,
      conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, htt,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hYY : Ymᴴ * Ym = (Fintype.card S : ℂ) • 1 := by
    rw [hYm, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (t₀ ⊗ₖ (1 : Matrix S S ℂ))ᴴ,
      conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, htt,
      Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      hct.1]
  have hYX : Ymᴴ * Xm = Ymᴴ * Ym := by
    have hYP : Ymᴴ = Ymᴴ * ((Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ)) := by
      conv_lhs => rw [← h2]
      rw [conjTranspose_mul, hP]
    have hsplit : (Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ) =
        (Kᴴ ⊗ₖ (1 : Matrix S S ℂ)) * (K ⊗ₖ (1 : Matrix S S ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e : Ymᴴ * Xm = Ymᴴ * ((Kᴴ ⊗ₖ (1 : Matrix S S ℂ)) * ((K ⊗ₖ (1 : Matrix S S ℂ)) * Xm)) := by
      rw [← Matrix.mul_assoc (Kᴴ ⊗ₖ (1 : Matrix S S ℂ)), ← hsplit,
        ← Matrix.mul_assoc Ymᴴ ((Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ)) Xm, ← hYP]
    rw [e, h1, ← Matrix.mul_assoc (Kᴴ ⊗ₖ (1 : Matrix S S ℂ)), ← hsplit,
      ← Matrix.mul_assoc Ymᴴ ((Kᴴ * K) ⊗ₖ (1 : Matrix S S ℂ)) Ym, ← hYP]
  have hXY : Xmᴴ * Ym = Ymᴴ * Ym := by
    have e1 := conjTranspose_mul Ymᴴ Xm
    rw [conjTranspose_conjTranspose] at e1
    rw [← e1, hYX, conjTranspose_mul, conjTranspose_conjTranspose]
  have hz : (Xm - Ym)ᴴ * (Xm - Ym) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hXX, hXY, hYX, hYY]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

end SymPlGH.TwoSorted
