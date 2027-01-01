module

public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorLaws
public import SymPlGH.Evaluation.Frames.CarrierPinCurry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin of the outer codes inside the wire and its dual (Lemma 15.17)

Lemma 15.17 (`End(V) = V ⊗ Vᵛ` as a carrier of the reference; after forgetting to `K'`, `A` is an actual
supported object in a word of `F_(K')(V)` and its dual; the readers `(I ⊗ p_0^*) c_0`; every `z_c` has the same
rank).

At the matrices `M` of the left shore of a support pair, with `V = L1`, `Vᵛ = Lv` and the copied points of the two outer
codes:

* `Lv_mate`: `Vᵛ` is the mate of `V`, blockwise `B^(Vᵛ)_(a c) = (B^V_(c a))ᵀ`;
* `wirePinRaw`: the pin point `c = (l, r)` goes to `z_c = B^(O_L)_(p_L ← l) B^(O_R)_(p_R ← r)` on `V`, read as a vector
  of `V ⊗ Vᵛ`; `wirePinRaw_hom`: it is natural from the pin `line false ⊗ line true`;
* `wirePin_normSq`: every `z_c` has the squared norm `|S| |T| / q` (Lemma 15.17, the trace of the reader products);
* `wirePin`, `wirePin_hom`, `wirePin_iso`: **the normalized pin is a natural isometry** from the pin into `V ⊗ Vᵛ`
  (no `z_c` vanishes: `wirePin_ne`), and `wirePin_mul_conj`: its range projection is `q / (|S| |T|)` times
  `wirePinRaw wirePinRawᴴ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The dual of the wire is the mate of the wire**: `B^(Vᵛ)_(a c) = (B^V_(c a))ᵀ` for both outer codes. -/
theorem Lv_mate (s : Bool) (a c : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (M.Lv.pass s) a c = (passageBlock (M.L1.pass s) c a)ᵀ := by
  have pos := C.entryPositive
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have mateL1 : ∀ s a b, passageBlock (M.L1.pass s) a b = (passageBlock (M.Lv.pass s) b a)ᵀ := by
    intro s a b
    cases s
    · rw [M.L1_false, M.Lv_false]
      exact passageBlock_mate_of_add pos lawsQL (x := (period - 1) * (period - 1)) (y := (period - 1) * 1)
        (by rw [← Nat.mul_add, Nat.sub_add_cancel pos, Nat.mul_mod_left]) a b
    · rw [M.L1_true, M.Lv_true]
      exact passageBlock_mate_of_add pos lawsPL (x := period - 1) (y := 1)
        (by rw [Nat.sub_add_cancel pos, Nat.mod_self]) a b
  rw [mateL1 s c a, transpose_transpose]

/-- **The raw pin of the outer codes in the wire and its dual**: `c ↦ z_c`, read as a vector of `V ⊗ Vᵛ`. -/
abbrev wirePinRaw : Matrix (Fin q × Fin q)
    ((outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true) ℂ :=
  pinCurryRaw M.L1 false true charts.left.referenceClass charts.right.referenceClass

/-- **Every `z_c` has the squared norm `|S| |T| / q`** (Lemma 15.17). -/
theorem wirePin_normSq (c : (outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true) :
    (pinNormSq M.L1 false true charts.left.referenceClass charts.right.referenceClass c : ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  set Ra := passageBlock (M.L1.pass false) charts.left.referenceClass c.1
  set Rb := passageBlock (M.L1.pass true) charts.right.referenceClass c.2
  have e := congrFun (congrFun (pinCurryRaw_gram M.L1 false true charts.left.referenceClass
    charts.right.referenceClass) c) c
  rw [Matrix.diagonal_apply_eq] at e
  have tr : ((pinCurryRaw M.L1 false true charts.left.referenceClass charts.right.referenceClass)ᴴ *
      pinCurryRaw M.L1 false true charts.left.referenceClass charts.right.referenceClass) c c =
      ((Ra * Rb)ᴴ * (Ra * Rb)).trace := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pinCurryRaw, Matrix.of_apply]
    exact Finset.sum_comm
  have hRa : Raᴴ = Ra := ((M.L1.magic false).hermitian _ _).eq
  have hRb : Rbᴴ = Rb := ((M.L1.magic true).hermitian _ _).eq
  rw [← e, tr, Matrix.conjTranspose_mul, hRa, hRb, ← M.trace_L1_cellReaders c.1 c.2]
  have h1 : Rb * Ra * (Ra * Rb) = Rb * (Ra * Ra) * Rb := by simp only [Matrix.mul_assoc]
  have ha : Ra * Ra = Ra := ((M.L1.magic false).rowProduct _ c.1 c.1).trans (ite_eq_left rfl)
  have hb : Rb * Rb = Rb := ((M.L1.magic true).rowProduct _ c.2 c.2).trans (ite_eq_left rfl)
  rw [h1, ha, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hb, Matrix.trace_mul_comm]

/-- **The normalized pin of the outer codes in the wire and its dual.** -/
abbrev wirePin : Matrix (Fin q × Fin q)
    ((outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true) ℂ :=
  pinCurry M.L1 false true charts.left.referenceClass charts.right.referenceClass

/-- **The normalized pin is natural** from `line false ⊗ line true` to `V ⊗ Vᵛ`. -/
theorem wirePin_hom :
    Carrier.Hom (((outerCodeFamily _ _ M.hL M.hR).lineCarrier false).tensor
      ((outerCodeFamily _ _ M.hL M.hR).lineCarrier true)) (M.L1.tensor M.Lv) M.wirePin :=
  pinCurry_hom M.L1 M.Lv (Lv_mate M) M.flipsL M.flipsR

/-- For each pair of outer codes, the product of the left and right passage blocks at the reference
    classes is nonzero. -/
theorem wirePin_ne (c : (outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true) :
    passageBlock (M.L1.pass false) charts.left.referenceClass c.1 *
      passageBlock (M.L1.pass true) charts.right.referenceClass c.2 ≠ 0 := by
  intro h
  have e := M.trace_L1_cellReaders c.1 c.2
  rw [h, Matrix.trace_zero] at e
  have hS : (pair.rightSupport.card : ℂ) ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem x.2)
  have hT : (pair.leftSupport.card : ℂ) ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.leftSupport)
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem x.2)
  have hq : (q : ℂ)⁻¹ ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos x.1).ne')
  exact (mul_ne_zero (mul_ne_zero hS hT) hq) e.symm

/-- **The normalized pin is an isometry** from the pin into `V ⊗ Vᵛ`. -/
theorem wirePin_iso : M.wirePinᴴ * M.wirePin = 1 :=
  pinCurry_iso M.L1 (wirePin_ne M)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
