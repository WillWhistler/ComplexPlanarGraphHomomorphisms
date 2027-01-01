module

public import SymPlGH.Paper.Section15StepsTransferActions

/-!
# Section 15.11, Lemma 15.38 (7f): the last-letter diagonals of the right action at the place

At the place `p = γ_𝔯(e_x)` the right action `r(p)` on `𝒩 ⊗ Z` is the sum
`∑_c R_{γ_𝔯(e_c)} ⊗ B_{x c}^*` over the entries `B_{x c}` of the passage of the code of `𝔯` through `Z`.
When every entry `B_{x c}` is `λ` times the identity on the diagonal of the last letter of `Z`
(`LastDiag`), the action `r(p)` is `λ` times the identity on the diagonal of the last letter. This is the
calculation of `junction_delta` (Lemma 15.36) with the last letter `A`, `V` or `Vᵛ`, `λ = |S|/q`.

* `LastDiag`, `lastDiag_of_diag`, `LastDiag.tensorLeft`, `LastDiag.tensorUnit`: the diagonal property of a
  letter, carried to every string ending in the letter.
* `adjRight_lastDiag`: `r(p)` is `λ` times the identity on the diagonal of the last letter;
  `selection_adjRight_selection`: in matrices, `d (r(p) ⊗ 1) d^* = λ` for a test map `d` copying the last
  letter (the identities `d₂ G d₂^* = λ` and `d₁ F d₁^* = λ` of (15.theta)).
* `AL_rightBlock_out_diag`: the entries of the passage of `C_R` through `A` out of `csup` have the diagonal
  `|S|/q`; `lastDiag_AL`, `lastDiag_L1`, `lastDiag_Lv`, `lastDiag_legCarrier`, `lastDiag_strAppend`,
  `lastDiag_strTransfer`: the strings `S₀ b` and `S₀ b A A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section LastDiagGeneric

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (r : Fin N) (x0 : F.X (sort r)) (lam : ℂ)
  {L Y Z : Type} [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The diagonal of the last letter**: every entry `B_{x₀ c}` of the passage of the code of `𝔯` through
`Z` is `λ` times the identity on the pairs of coordinates with the same last letter. -/
def LastDiag (P : F.Carrier Z) (last : Z → L) : Prop :=
  ∀ (c : F.X (sort r)) (z z' : Z), last z = last z' →
    passageBlock (P.pass (sort r)) x0 c z z' = if z = z' then lam else 0

/-- **One letter**: the diagonal entries of every `B_{x₀ c}` are `λ`. -/
theorem lastDiag_of_diag (B : F.Carrier L) (h : ∀ (c : F.X (sort r)) (x : L), passageBlock (B.pass (sort r)) x0 c x x = lam) :
    LastDiag sort r x0 lam B id := by
  intro c z z' hz
  change z = z' at hz
  subst hz
  rw [if_pos rfl, h]

/-- **A string ending in a letter with the diagonal property has it.** -/
theorem LastDiag.tensorLeft {P : F.Carrier Z} {last : Z → L} (h : LastDiag sort r x0 lam P last)
    (PY : F.Carrier Y) : LastDiag sort r x0 lam (PY.tensor P) (fun z => last z.2) := by
  intro c z z' hz
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  simp only [h _ z.2 z'.2 hz]
  have hc := congrFun (congrFun ((PY.magic (sort r)).columnSum c) z.1) z'.1
  simp only [Matrix.sum_apply, Matrix.one_apply] at hc
  rw [← Finset.sum_mul, hc]
  obtain ⟨y, w⟩ := z
  obtain ⟨y', w'⟩ := z'
  by_cases hy : y = y' <;> by_cases hw : w = w' <;> simp [hy, hw]

/-- **A unit factor at the end keeps the diagonal property.** -/
theorem LastDiag.tensorUnit {P : F.Carrier Z} {last : Z → L} (h : LastDiag sort r x0 lam P last) :
    LastDiag sort r x0 lam (P.tensor (Carrier.unitC F)) (fun z => last z.1) := by
  intro c z z' hz
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Carrier.unitC_block]
  rw [Finset.sum_eq_single x0]
  · obtain ⟨w, u⟩ := z
    obtain ⟨w', u'⟩ := z'
    cases u; cases u'
    rw [h c w w' hz]
    simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · simp

/-- The right multiplications by the images `γ_𝔯(e_c)` add up to the identity. -/
theorem sum_rightMulM_slotPoint (t t' : F.Tup sort) :
    ∑ c : F.X (sort r), rightMulM (F.frameMul sort) (slotPoint F sort r c) t t' = if t = t' then 1 else 0 := by
  have h1 := rightMulM_sum (F.frameMul sort) Finset.univ (fun c => slotPoint F sort r c)
  have h2 := sum_listGamma F sort r
  have h3 := listRight_unit F sort
  have e := congrFun (congrFun (h1.symm.trans ((congrArg _ h2).trans h3)) t) t'
  simpa [Matrix.sum_apply, Matrix.one_apply] using e

/-- **The right action at the place on the diagonal of the last letter** (`junction_delta`): `r(p)` is
`λ` times the identity on the pairs of coordinates with the same last letter. -/
theorem adjRight_lastDiag {P : F.Carrier Z} {last : Z → L} (h : LastDiag sort r x0 lam P last)
    (hlam : star lam = lam) (t t' : F.Tup sort) (z z' : Z) (hz : last z = last z') :
    adjRight F sort P (placeOne F sort r x0) (t, z) (t', z') = lam * (if t = t' ∧ z = z' then 1 else 0) := by
  have hr := FrameChain.rightActM_slotPoint F sort P r x0
  have e := congrFun (congrFun hr (t, z)) (t', z')
  refine e.trans ?_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  simp only [h _ z' z hz.symm]
  have hs := sum_rightMulM_slotPoint sort r t t'
  by_cases hzz : z' = z
  · subst hzz
    simp only [ite_true, hlam, ← Finset.sum_mul, hs]
    by_cases ht : t = t' <;> simp [ht]
  · simp [hzz, Ne.symm hzz]

/-- The 0/1 matrix of a map: `d v u = 1` exactly when `u = e v`. -/
def lastSelMat {V U : Type} [DecidableEq U] (e : V → U) : Matrix V U ℂ :=
  Matrix.of fun v u => if u = e v then 1 else 0

theorem lastSelMat_mul_mul_adj {V U : Type} [Fintype U] [DecidableEq U] (e : V → U) (A : Matrix U U ℂ) (v v' : V) :
    (lastSelMat e * A * (lastSelMat e)ᴴ) v v' = A (e v) (e v') := by
  simp [lastSelMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **A test copying the last letter**: for an injective `e : V → (𝒩 ⊗ Z) ⊗ W` along which equal
`W`-coordinates force equal last letters of `Z`, `d (r(p) ⊗ 1_W) d^* = λ`, `d` the 0/1 matrix of `e`. -/
theorem selection_adjRight_selection {P : F.Carrier Z} {last : Z → L} (h : LastDiag sort r x0 lam P last)
    (hlam : star lam = lam) {V W : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
    (e : V → (F.Tup sort × Z) × W) (he : Function.Injective e)
    (hw : ∀ v v', (e v).2 = (e v').2 → last (e v).1.2 = last (e v').1.2) :
    lastSelMat e * (adjRight F sort P (placeOne F sort r x0) ⊗ₖ (1 : Matrix W W ℂ)) * (lastSelMat e)ᴴ = lam • 1 := by
  ext v v'
  rw [lastSelMat_mul_mul_adj, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hW : (e v).2 = (e v').2
  · rw [if_pos hW, adjRight_lastDiag sort r x0 lam h hlam _ _ _ _ (hw v v' hW)]
    by_cases hv : v = v'
    · subst hv; simp
    · have hne : e v ≠ e v' := fun h' => hv (he h')
      have : ¬((e v).1.1 = (e v').1.1 ∧ (e v).1.2 = (e v').1.2) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Prod.ext h1 h2) hW)
      simp [this, hv]
  · have hv : v ≠ v' := fun h' => hW (by rw [h'])
    simp [hW, hv]

end LastDiagGeneric

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- The constant `λ = |S|/q = 1/n_R`. -/
abbrev lamR (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹

theorem star_lamR : star (lamR pair) = lamR pair := by
  simp [lamR, mul_comm]

/-- **The entries of the passage of `C_R` through `A` out of `csup` have the diagonal `|S|/q`**: embed `A`
into `V ⊗ Vᵛ` by the coordinate copy, read at `(x, x)`, use the diagonal of `Vᵛ` and the column sums of `V`. -/
theorem AL_rightBlock_out_diag (b : (OF).X true) (x : Fin q) :
    passageBlock (M.AL.pass true) charts.right.referenceClass b x x = lamR pair := by
  have e := congrArg (fun A : Matrix (Fin q × Fin q) (Fin q) ℂ => A (x, x) x)
    (M.AL_diagL true charts.right.referenceClass b)
  have hl : ∀ (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ),
      (A * coordinateCopy (C := Fin q)) (x, x) x = A (x, x) (x, x) := by
    intro A
    rw [Matrix.mul_apply, Finset.sum_eq_single (x, x)]
    · simp [coordinateCopy]
    · intro p _ hp; simp [coordinateCopy, hp]
    · simp
  have hr : ∀ (B : Matrix (Fin q) (Fin q) ℂ), (coordinateCopy (C := Fin q) * B) (x, x) x = B x x := by
    intro B
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [coordinateCopy]
    · intro y _ hy
      have : ¬((x, x) = (y, y)) := fun h' => hy (Prod.mk.inj h').1.symm
      simp [coordinateCopy, this]
    · simp
  simp only [hl, hr] at e
  rw [← e, Carrier.tensor_pass]
  have hs := congrFun (congrFun (passageBlock_successiveCarrierPassage (M.L1.pass true) (M.Lv.pass true)
    charts.right.referenceClass b) (x, x)) (x, x)
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at hs
  rw [hs, Finset.sum_congr rfl fun h _ => by rw [M.Lv_rightBlock_out_diag h x]]
  rw [← Finset.sum_mul]
  have hc := congrFun (congrFun ((M.L1.magic true).columnSum b) x) x
  simp only [Matrix.sum_apply, Matrix.one_apply, ite_true] at hc
  rw [hc, one_mul]

variable (k : ℕ) (r : Fin k)

theorem lastDiag_AL :
    LastDiag (listR k) r charts.right.referenceClass (lamR pair) M.AL id :=
  lastDiag_of_diag (listR k) r _ _ M.AL fun c x => AL_rightBlock_out_diag M c x

theorem lastDiag_L1 :
    LastDiag (listR k) r charts.right.referenceClass (lamR pair) M.L1 id :=
  lastDiag_of_diag (listR k) r _ _ M.L1 fun c x => M.L1_rightBlock_out_diag c x

theorem lastDiag_Lv :
    LastDiag (listR k) r charts.right.referenceClass (lamR pair) M.Lv id :=
  lastDiag_of_diag (listR k) r _ _ M.Lv fun c x => M.Lv_rightBlock_out_diag c x

theorem lastDiag_legCarrier (b : Bool) :
    LastDiag (listR k) r charts.right.referenceClass (lamR pair) ((shoreKindCharts M).legCarrier b) id := by
  cases b
  · exact lastDiag_Lv M k r
  · exact lastDiag_L1 M k r

/-- The last letter of the string `S₀ b`. -/
abbrev strLast (S₀ : List Bool) (b : Bool) (z : strType q (S₀ ++ [b])) : Fin q :=
  (strAppendEquiv S₀ [b] z).2.1

/-- **The string `S₀ b`** has the diagonal property at its last letter `b`. -/
theorem lastDiag_strAppend (b : Bool) : ∀ S₀ : List Bool,
    LastDiag (listR k) r charts.right.referenceClass (lamR pair) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
      (strLast S₀ b)
  | [] => (lastDiag_legCarrier M k r b).tensorUnit (listR k) r _ _
  | a :: S₀ => (lastDiag_strAppend b S₀).tensorLeft (listR k) r _ _ ((shoreKindCharts M).legCarrier a)

/-- **The string `S₀ b A A`** has the diagonal property at its last letter `A`. -/
theorem lastDiag_strTransfer (X : List Bool) :
    LastDiag (listR k) r charts.right.referenceClass (lamR pair)
      (((shoreKindCharts M).strCarrier X).tensor (M.AL.tensor M.AL)) (fun z => z.2.2) :=
  ((lastDiag_AL M k r).tensorLeft (listR k) r _ _ M.AL).tensorLeft (listR k) r _ _ _

/-- **`d₁ F d₁^* = λ`** (15.theta), in entries: on `𝒩 ⊗ S₀ b`, `r(p)` is `|S|/q` times the identity on the
pairs of coordinates with the same last letter. -/
theorem adjRight_strAppend_diag (S₀ : List Bool) (b : Bool) (t t' : ListTup M k) (z z' : strType q (S₀ ++ [b]))
    (hz : strLast S₀ b z = strLast S₀ b z') :
    adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listR k) r charts.right.referenceClass) (t, z) (t', z') =
      lamR pair * (if t = t' ∧ z = z' then 1 else 0) :=
  adjRight_lastDiag (listR k) r _ _ (lastDiag_strAppend M k r b S₀) (star_lamR (pair := pair)) t t' z z' hz

/-- **`d₂ G d₂^* = λ`** (15.theta), in entries: on `𝒩 ⊗ X A A`, `r(p)` is `|S|/q` times the identity on the
pairs of coordinates with the same last letter `A`. -/
theorem adjRight_strTransfer_diag (X : List Bool) (t t' : ListTup M k)
    (z z' : strType q X × (Fin q × Fin q)) (hz : z.2.2 = z'.2.2) :
    adjRight (OF) (listR k) (((shoreKindCharts M).strCarrier X).tensor (M.AL.tensor M.AL))
        (placeOne (OF) (listR k) r charts.right.referenceClass) (t, z) (t', z') =
      lamR pair * (if t = t' ∧ z = z' then 1 else 0) :=
  adjRight_lastDiag (listR k) r _ _ (lastDiag_strTransfer M k r X) (star_lamR (pair := pair)) t t' z z' hz

end Corner

end SymPlGH.Paper.Section15Steps
