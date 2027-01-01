module

public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionTrace
public import SymPlGH.Evaluation.Odd.Fine.OpenedActTrace
public import SymPlGH.Evaluation.Odd.Fine.OpenedFull
public import SymPlGH.Evaluation.Odd.Chains.RightTraceFlat
public import SymPlGH.Evaluation.Odd.Structure.GaugedCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of the curry of the right action on the cut wire (Section 15)

The right-action curry `j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an isometry, and
`Tr_M(r_n^* r_(n')) = h_R^(-1) ⟨n, n'⟩_N` with the standard form of `N` (Theorem 15.11, Lemma 15.16).

* `flatAct_openedTensorHom`: the flat reading of an opened natural map on a balanced product is
  `(1 ⊗ f)` composed with the opened multiplication map `tensorMap`;
* `MaskedDoubleHadamardForm.transportedBlock_diag`: every block of the passage of `O_R` through
  `V_(L,1)` has the diagonal entries `|S| / q = h_R^{-1}` (Theorem 15.11: `|v^λ_(I J)(y)|^2 = h_R^{-1}`);
* `trace_mul_actAt_copy`: against the pointwise product, `Tr(B ρ_a) = B_(a a)`;
* `OuterOpening.trace_wireRightAct`: **the trace identity on the wire**,
  `Tr_W(l(z) r_W(· ⊗ n)) = h_R^{-1} ⟨1_N, n⟩` for the position `z = z^R_j` and every `n` of
  `N = F(A_L)`;
* `OuterOpening.rightTrace_wire_eq_counit`: **(Section 15)** in the form of the hypothesis
  of `EndAlgebra.phiOf_coiso`: `(c̄ c h_R) • t = ε_N` for the right trace `t` of the cut right action
  over `E_p = M Mᵛ` (`d = c⁻¹ ev_M`) and the counit `ε_N = N.unit^*`.

The trace identity and Step 5(iii) hold at any copied point whose blocks through the wire carrier have the diagonal
`h⁻¹` (`trace_wireRightAct_of`, `rightTrace_wire_eq_counit_of`); the statements above are the point of `O_R`, and the
mirror shore uses the point of `O_L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **(Section 15): the diagonal of every block of the transported charged passage is
`|S| / q`.** -/
theorem transportedBlock_diag (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card I / S.card)) (y : I) :
    passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
      J I₀ y y = (S.card : ℂ) * (Fintype.card I : ℂ)⁻¹ := by
  obtain ⟨normal, gram⟩ := F.chargedSourceTransport_support hadamard
  have g := F.gaugedSForm_gauged hadamard
  rw [carrierPowerPassage_one_eq _ normal gram, transportCodePassage_block,
    F.passageBlock_chargedPassage_eq_Q hadamard I₀ J]
  set Q := (F.gaugedSForm hadamard).Q I₀ J
  set Hs := (dephased C).submatrix (rowIndex C).symm C.column.symm
  have tq := SForm.transport_Q g I₀ J (rowIndex C y) (rowIndex C y)
  simp only [ite_true] at tq
  have hv : (F.gaugedSForm hadamard).v I₀ J (rowIndex C y) *
      conj ((F.gaugedSForm hadamard).v I₀ J (rowIndex C y)) = 1 := by
    simp only [SForm.v, map_mul, Complex.conj_conj]
    have u1 := g.unitK (rowIndex C y).1 (rowIndex C y).2 I₀
    have u2 := g.unitK (rowIndex C y).1 (rowIndex C y).2 J
    linear_combination (F.gaugedSForm hadamard).K (rowIndex C y).1 (rowIndex C y).2 I₀ *
      conj ((F.gaugedSForm hadamard).K (rowIndex C y).1 (rowIndex C y).2 I₀) * u2 + u1
  rw [hv, mul_one] at tq
  have hs : (Hs * Q * Hsᴴ) (rowIndex C y) (rowIndex C y) =
      ∑ u, ∑ w, dephased C y u * Q (C.column u) (C.column w) * conj (dephased C y w) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Hs, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← C.column.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← C.column.symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Equiv.apply_symm_apply]
  have hU : ∀ u, normalizedSource H y u =
      hadamardClassScale I * H y C.anchor.val * dephased C y u := by
    intro u
    rw [normalizedSource, Matrix.smul_apply, smul_eq_mul, dephased_gauge (C := C) hadamard y u]
    ring
  have hH : H y C.anchor.val * conj (H y C.anchor.val) = 1 :=
    Unitary.mul_star_self_of_mem (hadamard.apply_mem y C.anchor.val)
  have hsc : hadamardClassScale I * conj (hadamardClassScale I) = (Fintype.card I : ℂ)⁻¹ := by
    rw [← Complex.star_def, hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  have expand : (normalizedSource H * Q.submatrix C.column C.column * (normalizedSource H)ᴴ) y y =
      (hadamardClassScale I * conj (hadamardClassScale I)) * (H y C.anchor.val * conj (H y C.anchor.val)) *
        ∑ u, ∑ w, dephased C y u * Q (C.column u) (C.column w) * conj (dephased C y w) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hU,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [Complex.star_def, map_mul]
    ring
  rw [expand, hH, hsc, ← hs, tq, Fintype.card_coe]
  ring

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
open scoped Kronecker

/-- **Against the pointwise product**, `Tr(B ρ_a) = B_(a a)`. -/
theorem trace_mul_actAt_copy {Y : Type} [Fintype Y] [DecidableEq Y] (B : Matrix Y Y ℂ) (a : Y) :
    (B * actAt (coordinateCopy (C := Y))ᴴ a).trace = B a a := by
  have h : actAt (coordinateCopy (C := Y))ᴴ a = Matrix.of fun i j => if i = a ∧ j = a then 1 else 0 := by
    ext i j
    simp only [actAt, Matrix.of_apply, Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp_all [eq_comm]
  rw [h, Matrix.trace, Finset.sum_eq_single a]
  · simp [Matrix.mul_apply]
  · intro b _ hb; simp [Matrix.mul_apply, hb]
  · simp

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Y'} {Zc : F.Carrier Z}
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The flat reading of an opened natural map on a balanced product**: `(1 ⊗ f)` after the
opened multiplication map. -/
theorem flatAct_openedTensorHom {f : Matrix Y (Y × Y') ℂ}
    (hf : CodeFamily.Carrier.Hom (P.tensor Q) P f) (passP passQ passPQ) :
    flatAct (openedTensorHom R hV hp hf passP passQ passPQ passP) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (show Matrix (carrierData R P hV hp passP).Y
        ((carrierData R P hV hp passP).Y × (carrierData R Q hV hp passQ).Y) ℂ from f)) *
        OpenedCarrierData.tensorMap (carrierData R P hV hp passP) (carrierData R Q hV hp passQ) := by
  set D₁ := carrierData R P hV hp passP
  set D₂ := carrierData R Q hV hp passQ
  have hbal := RefBimodule.mul_balancing_of_balanced D₁.letter.bim D₂.letter.bim
    (cornerRefFrobenius hV).toSeparability (OpenedCarrierData.tensorMap D₁ D₂) (fun a => by
      rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_left, unop_op]
      exact OpenedCarrierData.tensorMap_balanced D₁ D₂ (Supported.pre a).2)
  change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (show Matrix D₁.Y (D₁.Y × D₂.Y) ℂ from f)) *
      (OpenedCarrierData.tensorMap D₁ D₂ *
        (show Matrix ((Fin r × D₁.Y) × (Fin r × D₂.Y)) (Fin (bc D₁.letter D₂.letter).d) ℂ from
          (bc D₁.letter D₂.letter).E)) *
      (show Matrix ((Fin r × D₁.Y) × (Fin r × D₂.Y)) (Fin (bc D₁.letter D₂.letter).d) ℂ from
          (bc D₁.letter D₂.letter).E)ᴴ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  erw [(bc D₁.letter D₂.letter).range, hbal]

end Tensor

section Flat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The right action of `b` moves through the left action of `z` and the flat right action `r` onto
the column of `N`: `Tr(r(b) l(z) r̂ (1 ⊗ n)) = Tr(l(z) r̂ (1 ⊗ r_N(b) n))`. -/
theorem trace_right_left_flatAct {W N : BimCat F} (r : W ⊗ N ⟶ W) (z b : K)
    (nv : Matrix N.bim.ι Unit ℂ) :
    (W.bim.right (op b) * W.bim.left z * (flatAct r * kronCol W.bim.ι nv)).trace =
      (W.bim.left z * (flatAct r * kronCol W.bim.ι (N.bim.right (op b) * nv))).trace := by
  rw [← W.bim.commute z b, Matrix.mul_assoc, ← Matrix.mul_assoc (W.bim.right (op b)), flatAct_right r (op b),
    Matrix.mul_assoc, kron_one_mul_kronCol]

end Flat

/-- **`|S| / q = 1 / h`** for the number `h = q / |S|` of outer classes of a class numbering on `S`. -/
theorem _root_.SymPlGH.TwoSorted.MaskedHadamardClassNumbering.support_inv_eq {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S) (hS : S.Nonempty) :
    (S.card : ℂ) * ((Fintype.card (Fin q) : ℕ) : ℂ)⁻¹ =
      ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹ := by
  have hq : (S.card : ℂ) * ((Fintype.card (Fin q) / S.card : ℕ) : ℂ) = q := by
    have h := MaskedDoubleHadamardForm.card_mul_classCount C
    rw [Fintype.card_fin] at h ⊢
    exact_mod_cast h
  simp only [Fintype.card_fin] at hq ⊢
  have hS' : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  have hqne : (q : ℂ) ≠ 0 := by
    intro h0
    have h0' : q = 0 := by exact_mod_cast h0
    subst h0'
    obtain ⟨x, _⟩ := hS
    exact x.elim0
  have hh : ((q / S.card : ℕ) : ℂ) ≠ 0 := by
    intro e
    rw [e, mul_zero] at hq
    exact hqne hq.symm
  rw [← hq]
  field_simp

namespace OuterOpening

/-- The unit of the opened algebra of bimodules on a letter is its flat unit, read on the basis. -/
theorem mat_openedFrobeniusAlgebra_unit {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}
    {η : Matrix X Unit ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {r : ℕ} {V : Matrix X (Fin r) ℂ}
    {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws} {L : Type}
    (D : L → OpenedLetterData laws std hV hp) (a : L) :
    mat (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).unit =
      unitColumns (cornerRefFrobenius hV) (D a).letter.bim ((D a).Wᴴ * (D a).u) := by
  change mat (SymPlGH.Decision.Spaces.Pair.BalObj.hom (openedFlatData D a).frobeniusAlgebra.unit) = _
  rw [SymPlGH.Decision.Spaces.Pair.BalObj.mat_eq_bflat]
  erw [FlatFrobeniusData.bflat_frobeniusAlgebra_unit]
  dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj,
    SymPlGH.Decision.Spaces.Pair.balTree, MonoidalCategoryStruct.tensorUnit,
    SymPlGH.Decision.Spaces.Pair.BalObj.bQ, BimTree.Q]
  simp only [conjTranspose_one]
  erw [Matrix.one_mul, Matrix.mul_one]
  rfl

/-- A sum over the columns of `nv` paired with `η` through `V` is one entry of the adjoint of the
    tensored column applied to `nv`. -/
theorem sum_unitCol_colAt {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {r : ℕ}
    (η : Matrix X Unit ℂ) (V : Matrix X (Fin r) ℂ) (nv : Matrix (Fin r × Y) Unit ℂ) :
    ∑ a, (ηᴴ * (V * OpenedCarrierData.colAt nv a)) () () =
      (((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * columnTensor η (onesCol Y))ᴴ * nv) () () := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, OpenedCarrierData.colAt, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, columnTensor, onesCol, Matrix.one_apply,
    star_sum, star_mul', star_star, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  calc ∑ a, ∑ j, ∑ i, star (η j ()) * (V j i * nv (i, a) ())
      = ∑ a, ∑ i, ∑ j, star (η j ()) * (V j i * nv (i, a) ()) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, star (η j ()) * (V j i * nv (i, a) ()) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun j _ => by ring

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {q : ℕ}

/-- **The trace identity on the wire at a copied point** (Lemma 15.16): for the position `z` of a
point `x` whose blocks through the wire carrier have the diagonal `h⁻¹`, the opened right action `r_W` of `N = F(A)` on
`W = F(V)` satisfies `Tr_W(l(z) r_W(· ⊗ n)) = h^{-1} ∑_a ⟨η, V n_a⟩`. -/
theorem trace_wireRightAct_of (L1 AL : F.Carrier (Fin q))
    (hρ : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (hU : ∀ t, CarrierRowUnit (AL.pass t))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι) (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι) (V * Vᴴ))
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))
    {s : σ} (x : F.X s) (i : Fin (O.n + 2)) (hi : O.sort i = s) {h : ℂ}
    (hd : ∀ b y, passageBlock (L1.pass s) b x y y = h⁻¹)
    (nv : Matrix (carrierData O.res AL hV hp pass_al).letter.bim.ι Unit ℂ) :
    ((carrierData O.res L1 hV hp pass_l1).letter.bim.left
        (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) *
      (flatAct (O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL) *
        kronCol (carrierData O.res L1 hV hp pass_l1).letter.bim.ι nv)).trace =
      h⁻¹ * ∑ a, (O.res.unitColᴴ * (V * OpenedCarrierData.colAt
          (show Matrix (Fin r × Fin q) Unit ℂ from nv) a)) () () := by
  let D₁ := carrierData O.res L1 hV hp pass_l1
  let D₂ := carrierData O.res AL hV hp pass_al
  have hflat := flatAct_openedTensorHom O.res hV hp hρ pass_l1 pass_al passL1AL
  have hnat := passNatural_of_hom O.res hV hp hρ passL1AL pass_l1
  let ρ : Matrix D₁.Y (D₁.Y × D₂.Y) ℂ := (coordinateCopy (C := Fin q))ᴴ
  have nat : D₁.c * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ρ) =
      (ρ ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) * successiveCarrierPassage D₁.c D₂.c := by
    have e := hnat
    unfold OpenedCarrierData.PassNatural at e
    have hc : (carrierData O.res (L1.tensor AL) hV hp passL1AL).c = successiveCarrierPassage D₁.c D₂.c :=
      CodeFamily.compPass_tensor O.res L1 AL
    rw [hc] at e
    exact e
  have hd' : ∀ b a', ((show Matrix D₁.Y D₁.Y ℂ from passageBlock (L1.pass s) b x) * actAt ρ a').trace =
      h⁻¹ * (fun _ => (1 : ℂ)) a' := by
    intro b a'
    exact (trace_mul_actAt_copy (passageBlock (L1.pass s) b x) a').trans (by rw [hd b a', mul_one])
  have e := OpenedCarrierData.trace_tensorMap_act D₁ D₂ ρ
    (fun e => SlotResolution.compPass_compSlotImage_code _ L1 O.res s x i e)
    (fun a => act_conj_of_natural D₁.cu' nat a) hd'
    (fun a => sum_passBlock_of_unit (fun s' y' b => compPass_unitPasses O.res AL hU s' y' b) a)
    (by rw [O.res.sum_compSlotImage_sort hi]; rfl)
    (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) rfl nv
  rw [OpenedCarrierData.letter_left_val]
  unfold wireRightAct
  rw [hflat]
  simp only [one_mul] at e
  exact e

/-- The unit column of the opened COPY carrier read against `r(b_j)` at the basis column `ν` is the entry `(j, ν)` of
`N.unit^*`. -/
theorem sum_colAt_right_eq_unit_of (AL : F.Carrier (Fin q))
    (hM : ∀ t, CarrierMagic (AL.pass t)) (hU : ∀ t, CarrierRowUnit (AL.pass t))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι) (V * Vᴴ))
    (j : Fin (cornerRefFrobenius hV).k) (ν : (carrierData O.res AL hV hp pass_al).letter.bim.ι) :
    ∑ a, (O.res.unitColᴴ * (V * OpenedCarrierData.colAt
        (show Matrix (Fin r × Fin q) Unit ℂ from
          (carrierData O.res AL hV hp pass_al).letter.bim.right (op ((cornerRefFrobenius hV).b j)) *
            basisCol ν) a)) () () =
      mat (adj (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
        (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).unit) j ν := by
  let Dl := carrierLetterData O.res AL hV hp hM hU pass_al
  let NA := (carrierData O.res AL hV hp pass_al).letter
  set bν : Matrix NA.bim.ι Unit ℂ := basisCol ν
  set R := NA.bim.right (op ((cornerRefFrobenius hV).b j))
  set uF : Matrix NA.bim.ι Unit ℂ := Dl.Wᴴ * Dl.u
  have hRu : R * uF = NA.bim.left ((cornerRefFrobenius hV).b j) * uF := by
    change Dl.letter.bim.right (op ((cornerRefFrobenius hV).b j)) *
        (show Matrix Dl.letter.bim.ι Unit ℂ from Dl.Wᴴ * Dl.u) =
      Dl.letter.bim.left ((cornerRefFrobenius hV).b j) * (show Matrix Dl.letter.bim.ι Unit ℂ from Dl.Wᴴ * Dl.u)
    rw [OpenedLetterData.letter_right, OpenedLetterData.letter_left, unop_op]
    exact Dl.unit_central (Supported.pre ((cornerRefFrobenius hV).b j)).2
  have hRh : Rᴴ = R := right_b_adj NA j
  have huF : (Vᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * columnTensor O.res.unitCol (onesCol (Fin q)) = uF := by
    simp only [uF]
    erw [Dl.W_adj]
    rfl
  rw [sum_unitCol_colAt, huF]
  dsimp only
  change (uFᴴ * (R * bν)) () () = _
  rw [mat_adj]
  conv_rhs => erw [Matrix.conjTranspose_apply, mat_openedFrobeniusAlgebra_unit]
  simp only [unitColumns]
  change (uFᴴ * (R * bν)) () () = star ((NA.bim.left ((cornerRefFrobenius hV).b j) * uF) ν ())
  rw [← hRu]
  conv_rhs => rw [← hRh]
  rw [Matrix.mul_apply]
  erw [Matrix.mul_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb : (R * bν) p () = R p ν := by
    simp only [bν, basisCol, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (show NA.bim.ι from ν) (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_eq_left_iff]
    intro h
    exact (h trivial).elim
  rw [hb, Matrix.conjTranspose_apply]
  erw [Matrix.conjTranspose_apply]
  rw [star_mul', star_star, mul_comm]

/-- The hypothesis of `rightTrace_cut_eq_counit` at the wire right action, at a copied point. -/
theorem trace_wire_counit_entry_of (L1 AL : F.Carrier (Fin q))
    (hρ : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (hM : ∀ t, CarrierMagic (AL.pass t)) (hU : ∀ t, CarrierRowUnit (AL.pass t))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι) (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι) (V * Vᴴ))
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))
    {s : σ} (x : F.X s) (i : Fin (O.n + 2)) (hi : O.sort i = s) {h : ℂ}
    (hd : ∀ b y, passageBlock (L1.pass s) b x y y = h⁻¹) :
    ∀ j (ν : (carrierData O.res AL hV hp pass_al).letter.bim.ι),
      ((carrierData O.res L1 hV hp pass_l1).letter.bim.right (op ((cornerRefFrobenius hV).b j)) *
      (carrierData O.res L1 hV hp pass_l1).letter.bim.left ⟨cornerHom hV (O.position x i), _, rfl⟩ *
      (flatAct (O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL) *
        kronCol (carrierData O.res L1 hV hp pass_l1).letter.bim.ι (basisCol ν))).trace =
      h⁻¹ * mat (adj (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).unit) j ν := by
  intro j ν
  rw [trace_right_left_flatAct]
  exact (O.trace_wireRightAct_of L1 AL hρ hU hV hp pass_l1 pass_al passL1AL x i hi hd _).trans
    (congrArg _ (O.sum_colAt_right_eq_unit_of AL hM hU hV hp pass_al j ν))

/-- **The right trace of the cut right action at a copied point** (Lemma 15.16): the right trace of the cut right
action of `N = F(A)` on `M = zW`
over `E_p = M Mᵛ` (with `d = c⁻¹ ev_M`) satisfies `(c̄ c h) • t = N.unit^*`, the hypothesis of
`EndAlgebra.phiOf_coiso`. -/
theorem rightTrace_wire_eq_counit_of (L1 AL : F.Carrier (Fin q))
    (hρ : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (hM : ∀ t, CarrierMagic (AL.pass t)) (hU : ∀ t, CarrierRowUnit (AL.pass t))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι) (V * Vᴴ))
    (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι) (V * Vᴴ))
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))
    {s : σ} (x : F.X s) (i : Fin (O.n + 2)) (hi : O.sort i = s) {h : ℂ} (hh : h ≠ 0)
    (hd : ∀ b y, passageBlock (L1.pass s) b x y y = h⁻¹)
    (hz : ∀ b, (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) * b =
      b * ⟨cornerHom hV (O.position x i), _, rfl⟩)
    (hidem : (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) * ⟨cornerHom hV (O.position x i), _, rfl⟩ =
      ⟨cornerHom hV (O.position x i), _, rfl⟩)
    (hstar : star (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) =
      ⟨cornerHom hV (O.position x i), _, rfl⟩)
    {c : ℂ} (hc : c ≠ 0) :
    (star c * c * h) •
        EndAlgebra.rightTrace (cutEnd _ hz (carrierData O.res L1 hV hp pass_l1).letter hidem hstar c)
          (cutAct (d := bimMonoidalDagger)
            (N := SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
              (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ()))
            (cutι _ hz (carrierData O.res L1 hV hp pass_l1).letter hidem hstar)
            (O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL)) =
      adj (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
        (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).unit :=
  rightTrace_cut_eq_counit _ hz _ hidem hstar hc _ hh
    (O.trace_wire_counit_entry_of L1 AL hρ hM hU hV hp pass_l1 pass_al passL1AL x i hi hd)

end Generic

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

include charts in
/-- For a nonempty support `S`, `|S| / q` is the reciprocal of the number of cosets `q / |S|`. -/
theorem rightSupport_inv_eq (hS : S.Nonempty) :
    (S.card : ℂ) * ((Fintype.card (Fin q) : ℕ) : ℂ)⁻¹ =
      ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹ :=
  charts.right.support_inv_eq hS

/-- **The diagonal of the blocks of `O_R` through `V` at its copied point is `h_R⁻¹`** (Section 15). -/
theorem rightPosition_diag (hadamard : (core Pr).IsHadamard)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (hL1t : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core Pr)) charts.right.chargedPassage) 1) :
    ∀ b y, passageBlock (L1.pass true) b charts.right.referenceClass y y =
      ((Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℕ) : ℂ)⁻¹ := by
  intro b y
  rw [hL1t]
  exact (MaskedDoubleHadamardForm.transportedBlock_diag charts.rightForm hadamard b _ y).trans
    (rightSupport_inv_eq charts ⟨charts.right.anchor.val, charts.right.anchor.2⟩)

end OuterOpening

end SymPlGH.Evaluation.Odd
