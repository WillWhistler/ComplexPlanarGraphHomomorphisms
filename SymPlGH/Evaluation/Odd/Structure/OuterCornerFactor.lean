module

public import SymPlGH.Evaluation.Odd.Structure.OpenedPointReader
public import SymPlGH.Evaluation.Odd.Chains.GamFactor
public import SymPlGH.Evaluation.Odd.Fine.CornerIncl
public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionFull
public import SymPlGH.Evaluation.Odd.Fine.CornerCompress

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of `N` is the corner of `calA` (Lemma 15.16), and the factorization `hΓ`

Lemma 15.16 (`ρ(e_j ⊗ v) = P_j v`; `P_0 = J_L J_L^*` ... `F(P_0)` = the sum
over `r` of `L(z^R_r) R(z^R_r)`. `F(P_0)` is the projection of `N` onto `calA`, so `calA` is the sum of the
`z^R_r N z^R_r`; `A := pNp = p calA`; `W = Np ⊗_A M`).

* `MaskedDoubleHadamardForm.neutralBlock_ref`: the block of the passage of `O_R` through `A_L` at the
  copied point is `P_0 = J_L J_L^*`: `h_R^{-1}` on each left fine class;
* `PointedSlots.readerInv_adj_point`: the reader of the point through the adjoint passage is the
  adjoint of the block at the point;
* `OuterOpening.leftRight_slot`: on the full opening, `(T ⊗ 1)(1 ⊗ B_(p p)^*) = r(T)(T ⊗ 1)` for the
  position `T = L(γ_j(p))` of a point carrying the point flips (Lemma 13.19 at one copy);
* `OuterOpening.corner_projection_letter`: **In bimodule form** (Lemma 15.16):
  `F(J)^* ≫ F(J) ≫ l(z) = l(z) ≫ r(z)` for a natural isometry `J` with `J Jᴴ = B_(p p)^*`;
* `OuterOpening.gam_corner`: the compressed left action of `N` on `M` factors through the corner
  `iA = k ≫ F(J)` and the left action `λ_A = (F(J) ▷ W) ≫ λ` (`MoritaWire.gam_factor`);
* `OuterOpening.fine_mul_adj_eq_block`, `OuterOpening.gam_corner_right`: the same at a support
  pair, with `J = J_L` the scaled class indicator of the left fine classes (`hΓfac`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The block at the copied point of the passage of `O_R` through `A_L` is
`J_L J_L^*`** (Lemma 15.16). -/
theorem neutralBlock_ref (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (y y' : I) :
    passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 0)
      C.referenceClass C.referenceClass y y' =
      (classIndicator (fun x => (C.row x).2) (hadamardClassScale (Fin (Fintype.card I / S.card))) *
        (classIndicator (fun x => (C.row x).2)
          (hadamardClassScale (Fin (Fintype.card I / S.card))))ᴴ) y y' := by
  have e := congrFun (congrFun (F.neutralSourceTransport_in_productChart hadamard)
    (C.row y, C.referenceClass)) (C.referenceClass, C.row y')
  rw [Matrix.submatrix_apply, C.row.symm_apply_apply, C.row.symm_apply_apply] at e
  rw [carrierPowerPassage_zero_eq_neutral]
  change neutralCodePassage _ (y, C.referenceClass) (C.referenceClass, y') = _
  rw [e]
  have hs : hadamardClassScale (Fin (Fintype.card I / S.card)) *
      star (hadamardClassScale (Fin (Fintype.card I / S.card))) =
      ((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  simp only [hadamardClassCodePassage, Matrix.of_apply, Matrix.map_apply, F.anchor, star_one, mul_one,
    Matrix.mul_apply, Matrix.conjTranspose_apply, classIndicator]
  by_cases h : (C.row y).2 = (C.row y').2
  · rw [Finset.sum_eq_single (C.row y).2]
    · simp [h]
      simpa using hs.symm
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [h, ite_false]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases h1 : (C.row y).2 = b
    · subst h1
      simp
      first | exact Or.inr fun h2 => absurd h2.symm h | exact fun h2 => absurd h2.symm h | exact fun h2 => absurd h2 h | simp_all
    · simp [h1]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
open scoped Kronecker

namespace Structure.PointedSlots

end Structure.PointedSlots

private theorem mul_assoc_entry {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}
    {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1) (l a b c : X) :
    ∑ t, m l (t, c) * m t (a, b) = ∑ t, m l (a, t) * m t (b, c) := by
  have h := congrFun (congrFun laws.assoc l) (a, b, c)
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y] (P : F.Carrier Y) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

/-- **At one position, on the full opening** (Lemma 15.16): for a point `x` carrying the point flips,
the position `T = L(γ_j(x))` satisfies `(T ⊗ 1)(1 ⊗ B_(x x)^*) = r(T)(T ⊗ 1)`, with `B_(x x)` the
block of the passage of the code through the carrier at the point. -/
theorem leftRight_slot_at {s : σ} (x₀ : F.X s) (flips : F.PointFlips s x₀)
    (j : Fin (F.slotCount O.sort s)) :
    (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) *
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (passageBlock (P.pass s) x₀ x₀)ᴴ) =
    openedRight O.mul O.res.unitCol (F.compPass P O.sort O.res.ι)
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j))) *
      (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) := by
  have laws := O.laws
  have cu := (O.pass_unitary P).1
  set S := F.slotPointedAt O.res O.full x₀
  set v := F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j)
  have hL : frobeniusLeftAction O.mul v = leftMulM O.mul (S.z j) := by
    ext k' k
    rw [frobeniusLeftAction, mul_insertLeftUnit_apply]
    rfl
  have central : S.Central := by
    intro i k b
    have c := congrFun (congrFun (O.res.compSlotImage_central (F.card_pt_of_full O.sort O.full) flips
      (F.slotAt O.sort s i)) k) b
    rw [mul_insertLeftUnit_apply, mul_insertRightUnit_apply] at c
    exact c
  have key := S.leftMul_rightAct cu ((P.unitary s).2) (Even.Record.slotPointedAt_passes O.res O.full x₀ P)
    central (mul_assoc_entry laws) j
  have hmem : leftMulM O.mul (S.z j) ∈ O.res.refAlg := by
    rw [← hL]; exact (O.position x₀ (F.slotAt O.sort s j)).2
  rw [openedRight_eq_rightActM (O.res.compPass_unitary' P).1 (O.res.compPass_unitary' P).2
    (O.res.compPass_mul' P), leftAction_unit laws v, hL,
    ← kron_comm_rightActM laws hmem _ _]
  change _ = (leftMulM O.mul (S.z j) ⊗ₖ (1 : Matrix Y Y ℂ)) * rightActM O.mul (F.compPass P O.sort O.res.ι)ᴴ (S.z j)
  rw [key, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

include hV hp pass in
/-- **In bimodule form, on the opened carrier** (Lemma 15.16): for a natural isometry `J : D → P` of
carriers with `J Jᴴ = B_(x x)^*` (the block of the passage of the code through `P` at the point),
the opening `F(J)` satisfies `F(J)^* ≫ F(J) ≫ l(z) = l(z) ≫ r(z)` on `F(P)` at the position
`z = γ_j(x)`. -/
theorem corner_projection_letter_at {s : σ} (x₀ : F.X s) (flips : F.PointFlips s x₀)
    (j : Fin (F.slotCount O.sort s)) (i : Fin (O.n + 2)) (hj : F.slotAt O.sort s j = i)
    {Z : Type} [Fintype Z] [DecidableEq Z] {D : F.Carrier Z} {Jm : Matrix Y Z ℂ}
    (hJ : CodeFamily.Carrier.Hom D P Jm)
    (passD : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass D O.sort O.res.ι)
      (V * Vᴴ))
    (hJJ : Jm * Jmᴴ = (passageBlock (P.pass s) x₀ x₀)ᴴ)
    (hz : ∀ b, (⟨cornerHom hV (O.position x₀ i), _, rfl⟩ : cornerAlg hV) * b =
      b * ⟨cornerHom hV (O.position x₀ i), _, rfl⟩) :
    adj (openedIsometry O.res hV hp hJ passD pass) ≫ openedIsometry O.res hV hp hJ passD pass ≫
        unitLeft (centralUnit _ hz) (carrierData O.res P hV hp pass).letter =
      unitLeft (centralUnit _ hz) (carrierData O.res P hV hp pass).letter ≫
        unitRight (centralUnit _ hz) (carrierData O.res P hV hp pass).letter := by
  subst hj
  apply mat_injective
  have e0 : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Jm) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Jm)ᴴ =
      (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (passageBlock (P.pass s) x₀ x₀)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJJ]
  have e1 : (show Matrix (carrierData O.res P hV hp pass).letter.bim.ι
        (carrierData O.res D hV hp passD).letter.bim.ι ℂ from (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Jm) *
      (show Matrix (carrierData O.res P hV hp pass).letter.bim.ι
        (carrierData O.res D hV hp passD).letter.bim.ι ℂ from (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Jm)ᴴ =
      (show Matrix (carrierData O.res P hV hp pass).letter.bim.ι (carrierData O.res P hV hp pass).letter.bim.ι ℂ
        from (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (passageBlock (P.pass s) x₀ x₀)ᴴ) := e0
  simp only [mat_comp, mat_adj, mat_unitLeft, mat_unitRight, Matrix.mul_assoc]
  unfold openedIsometry
  rw [mat_carrierHom]
  refine (congrArg (HMul.hMul _) e1).trans ?_
  have hc := O.position_central flips (F.slotAt O.sort s j) (V * Vᴴ) hp
  exact (carrierData O.res P hV hp pass).left_mul_eq_right_mul (O.position x₀ (F.slotAt O.sort s j)).2
    hc _ (O.leftRight_slot_at P x₀ flips j)

include hV hp pass in
/-- **The compressed left action of `N` factors through the corner** (Lemma 15.16). For
`N = F(P)` the opened COPY algebra, `ι : M → W` an isometry onto the range of `l(z)` on `W` with `N`
acting on `W` by `λ`, and `k : E → F(D)` an isometry onto the range of `l(z)` on `F(D)`, the
compressed left action `Γ(n ⊗ m) = z n m` of `N` on `M` is
`Γ = (iA^* ▷ M) ≫ (k ▷ M) ≫ (F(D) ◁ ι) ≫ λ_A ≫ ι^*` with `iA = k ≫ F(J)` and `λ_A = (F(J) ▷ W) ≫ λ`. -/
theorem gam_corner_at (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    {s : σ} (x₀ : F.X s) (flips : F.PointFlips s x₀) (j : Fin (F.slotCount O.sort s))
    (i : Fin (O.n + 2)) (hj : F.slotAt O.sort s j = i)
    {Z : Type} [Fintype Z] [DecidableEq Z] {D : F.Carrier Z} {Jm : Matrix Y Z ℂ}
    (hJ : CodeFamily.Carrier.Hom D P Jm)
    (passD : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass D O.sort O.res.ι)
      (V * Vᴴ))
    (hJJ : Jm * Jmᴴ = (passageBlock (P.pass s) x₀ x₀)ᴴ)
    (hz : ∀ b, (⟨cornerHom hV (O.position x₀ i), _, rfl⟩ : cornerAlg hV) * b =
      b * ⟨cornerHom hV (O.position x₀ i), _, rfl⟩)
    {W M E : BimCat (cornerRefFrobenius hV)}
    (lam : (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
      (fun _ : Unit => carrierLetterData O.res P hV hp hM hU pass) ())).obj ⊗ W ⟶ W)
    (ι : M ⟶ W) (k : E ⟶ (carrierData O.res D hV hp passD).letter)
    (lamA : (carrierData O.res D hV hp passD).letter ⊗ W ⟶ W)
    (hlam : (openedIsometry O.res hV hp hJ passD pass ▷ W) ≫ lam = lamA)
    (krange : adj k ≫ k = unitLeft (centralUnit _ hz) (carrierData O.res D hV hp passD).letter)
    (iso : ι ≫ adj ι = 𝟙 M) (range : adj ι ≫ ι = unitLeft (centralUnit _ hz) W) :
    MoritaWire.gam (SymPlGH.Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
        (fun _ : Unit => carrierLetterData O.res P hV hp hM hU pass) ())) lam ι =
      (adj (neutralCornerIncl O.res hV hp hJ passD pass k) ▷ M) ≫ (k ▷ M) ≫
        ((carrierData O.res D hV hp passD).letter ◁ ι) ≫ lamA ≫ adj ι :=
  MoritaWire.gam_factor _ lam ι (centralUnit _ hz) (openedIsometry O.res hV hp hJ passD pass) k lamA hlam
    krange iso range (O.corner_projection_letter_at P hV hp pass x₀ flips j i hj hJ passD hJJ hz)

section SupportPair

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

/-- **At a support pair** (Lemma 15.16, Theorem 15.11): the fine inclusion `J_L` (the class indicator of the
left fine classes, scaled by `h_R^{-1/2}`) satisfies `J_L J_Lᴴ = B^*` for the block `B` at the copied
point of the passage of `O_R` through `A_L`. -/
theorem fine_mul_adj_eq_block (hadamard : (core Pr).IsHadamard)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (AL : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (hAL : AL.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core Pr)) charts.right.chargedPassage) 0) :
    classIndicator (fun x => (charts.right.row x).2) (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) *
        (classIndicator (fun x => (charts.right.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))))ᴴ =
      (passageBlock (AL.pass true) charts.right.referenceClass charts.right.referenceClass)ᴴ := by
  have hb : passageBlock (AL.pass true) charts.right.referenceClass charts.right.referenceClass =
      classIndicator (fun x => (charts.right.row x).2) (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))) *
        (classIndicator (fun x => (charts.right.row x).2)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))))ᴴ := by
    rw [hAL]
    ext y y'
    exact MaskedDoubleHadamardForm.neutralBlock_ref charts.rightForm hadamard y y'
  rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]

end SupportPair

end OuterOpening

end SymPlGH.Evaluation.Odd
