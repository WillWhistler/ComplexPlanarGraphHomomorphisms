module

public import SymPlGH.Evaluation.Odd.Fine.OpenedFull
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionTrace
public import SymPlGH.Evaluation.Odd.Structure.OpenedOneLeg
public import SymPlGH.Evaluation.Odd.Structure.FineRestrictLaws
public import SymPlGH.Even.Record.ActionReaderPoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right position is full in `N = F(A_L)` (Lemma 15.16)

Lemma 15.16 (the one-code-leg identity `r (ρ ⊗ I)(I ⊗ r^*) = h_R^(-1) (ε ⊗ I)`: on `e_j ⊗ v` the left side is
the sum over `x` of `v_x P_j(x, x) e_x`, and `P_j(x, x) = |κ_j(r)|^2 = h_R^(-1)`. Opened, the reader
at the copy `j` is `R(z^R_j)`, so
`F(r)(R(z^R_j) ⊗_K I) F(r)^* = h_R^(-1) I`, and `p` is full
in `N` with rank `n / h_R`).

* `copy_oneLeg`: for the COPY product `μ` of a carrier, `μ (ρ ⊗ 1) μ^* = h^{-1} 1` when every diagonal
  entry of `ρ` is `h^{-1}` (the one-code-leg identity of a COPY algebra);
* `OuterOpening.oneLeg_slot`: on a joint old opening, for a COPY carrier `P` and a point `x` carried
  by the point flips whose blocks `B_{x b}` have diagonal `h^{-1}`, the opened algebra satisfies
  `N (r(γ_i(x)) ⊗ 1) N^* = h^{-1} 1` (the right action of the position is `∑_b R_K(γ_i(e_b)) ⊗ B_{x b}^*`
  by the passage identity of the slot images, `PointedSlots.rightAct_point`, and
  `Structure.opened_oneLeg`);
* `MaskedDoubleHadamardForm.neutralBlock_diag`: at a support pair the passage of `O_R` through
  `A_L` (the neutral power of the transported charged passage) has every block with diagonal
  `1 / h_R` (Theorem 15.11: `P'_(y y)(J, I) = |ω_(y y)|^2`);
* `OuterOpening.full_rightPosition`: **`p = z^R_j` is full in `N = F(A_L)` with the constant
  `h' = h_R`**: `h_R • (m^* ≫ (unitRight p N ▷ N) ≫ m) = 𝟙 N` (the field `full` of the one-shore
  data); `OuterOpening.full_position_of` is the same at any copied point whose blocks through `A` have the
  diagonal `h⁻¹` (the mirror shore uses the point of `O_L`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

/-- **The one-code-leg identity of a COPY algebra.** -/
theorem copy_oneLeg {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Matrix Y Y ℂ) {h : ℂ}
    (hd : ∀ y, ρ y y = h⁻¹) :
    (coordinateCopy (C := Y))ᴴ * (ρ ⊗ₖ (1 : Matrix Y Y ℂ)) * (coordinateCopy (C := Y))ᴴᴴ = h⁻¹ • 1 := by
  ext i j
  simp only [conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateCopy,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Prod.mk.injEq]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst hij; simp [hd]
  · rw [show (if i = j then h⁻¹ else (0 : ℂ)) = 0 from by simp [hij]]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro x₁ _
    split_ifs with h1 h2 h3
    · exact absurd (h3.symm.trans h2) hij
    all_goals rfl

private theorem assoc_entry' {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}
    {η : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1) (l a b c : X) :
    ∑ t, m l (t, c) * m t (a, b) = ∑ t, m l (a, t) * m t (b, c) := by
  have h := congrFun (congrFun laws.assoc l) (a, b, c)
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

private theorem rightUnit_entry' {X : Type} [Fintype X] [DecidableEq X] {μ : Matrix X (X × X) ℂ}
    {v : Matrix X Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix μ v 1) (i a : X) :
    ∑ k, μ i (a, k) * v k () = if i = a then 1 else 0 := by
  have h := congrFun (congrFun laws.rightUnit i) a
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at h
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)] at h
  simpa using h

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y] (P : F.Carrier Y) (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

include hM hU in
/-- **The one-leg identity at a position** (Lemma 15.16): for a point `x` carried by the point
flips whose blocks `B_{x b}` through the COPY carrier have every diagonal entry `h^{-1}`, the opened
algebra satisfies `N (r(γ_j(x)) ⊗ 1) N^* = h^{-1} 1`. -/
theorem oneLeg_slot_at {s : σ} (x₀ : F.X s) (flips : F.PointFlips s x₀)
    (j : Fin (F.slotCount O.sort s)) {h : ℂ}
    (hd : ∀ b y, star (passageBlock (P.pass s) x₀ b y y) = h⁻¹) :
    (carrierLetterData O.res P hV hp hM hU pass).N *
        (openedRight O.mul O.res.unitCol (carrierLetterData O.res P hV hp hM hU pass).c
          (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j))) ⊗ₖ
          (1 : Matrix (Fin O.k × (carrierLetterData O.res P hV hp hM hU pass).Y)
            (Fin O.k × (carrierLetterData O.res P hV hp hM hU pass).Y) ℂ)) *
        (carrierLetterData O.res P hV hp hM hU pass).Nᴴ = h⁻¹ • 1 := by
  have laws := O.laws
  have cu := (O.pass_unitary P).1
  have cu' := (O.pass_unitary P).2
  set S := F.slotPointedAt O.res O.full x₀
  rw [openedRight_eq_rightActM (carrierLetterData O.res P hV hp hM hU pass).cu
    (carrierLetterData O.res P hV hp hM hU pass).cu' (carrierLetterData O.res P hV hp hM hU pass).passMul,
    leftAction_unit laws (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j))]
  have decomp := S.rightAct_point cu ((P.unitary s).2)
    (Even.Record.slotPointedAt_passes O.res O.full x₀ P) j
  have central : ∀ i b, ∑ a, O.mul i (a, b) * S.z j a = ∑ a, O.mul i (b, a) * S.z j a := by
    intro i b
    have c := congrFun (congrFun (O.res.compSlotImage_central (F.card_pt_of_full O.sort O.full) flips
      (F.slotAt O.sort s j)) i) b
    rw [mul_insertLeftUnit_apply, mul_insertRightUnit_apply] at c
    exact c
  have sumW : ∑ x, (fun k => S.γ j k x) = fun k => (O.res.ιᴴ *ᵥ F.frameUnit O.sort) k := by
    funext k
    rw [Finset.sum_apply]
    exact S.unit j k
  have mulUnit : ∀ i a, ∑ t, O.mul i (a, t) * (O.res.ιᴴ *ᵥ F.frameUnit O.sort) t =
      if i = a then 1 else 0 := fun i a => by
    have h := rightUnit_entry' laws i a
    exact h
  have oneLegA : ∀ x, (coordinateCopy (C := Y))ᴴ * (S.readerInv (P.pass s)ᴴ x ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (coordinateCopy (C := Y))ᴴᴴ = h⁻¹ • 1 := by
    intro x
    refine copy_oneLeg _ fun y => ?_
    rw [← hd x y]
    rfl
  have e := opened_oneLeg O.mul (fun k => (O.res.ιᴴ *ᵥ F.frameUnit O.sort) k)
    (F.compPass P O.sort O.res.ι)ᴴ (coordinateCopy (C := Y))ᴴ (assoc_entry' laws) mulUnit
    (inverse_productLaw _ _ _ cu cu' (O.pass_mul P)) laws.special
    (by rw [conjTranspose_conjTranspose]; exact cu) (S.z j) central (fun x k => S.γ j k x)
    (fun x => S.readerInv (P.pass s)ᴴ x) decomp sumW h oneLegA
  exact e

end OuterOpening

end SymPlGH.Evaluation.Odd

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **(Theorem 15.11): the blocks of the passage of `O_R` through `A_L` have diagonal `1 / h_R`**: the
neutral power of the transported charged passage has, at every pair of outer classes `J, I` and
every row `y`, the entry `|ω_(y y)(J)|^2 = h_R^{-1}`. -/
theorem neutralBlock_diag (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card I / S.card)) (y : I) :
    passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 0)
      J I₀ y y = ((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ := by
  have e := congrFun (congrFun (F.neutralSourceTransport_in_productChart hadamard) (C.row y, J))
    (I₀, C.row y)
  rw [Matrix.submatrix_apply, C.row.symm_apply_apply] at e
  rw [carrierPowerPassage_zero_eq_neutral]
  change neutralCodePassage _ (y, J) (I₀, y) = _
  rw [e]
  have unit : ∀ l r K', star ((F.rowFactor l).map star r K') * (F.rowFactor l).map star r K' = 1 := by
    intro l r K'
    simp only [Matrix.map_apply, star_star]
    exact Unitary.mul_star_self_of_mem ((F.rowHadamard l).apply_mem r K')
  simp only [hadamardClassCodePassage, Matrix.of_apply, ite_true]
  have u1 := unit (C.row y).2 (C.row y).1 J
  have u2 := unit (C.row y).2 (C.row y).1 I₀
  calc ((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ *
        ((F.rowFactor (C.row y).2).map star (C.row y).1 J *
          star ((F.rowFactor (C.row y).2).map star (C.row y).1 J)) *
        star ((F.rowFactor (C.row y).2).map star (C.row y).1 I₀ *
          star ((F.rowFactor (C.row y).2).map star (C.row y).1 I₀))
      = ((Fintype.card (Fin (Fintype.card I / S.card)) : ℂ))⁻¹ *
          (star ((F.rowFactor (C.row y).2).map star (C.row y).1 J) *
            (F.rowFactor (C.row y).2).map star (C.row y).1 J) *
          star (star ((F.rowFactor (C.row y).2).map star (C.row y).1 I₀) *
            (F.rowFactor (C.row y).2).map star (C.row y).1 I₀) := by ring_nf
    _ = _ := by rw [u1, u2, star_one, mul_one, mul_one]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

/-- The slot of a position recovers the position. -/
theorem slotAt_slotSigma {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ}
    (sort : Fin (n + 2) → σ) (i : Fin (n + 2)) {s : σ} (hi : sort i = s) :
    F.slotAt sort s (Fin.cast (congrArg (Frames.slotCount sort) hi) (slotSigma sort i).2) = i := by
  subst hi
  change (slotSigma sort).symm ⟨sort i, (slotSigma sort i).2⟩ = i
  exact (slotSigma sort).symm_apply_apply i

namespace OuterOpening

/-- **A copied position is full in `N = F(A)`** (Lemma 15.16), at any point `x` carried by the point
flips whose blocks through `A` have the diagonal `h⁻¹`: `h • (m^* ≫ (unitRight z N ▷ N) ≫ m) = 𝟙 N`. -/
theorem full_position_of_at {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {q : ℕ}
    (AL : F.Carrier (Fin q)) (hM : ∀ t, CarrierMagic (AL.pass t)) (hU : ∀ t, CarrierRowUnit (AL.pass t))
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
    (hp : V * Vᴴ ∈ O.res.refAlg)
    (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι) (V * Vᴴ))
    {s : σ} (x₀ : F.X s) (flips : F.PointFlips s x₀)
    {L : Type} (D : L → OpenedLetterData O.res.specialDaggerFrobenius O.res.unitValue_eq_leftTrace hV hp)
    (a : L) (hD : D a = carrierLetterData O.res AL hV hp hM hU pass)
    (i : Fin (O.n + 2)) (hi : O.sort i = s)
    (hz : ∀ b, (⟨cornerHom hV (O.position x₀ i), _, rfl⟩ : cornerAlg hV) * b =
      b * ⟨cornerHom hV (O.position x₀ i), _, rfl⟩)
    {h : ℂ} (hh : h ≠ 0) (hd : ∀ b y, star (passageBlock (AL.pass s) x₀ b y y) = h⁻¹) :
    h • (adj (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).mul ≫
          (unitRight (centralUnit (F := cornerRefFrobenius hV)
              ⟨cornerHom hV (O.position x₀ i), _, rfl⟩ hz)
            (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj ▷
            (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj) ≫
          (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).mul) =
      𝟙 (BalObj.toBimFrobenius (openedFrobeniusAlgebra D a)).obj := by
  set j := Fin.cast (congrArg (F.slotCount O.sort) hi) (slotSigma O.sort i).2
  have hj : F.slotAt O.sort s j = i := slotAt_slotSigma _ O.sort i hi
  refine openedFrobeniusAlgebra_full_of D a _ hz hh (O.position x₀ i).2 rfl ?_
  rw [hD]
  have e := O.oneLeg_slot_at AL hM hU hV hp pass x₀ flips j (h := h) hd
  rw [hj] at e
  exact e

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

end OuterOpening

end SymPlGH.Evaluation.Odd
