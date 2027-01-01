module

public import SymPlGH.Paper.Section15CentreRightInsertion
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita
public import SymPlGH.Paper.Section15StepsBundlesFreeLists
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Actions
public import SymPlGH.Paper.Section15StepsDoubledLiftedChart
public import SymPlGH.Paper.Section15BundlesCentrePairObjects
public import SymPlGH.Paper.Section15StepsLiftsLoopHatComm

/-!
# Lemma 15.17(b), Step 6: the two forms on the centre are one, `tr b = tr b′`

For the lift `Y` of an object of the bundles at a place, the element of the lift enters the loop of the two legs
`Vᵛ` and `V` either from the left, carried past `Vᵛ` by `ψ` and cut at the place (`liftPastDual`), or from the right,
carried back past `V` by `φ^*` and cut at the place (`liftPastLegInv`). Traced over the leg against the matrices `ŵ` of
the letters, acting on `H` from the right in the first case and on `M` from the left in the second, the two give the
same form (`liftJunction_trace_eq`); at the centre this is `tr b = tr b′`.

The proof runs through the vector `Ω = ev^*(𝟙)` of the cap of the leg:

* `capVec_eq_cutH`, `capVec_eq_cutM`: `Ω` is the vector `Ω₀` of the cap before the place, cut on either leg, since the
  concatenation balances the two actions (the place projection acts alike on both sides);
* `capVecPre_sum_M`, `capVecPre_sum_H`: closing `Ω₀` on one leg leaves the unit of the list algebra on the other, by
  the passage of the unit of the list algebra through the leg;
* the two encodings of the lift agree, by the Morita clause (the lift passes the cup of the leg);
* `psi_cut`, `phi_adj_cut`, `phi_adj_balance`: `ψ` and `φ^*` absorb the cuts and the product over `𝒪`;
  `liftPastLegInv_eq`: the lift carried back past `V` is `φ^*` after the insertion of the unit of `𝒪`.

Paper: Lemma 15.17(b), Step 6 (the two forms on the centre are one); (15.cuppass); (10a); part (8b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A matrix whose Gram is a projection `Q` is fixed by `Q` on the right. -/
theorem mul_proj_of_gram {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (T : Matrix m n ℂ) (Q : Matrix n n ℂ)
    (hT : Tᴴ * T = Q) (hQ : Q * Q = Q) (hQh : Qᴴ = Q) : T * Q = T := by
  have h0 : (T * Q - T)ᴴ * (T * Q - T) = 0 := by
    have e1 : Q * Tᴴ * (T * Q) = Q := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, ← Matrix.mul_assoc, hQ, hQ]
    have e2 : Q * Tᴴ * T = Q := by rw [Matrix.mul_assoc, hT, hQ]
    have e3 : Tᴴ * (T * Q) = Q := by rw [← Matrix.mul_assoc, hT, hQ]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1,
      e2, e3, hT]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp h0)

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "Pm" => legMs (q := q) bundleSort pc
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

variable (M) in
/-- **The vector `Ω₀` of the cap of the leg before the place**: `Ω₀((g, c), (m, c′)) = c_{Vᵛ}((c, m), (g, c′))`, the
cup of `Vᵛ V` with the list of `V` carried back past `Vᵛ`. -/
def capVecPre : Gh × Gm → ℂ := fun p =>
  (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort (p.1.2, p.2.1) (p.1.1, (p.2.2.1, ()))

variable (M q) in
/-- **The uncut cap**: `ev₀ = cup^* ε_{Vᵛ,V}`. -/
abbrev legCapPre : Matrix G (Gh × Gm) ℂ :=
  (cupMap (shoreFamily M) (q := q) bundleSort)ᴴ * strConcatTo (shoreKindCharts M) bundleSort [false] [true] [false, true] rfl

theorem legCapPre_adj_mulVec_unit :
    (legCapPre (M := M) (q := q))ᴴ *ᵥ (shoreFamily M).frameUnit bundleSort = capVecPre M := by
  have hM := shoreFamily_mixedLiteral (M := M)
  funext ⟨⟨a, c⟩, ⟨m, c'⟩⟩
  simp only [capVecPre, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, cupMap, insertVec, legCupVec, Matrix.of_apply, strConcatTo,
    frameMul_bundleSort hM, star_sum, star_mul', apply_ite star, star_one, star_zero]
  simp only [star_star, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Equiv.cast_apply,
    cast_eq]
  obtain ⟨c'1, ⟨⟩⟩ := c'
  have hs : ∀ t : strType q [false, true], strAppendEquiv [false] [true] t = ((t.1, ()), t.2) := fun t => rfl
  simp only [hs]
  rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun t _ => by
    split_ifs with h1 h2 h3 <;> first | rfl | exact absurd (h2.trans h3) (Ne.symm hx)) (by simp)]
  rw [Finset.sum_eq_single a (fun x1 _ hx => Finset.sum_eq_zero fun t _ => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (Ne.symm hx)) (by simp)]
  simp only [if_true, eq_self_iff_true]
  refine (Finset.sum_eq_single ((c'1, (c'1, ())) : strType q [false, true]) ?_ (by simp)).trans ?_
  · intro t _ ht
    obtain ⟨t1, t2, ⟨⟩⟩ := t
    split_ifs with h1 h4
    · exfalso; apply ht
      have e2 : t2 = c'1 := congrArg Prod.fst h1
      have e1 : t1 = t2 := h4
      subst e2; subst e1; rfl
    all_goals rfl
  · simp

theorem legCapPre_balance (η : G → ℂ) :
    legCapPre (M := M) (q := q) * (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ
        (1 : Matrix Gm Gm ℂ)) =
      legCapPre (M := M) (q := q) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, strConcatTo_balance]

theorem legCap_eq_pre_cutM (hpc : IsPlace M bundleSort pc) :
    legCap (shoreKindCharts M) bundleSort pc = legCapPre (M := M) (q := q) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  have e : legCap (shoreKindCharts M) bundleSort pc = legCapPre (M := M) (q := q) * (Qh ⊗ₖ Pm) := rfl
  rw [e, show Qh ⊗ₖ Pm = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
    legCapPre_balance, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]

theorem legCap_eq_pre_cutH (hpc : IsPlace M bundleSort pc) :
    legCap (shoreKindCharts M) bundleSort pc = legCapPre (M := M) (q := q) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  obtain ⟨-, hQ, -, -, -⟩ := isPlace_legs hpc
  have e : legCap (shoreKindCharts M) bundleSort pc = legCapPre (M := M) (q := q) * (Qh ⊗ₖ Pm) := rfl
  rw [e, show Qh ⊗ₖ Pm = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
    ← legCapPre_balance, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ]

/-- **`Ω` is `Ω₀` cut on `M`.** -/
theorem capVec_eq_cutM (hpc : IsPlace M bundleSort pc) :
    capVec M bundleSort pc = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ capVecPre M := by
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data (n := 0) hpc
  rw [capVec, legCap_eq_pre_cutM hpc, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
    legCapPre_adj_mulVec_unit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh]

/-- **`Ω` is `Ω₀` cut on `H`.** -/
theorem capVec_eq_cutH (hpc : IsPlace M bundleSort pc) :
    capVec M bundleSort pc = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ capVecPre M := by
  obtain ⟨-, -, -, -, -, -, hQh, -, -⟩ := place_data (n := 0) hpc
  rw [capVec, legCap_eq_pre_cutH hpc, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
    legCapPre_adj_mulVec_unit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]

/-- **Closing `Ω₀` on `H` leaves the unit of the list algebra on `M`**: `Σ_g Ω₀((g, c), m) = δ(c, m₂)`. -/
theorem capVecPre_sum_H (c : strType q [false]) (m : Gm) :
    ∑ g : G, capVecPre M ((g, c), m) = if c.1 = m.2.1 then 1 else 0 := by
  have e := congrFun (congrFun (framePassage_unitIns (F := shoreFamily M) (sort := bundleSort)
    (P := (shoreKindCharts M).strCarrier [false])) (c, m.1)) (m.2.1, ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, unitInsR, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [capVecPre]
  rw [e]
  obtain ⟨c1, ⟨⟩⟩ := c
  by_cases hc : c1 = m.2.1
  · simp [hc]
  · rw [if_neg (fun h' => hc (congrArg Prod.fst h')), if_neg hc]

/-- **Closing `Ω₀` on `M` leaves the unit of the list algebra on `H`**: `Σ_m Ω₀(h, (m, o)) = δ(h₂, o)`. -/
theorem capVecPre_sum_M (h : Gh) (o : strType q [true]) :
    ∑ m : G, capVecPre M (h, (m, o)) = if h.2.1 = o.1 then 1 else 0 := by
  set Pf := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort with hPf
  have hU : Pfᴴ * unitInsR (F := shoreFamily M) bundleSort (strType q [false]) =
      unitIns (F := shoreFamily M) bundleSort (strType q [false]) := by
    rw [← framePassage_unitIns (F := shoreFamily M) (sort := bundleSort) (P := (shoreKindCharts M).strCarrier [false]),
      ← Matrix.mul_assoc, framePassage_adj_mul, Matrix.one_mul]
  have e := congrFun (congrFun hU (h.1, (o.1, ()))) h.2
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Finset.sum_eq_single h.2 (fun y _ hy => Finset.sum_eq_zero fun u _ => by simp [unitInsR, hy]) (by simp)] at e
  simp only [unitInsR, unitIns, Matrix.of_apply, ite_true, mul_one, Matrix.conjTranspose_apply] at e
  have e' := congrArg star e
  rw [star_sum] at e'
  simp only [star_star, apply_ite star, star_one, star_zero, ite_true, mul_one, star_mul'] at e'
  simp only [capVecPre, ← hPf]
  rw [e']
  obtain ⟨h1, ⟨h2, ⟨⟩⟩⟩ := h
  obtain ⟨o1, ⟨⟩⟩ := o
  by_cases hc : h2 = o1
  · subst hc; simp
  · rw [if_neg (fun h' => hc (congrArg Prod.fst h').symm)]
    simp [hc]

variable (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)

/-- **`ψ` absorbs the cut of `H`**: `ψ (1 ⊗ Q_H) = ψ`. -/
theorem psi_cut (hpc : IsPlace M bundleSort pc) :
    Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = Y.Λ.ψ := by
  obtain ⟨-, -, -, -, hQ, -, hQh, -, -⟩ := place_data (n := 0) hpc
  have hQ2 : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hQ, Matrix.one_mul]
  have hQ2h : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ))ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]
  have h1 : Y.Λ.ψᴴ * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.ψᴴ :=
    mul_proj_of_gram _ _ (by rw [Matrix.conjTranspose_conjTranspose, Y.Λ.ψ_range]) hQ2 hQ2h
  have h2 : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ2h] at this
  have hψ : Y.Λ.ψ * (balanceWith bundleSort Y.Λ.bim.r (adjLeft (shoreFamily M) bundleSort) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) = Y.Λ.ψ := by
    rw [← Y.Λ.ψ_source, ← Matrix.mul_assoc, Y.Λ.ψ_range, h2]
  calc Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)
      = Y.Λ.ψ * (balanceWith bundleSort Y.Λ.bim.r (adjLeft (shoreFamily M) bundleSort) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by rw [hψ]
    _ = Y.Λ.ψ * (balanceWith bundleSort Y.Λ.bim.r (adjLeft (shoreFamily M) bundleSort) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ]
    _ = Y.Λ.ψ := hψ

/-- `φ^* φ φ^* = φ^*`. -/
theorem phi_adj_partialIso (hpc : IsPlace M bundleSort pc) : Y.Λ.φᴴ * (Y.Λ.φ * Y.Λ.φᴴ) = Y.Λ.φᴴ := by
  obtain ⟨-, -, -, -, -, hP, -, hPh, -⟩ := place_data (n := 0) hpc
  have hQ2 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
  have hQ2h : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm)ᴴ = (1 : Matrix Xo Xo ℂ) ⊗ₖ Pm := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh]
  have h1 : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = Y.Λ.φ := mul_proj_of_gram _ _ Y.Λ.φ_source hQ2 hQ2h
  have h2 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * Y.Λ.φᴴ = Y.Λ.φᴴ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hQ2h] at this
  rw [← Matrix.mul_assoc, Y.Λ.φ_source, h2]

/-- **`φ^*` absorbs the cut of `M`**: `φ^* (Q_M ⊗ 1) = φ^*`. -/
theorem phi_adj_cut (hpc : IsPlace M bundleSort pc) :
    Y.Λ.φᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = Y.Λ.φᴴ := by
  obtain ⟨-, -, -, -, -, hP, -, hPh, -⟩ := place_data (n := 0) hpc
  set Bal := balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
    Y.Λ.bim.l with hBal
  have hr : Y.Λ.φ * Y.Λ.φᴴ = Balᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    have e := congrArg Matrix.conjTranspose Y.Λ.φ_range
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh] at e
  have h2 : Y.Λ.φᴴ * (Balᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) = Y.Λ.φᴴ := by
    rw [← hr, phi_adj_partialIso Y hpc]
  calc Y.Λ.φᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))
      = Y.Λ.φᴴ * (Balᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by rw [h2]
    _ = Y.Λ.φᴴ * (Balᴴ * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
    _ = Y.Λ.φᴴ := h2

/-- **`φ^*` reads its input on the product over `𝒪`**: `φ^* b = φ^*`. -/
theorem phi_adj_balance (hpc : IsPlace M bundleSort pc) :
    Y.Λ.φᴴ * balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
      Y.Λ.bim.l = Y.Λ.φᴴ := by
  set Bal := balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
    Y.Λ.bim.l with hBal
  have h1 : Y.Λ.φᴴ * ((Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bal) = Y.Λ.φᴴ := by
    rw [← Y.Λ.φ_range, phi_adj_partialIso Y hpc]
  have hidem : Bal * Bal = Bal := balanceWith_idem (isRightActionOf_adjRight _) Y.Λ.bim.isLeftActionOf
  calc Y.Λ.φᴴ * Bal = Y.Λ.φᴴ * ((Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bal) * Bal := by rw [h1]
    _ = Y.Λ.φᴴ * ((Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bal) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hidem]
    _ = Y.Λ.φᴴ := h1

/-- **The lift carried back past `V` and cut at the place is `φ^*` after the insertion of the unit of `𝒪`**:
`φ^* (Σ_h c^{-1}(t ⊗ e_h) ⊗ l(e_h)) = φ^* (𝟙 ⊗ t ⊗ 1)`. -/
theorem liftPastLegInv_eq (hpc : IsPlace M bundleSort pc) :
    liftPastLegInv Y = Y.Λ.φᴴ * (unitIns (F := shoreFamily M) bundleSort (strType q [true]) ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  set Pw := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true]) bundleSort with hPw
  have hpt : ∀ g h : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (bpt g) *
      (Pwᴴ * insHR (strType q [true]) h) = if g = h then Pwᴴ * insHR (strType q [true]) h else 0 := by
    intro g h
    rw [adjRight_eq_conj, ← hPw, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pw,
      framePassage_mul_adj, Matrix.one_mul, ← insHR_proj hM, Matrix.mul_assoc, insHR_gram]
    split_ifs with e
    · subst e; rw [Matrix.mul_one]
    · rw [Matrix.mul_zero, Matrix.mul_zero]
  have key : ∀ h : G, Y.Λ.φᴴ * ((Pwᴴ * insHR (strType q [true]) h) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      Y.Λ.φᴴ * ((Pwᴴ * insHR (strType q [true]) h) ⊗ₖ Y.Λ.bim.l (bpt h)) := by
    intro h
    conv_lhs => rw [← phi_adj_balance Y hpc]
    rw [Matrix.mul_assoc, balanceWith_bundle hM, Matrix.sum_mul]
    congr 1
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hpt]
    rw [Finset.sum_eq_single h (fun g _ hg => by rw [if_neg hg, Matrix.zero_kronecker]) (by simp), if_pos rfl]
  have hsum : ∑ h : G, insHR (strType q [true]) h = unitInsR (F := shoreFamily M) bundleSort (strType q [true]) := by
    ext ⟨y, g⟩ y'
    simp only [insHR, unitInsR, Matrix.sum_apply, Matrix.of_apply, ite_and]
    rw [Finset.sum_eq_single g (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  have hU : Pwᴴ * unitInsR (F := shoreFamily M) bundleSort (strType q [true]) =
      unitIns (F := shoreFamily M) bundleSort (strType q [true]) := by
    rw [← framePassage_unitIns (F := shoreFamily M) (sort := bundleSort) (P := (shoreKindCharts M).strCarrier [true]),
      ← hPw, ← Matrix.mul_assoc, framePassage_adj_mul, Matrix.one_mul]
  unfold liftPastLegInv freeL
  rw [← hPw, Matrix.mul_sum, ← hU, ← hsum, Matrix.mul_sum, ← sum_kron_const, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun h _ => (key h).symm

/-- The lift carried past `Vᵛ`, in entries: `Σ_g ψ(r; μ, (g, o))`. -/
theorem liftPastDual_apply (hpc : IsPlace M bundleSort pc) (r : Gh × Xo) (μ : Y.Λ.L) (o : strType q [false]) :
    liftPastDual Y r (μ, o) = ∑ g : G, Y.Λ.ψ r (μ, (g, o)) := by
  rw [liftPastDual_eq hpc Y, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single μ (fun μ' _ hμ => Finset.sum_eq_zero fun a _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hμ]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, onesInsH_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The lift carried back past `V`, in entries: `Σ_g φ^*(r; (g, o), μ)`. -/
theorem liftPastLegInv_apply (hpc : IsPlace M bundleSort pc) (r : Xo × Gm) (o : strType q [true]) (μ : Y.Λ.L) :
    liftPastLegInv Y r (o, μ) = ∑ g : G, Y.Λ.φᴴ r ((g, o), μ) := by
  rw [liftPastLegInv_eq Y hpc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single o (fun o' _ ho => Finset.sum_eq_zero fun l _ => by
    simp [Matrix.kroneckerMap_apply, unitIns, ho]) (by simp)]
  rw [Finset.sum_eq_single μ (fun l _ hl => by
    simp [Matrix.kroneckerMap_apply, unitIns, Matrix.one_apply, hl]) (by simp)]
  simp [Matrix.kroneckerMap_apply, unitIns]

theorem cutLeft_mulVec_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (Q : Matrix A A ℂ)
    (v : A × B → ℂ) (a : A) (b : B) :
    ((Q ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ v) (a, b) = ∑ a', Q a a' * v (a', b) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
    (by simp)]
  simp [Matrix.kroneckerMap_apply]

theorem cutRight_mulVec_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (Q : Matrix B B ℂ)
    (v : A × B → ℂ) (a : A) (b : B) :
    (((1 : Matrix A A ℂ) ⊗ₖ Q) *ᵥ v) (a, b) = ∑ b', Q b b' * v (a, b') := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun a' _ ha => Finset.sum_eq_zero fun b' _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha]) (by simp)]
  simp [Matrix.kroneckerMap_apply]

/-- The second encoding through the uncut cap: `B((a, (x, m)), μ) = Σ_h ψ((a, x); μ, h) Ω₀(h, m)`. -/
theorem liftEncodingR_apply_pre (hpc : IsPlace M bundleSort pc) (a : Gh) (x : Xo) (m : Gm) (μ : Y.Λ.L) :
    liftEncodingR Y (a, (x, m)) μ = ∑ h : Gh, Y.Λ.ψ (a, x) (μ, h) * capVecPre M (h, m) := by
  have hc : ∀ h'' : Gh, ∑ h : Gh, Y.Λ.ψ (a, x) (μ, h) * Qh h h'' = Y.Λ.ψ (a, x) (μ, h'') := by
    intro h''
    have e := congrFun (congrFun (psi_cut Y hpc) (a, x)) (μ, h'')
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [← e, Finset.sum_eq_single μ (fun μ' _ hμ => Finset.sum_eq_zero fun h _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hμ]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  simp only [liftEncodingR, Matrix.of_apply]
  obtain ⟨m1, m2⟩ := m
  simp only [capVec_eq_cutH hpc, cutLeft_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h'' _ => ?_
  rw [← hc h'', Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The first encoding through the uncut cap: `A((a, (x, m)), μ) = Σ_m′ Ω₀(a, m′) φ^*((x, m); m′, μ)`. -/
theorem liftEncoding_apply_pre (hpc : IsPlace M bundleSort pc) (a : Gh) (x : Xo) (m : Gm) (μ : Y.Λ.L) :
    liftEncoding Y (a, (x, m)) μ = ∑ m'' : Gm, capVecPre M (a, m'') * Y.Λ.φᴴ (x, m) (m'', μ) := by
  have hc : ∀ m'' : Gm, ∑ m' : Gm, Y.Λ.φᴴ (x, m) (m', μ) * Pm m' m'' = Y.Λ.φᴴ (x, m) (m'', μ) := by
    intro m''
    have e := congrFun (congrFun (phi_adj_cut Y hpc) (x, m)) (m'', μ)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [← e]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single μ (fun l _ hl => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hl]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  simp only [liftEncoding, Matrix.of_apply]
  obtain ⟨a1, a2⟩ := a
  simp only [capVec_eq_cutM hpc, cutRight_mulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m'' _ => ?_
  rw [← hc m'', Finset.mul_sum]
  exact Finset.sum_congr rfl fun m' _ => by ring

/-- **The lift at the junction, summed over the lists, is one map from either side** (Lemma 15.17(b), Step 6; (10a)):
`Σ_g ψ̃((g, c), x; μ, o) = Σ_g φ̃(x, (g, o); c, μ)`, the coordinate `c` of `H` read as the coordinate of `V` entering
`φ^*` and the coordinate `o` of `Vᵛ` as the coordinate of `M`, by the cap of the leg. -/
theorem liftJunction_sum_eq (hpc : IsPlace M bundleSort pc) (x : Xo) (μ : Y.Λ.L) (c o : Fin q) :
    ∑ g : G, liftPastDual Y ((g, (c, ())), x) (μ, (o, ())) =
      ∑ g : G, liftPastLegInv Y (x, (g, (o, ()))) ((c, ()), μ) := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data (n := 0) hpc
  have hAB : liftEncodingR Y = liftEncoding Y := liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita
  have stepB : ∀ (a : Gh) (x : Xo) (μ : Y.Λ.L) (o : Fin q),
      ∑ g' : G, Y.Λ.ψ (a, x) (μ, (g', (o, ()))) = ∑ m1 : G, liftEncoding Y (a, (x, (m1, (o, ())))) μ := by
    intro a x μ o
    simp only [← hAB, liftEncodingR_apply_pre Y hpc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, capVecPre_sum_M]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [sum_strType_one]
    simp
  -- the right entry, closed on `H`, is the lift carried back past `V`
  have stepA : ∀ (c : Fin q) (x : Xo) (m : Gm) (μ : Y.Λ.L),
      ∑ g : G, liftEncoding Y ((g, (c, ())), (x, m)) μ = ∑ g'' : G, Y.Λ.φᴴ (x, m) ((g'', (c, ())), μ) := by
    intro c x m μ
    simp only [liftEncoding_apply_pre Y hpc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, capVecPre_sum_H]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g'' _ => ?_
    rw [sum_strType_one]
    simp
  simp only [liftPastDual_apply Y hpc, liftPastLegInv_apply Y hpc, stepB]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m1 _ => stepA c x (m1, (o, ())) μ

/-- **The two forms of the junction are one** (Lemma 15.17(b), Step 6; (10a)): for the lift `Y` of an object of the
bundles at a place, the trace over the leg of the lift entering from the left (carried past `Vᵛ` by `ψ`, the letters
acting on `H` from the right) is the trace over the leg of the lift entering from the right (carried back past `V` by
`φ^*`, the letters acting on `M` from the left), for every reading `B` of the letters and every family `ŵ`. -/
theorem liftJunction_trace_eq (hpc : IsPlace M bundleSort pc) {W : Type} [Fintype W] [DecidableEq W]
    (B : Matrix W Xo ℂ) (h : W → Matrix (Fin q) (Fin q) ℂ) :
    legTrace (liftPastDual Y) B h = legTraceR (liftPastLegInv Y) B h := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, -, -, -, -, -, hPh, -⟩ := place_data (n := 0) hpc
  have hAB : liftEncodingR Y = liftEncoding Y := liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita
  -- the left entry, closed on `M`, is the lift carried past `Vᵛ`
  have stepB : ∀ (a : Gh) (x : Xo) (μ : Y.Λ.L) (o : Fin q),
      ∑ g' : G, Y.Λ.ψ (a, x) (μ, (g', (o, ()))) = ∑ m1 : G, liftEncoding Y (a, (x, (m1, (o, ())))) μ := by
    intro a x μ o
    simp only [← hAB, liftEncodingR_apply_pre Y hpc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, capVecPre_sum_M]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [sum_strType_one]
    simp
  -- the right entry, closed on `H`, is the lift carried back past `V`
  have stepA : ∀ (c : Fin q) (x : Xo) (m : Gm) (μ : Y.Λ.L),
      ∑ g : G, liftEncoding Y ((g, (c, ())), (x, m)) μ = ∑ g'' : G, Y.Λ.φᴴ (x, m) ((g'', (c, ())), μ) := by
    intro c x m μ
    simp only [liftEncoding_apply_pre Y hpc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, capVecPre_sum_H]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g'' _ => ?_
    rw [sum_strType_one]
    simp
  funext μ
  unfold legTrace legTraceR
  simp only [liftPastDual_apply Y hpc, liftPastLegInv_apply Y hpc, stepB]
  -- move the list of `H` inside and close it
  have e1 : ∀ o : Fin q, (∑ g : G, ∑ c : Fin q, ∑ ζ : Xo,
      (∑ m1 : G, liftEncoding Y ((g, (c, ())), (ζ, (m1, (o, ())))) μ) * ∑ w, B w ζ * h w c o) =
      ∑ c : Fin q, ∑ ζ : Xo, ∑ m1 : G, (∑ g'' : G, Y.Λ.φᴴ (ζ, (m1, (o, ()))) ((g'', (c, ())), μ)) *
        ∑ w, B w ζ * h w c o := by
    intro o
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [← Finset.sum_mul, stepA]
    simp only [Finset.sum_mul]
  simp only [e1]
  -- the two sums are the same up to the order of summation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_three_last_first]

/-- **The lift at the junction, cut at the place, leaves the leg `V` alone** (Lemma 15.17(b), Step 6; (10a)): for an
object with cut passages `c_T` through the strings `T^c`, unitary on `T^c` and passing the junctions at the place, whose
padded passages are those of the lift, at a lift on which the two actions of the place agree, with the corner map
`v = l(p) w` of (L3): `φ^* R_V (v ⊗ Q_V) = 1 ⊗ Q_V`, `Q_V` the cut of `𝒪 ⊗ V` returning to the place. -/
theorem junction_place_cut (hpc : IsPlace M bundleSort pc)
    (cp : ∀ T : List Bool, Matrix ((G × strType q T) × Xo) (Xo × (G × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hunit' : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T)
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.Λ.φᴴ * (Y.R [true] * ((Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) ⊗ₖ
        returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
  obtain ⟨-, -, -, hpp, -, -, -, -, -⟩ := place_data (n := 0) hpc
  have hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : cX [] = cp (padded []) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [hcut]; exact hunit [true]
  set v := Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) with hvdef
  have hv : Y.Λ.bim.l pc * v = v := by
    rw [hvdef, ← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  have hphi := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hphi
  have hpsi := psi_corner hpc Y cp hj hpad hC c₀ hc hgram
  have hR := cut_passage_rule hpc Y cp hcut hunit hpadT hJ hlr v hv hphi hpsi [true]
  have hφv := phi_adjoint_placeVec hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hφv
  rw [hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, phi_adj_balance Y hpc, hφv, hunit']

/-- **The lift at the junction, cut at the place, leaves the leg `Vᵛ` alone** (Lemma 15.17(b), Step 6; (10a)), the
side of `Vᵛ`: with the corner map `v = l(p) w` of (L3), `ψ R_{Vᵛ}^* ((1 ⊗ v)(Q_{Vᵛ} ⊗ 1)) = Q_{Vᵛ} ⊗ 1`, `Q_{Vᵛ}` the
cut of `𝒪 ⊗ Vᵛ` returning to the place. -/
theorem junction_place_cut_dual (hpc : IsPlace M bundleSort pc)
    (cp : ∀ T : List Bool, Matrix ((G × strType q T) × Xo) (Xo × (G × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hunit' : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T)
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.Λ.ψ * ((Y.R [false])ᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) *
        (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ)))) =
      returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨-, -, -, hpp, hQ, -, hQh, -, -⟩ := place_data (n := 0) hpc
  obtain ⟨hWW, -, -, -⟩ := returning_place_facts hpc [false]
  have hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : cX [] = cp (padded []) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [hcut]; exact hunit [true]
  set v := Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) with hvdef
  have hv : Y.Λ.bim.l pc * v = v := by
    rw [hvdef, ← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  have hphi := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hphi
  have hpsi := psi_corner hpc Y cp hj hpad hC c₀ hc hgram
  have hR := cut_passage_rule hpc Y cp hcut hunit hpadT hJ hlr v hv hphi hpsi [false]
  set R := Y.R [false] with hRdef
  obtain ⟨hRR, hRR', -, -, -⟩ := Y.isPass [false]
  -- `R^* b = R^*`
  have hRb : Rᴴ * (R * Rᴴ) = Rᴴ := by
    refine mul_proj_of_gram Rᴴ (R * Rᴴ) (by rw [Matrix.conjTranspose_conjTranspose]) ?_ ?_
    · rw [hRR']
      exact balanceWith_idem (isRightActionOf_adjRight _) Y.Λ.bim.isLeftActionOf
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set Br := balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) with hBr
  -- `ψ b_r = ψ`
  have hcomm : Br * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * Br := by
    rw [hBr, balanceWith_bundle hM, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      adjLeft_adjRight_comm]
  have hψ1 : Y.Λ.ψ * (Br * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) = Y.Λ.ψ := by
    have h := psi_cut Y hpc
    rw [← Y.Λ.ψ_source, ← Matrix.mul_assoc]
    have hQ2h : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ))ᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]
    have hQ2 : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
      rw [← Matrix.mul_kronecker_mul, hQ, Matrix.one_mul]
    have h1 : Y.Λ.ψᴴ * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.ψᴴ :=
      mul_proj_of_gram _ _ (by rw [Matrix.conjTranspose_conjTranspose, Y.Λ.ψ_range]) hQ2 hQ2h
    have h2 : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
      have := congrArg Matrix.conjTranspose h1
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ2h] at this
    rw [Y.Λ.ψ_range, h2]
  have hidem : Br * Br = Br := balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort))
  have hψB : Y.Λ.ψ * Br = Y.Λ.ψ := by
    calc Y.Λ.ψ * Br = Y.Λ.ψ * (Br * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) * Br := by rw [hψ1]
      _ = Y.Λ.ψ * (Br * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * Br)) := by simp only [Matrix.mul_assoc]
      _ = Y.Λ.ψ * (Br * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh)) := by
          rw [← hcomm, ← Matrix.mul_assoc Br Br, hidem]
      _ = Y.Λ.ψ := hψ1
  -- the computation
  have hvQ : v ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false] =
      (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false]) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have key : Y.Λ.ψ * (Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false])) =
      (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false] := by
    have e1 : Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false]) =
        Rᴴ * (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false]) := by
      rw [← hRR', show Rᴴ * (R * Rᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false]) =
          Rᴴ * (R * Rᴴ) * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false]) by simp only [Matrix.mul_assoc], hRb]
    rw [e1, ← hR, ← Matrix.mul_assoc Rᴴ, hRR, ← Matrix.mul_assoc, hψB, hvQ, ← Matrix.mul_assoc, hpsi]
  calc Y.Λ.ψ * (Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) *
          (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ))))
      = Y.Λ.ψ * (Rᴴ * (((1 : Matrix Gh Gh ℂ) ⊗ₖ v) * cp [false])) * (cp [false])ᴴ := by
        rw [← hunit [false]]; simp only [Matrix.mul_assoc]
    _ = returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
        rw [key, Matrix.mul_assoc, hunit [false], ← Matrix.mul_kronecker_mul, hWW, Matrix.one_mul]

end Lift

section AtPlace

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}

include lxfer in
/-- **The lift of an object of grade zero at the junction, cut at the place, leaves both legs alone** (Lemma 15.17(b),
Step 6; (10a); (L3)), at the passages of Lemma 15.39: there is a corner map `v` with `l(p) v = v`, whose
identification `W = placeIso v` is `p 𝒩 ⊗ X = p X^♮`, such that `φ^* R_V (v ⊗ Q_V) = 1 ⊗ Q_V` and
`ψ R_{Vᵛ}^* ((1 ⊗ v)(Q_{Vᵛ} ⊗ 1)) = Q_{Vᵛ} ⊗ 1`. -/
theorem junction_place_cut_lifted (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) :
    ∃ v : Matrix Y.Λ.L X.Xo ℂ, Y.Λ.bim.l pc * v = v ∧
      (placeIso Y v)ᴴ * placeIso Y v = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) ∧
      placeIso Y v * (placeIso Y v)ᴴ = Y.Λ.bim.l pc ∧
      Y.Λ.φᴴ * (Y.R [true] * (v ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
        (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] ∧
      Y.Λ.ψ * ((Y.R [false])ᴴ * (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) ℂ) ⊗ₖ v) *
          (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)))) =
        returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
  obtain ⟨c₀, hc, hgram, hpp, -, -, -, -, -⟩ := place_data (n := 0) hpc
  have hk : ∀ T, CutKeeps d X.word X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q T) × X.Xo)
      (X.Xo × ((shoreFamily M).Tup bundleSort × strType q T)) ℂ :=
    fun T => cutComp d X.word X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) with hcp
  have hcut : ∀ T, cp T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = cp T := by
    intro T
    simp only [hcp, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
    fun T => cutComp_unitary_at X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, X.pass T = cp (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc)
      X.iso T T' (hk T)
  have hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc :=
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y).2.2.1
  have hj : cp (padded []) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : X.pass [] = cp (padded []) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ *
      (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  obtain ⟨h1, h2, -, -⟩ := placeIso_corner hpc Y cp hj hpad hC hC' c₀ hc hgram hlr
  refine ⟨Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]), ?_, h1, h2,
    junction_place_cut Y hpc cp hcut (fun T => (hU T).2) (fun T => (hU T).1) hpadT hJ hlr c₀ hc hgram,
    junction_place_cut_dual Y hpc cp hcut (fun T => (hU T).2) (fun T => (hU T).1) hpadT hJ hlr c₀ hc hgram⟩
  rw [← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]

include lxfer in
/-- **The junction cut at the place, at the lift of a bundle** (Lemma 15.17(b), Step 6; (10a)):
`junction_place_cut_lifted` at the lift `B.base` of a bundle, for instance that of the pairs of loops
`pairLoopsBundle … true` (the lift of `J`). -/
theorem junction_place_cut_bundle (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    ∃ v : Matrix B.base.Λ.L B.X.Xo ℂ, B.base.Λ.bim.l pc * v = v ∧
      (placeIso B.base v)ᴴ * placeIso B.base v = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ) ∧
      placeIso B.base v * (placeIso B.base v)ᴴ = B.base.Λ.bim.l pc ∧
      B.base.Λ.φᴴ * (B.base.R [true] * (v ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
        (1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] ∧
      B.base.Λ.ψ * ((B.base.R [false])ᴴ * (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) ℂ) ⊗ₖ v) *
          (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)))) =
        returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ) :=
  junction_place_cut_lifted M lxfer xfer roots conj keep positive d hpc B.base

include lxfer xfer roots conj keep positive in
/-- **The passages of a lift commute with the cut of a string returning to the place** ((L4)): for every string `T` of
legs, `R_T (1 ⊗ Q_T) = (Q_T ⊗ 1) R_T`, `Q_T = l(p) r(p)` on `𝒪 ⊗ T`. -/
theorem liftPass_returning_comm (hpc : IsPlace M bundleSort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) bundleSort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d bundleSort pc FP} (Y : Lifted X) (T : List Bool) :
    Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) =
      (returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := by
  obtain ⟨-, -, hcent⟩ := isPlace_facts hpc
  exact rule_L4_shore lxfer xfer roots conj keep positive hpc Y T _
    (kindList_returning_realisable M xfer roots conj keep bundleSort positive hpc T) (returning_idem_of hpc T)
    (fun η => returning_comm (shoreKindCharts M) bundleSort pc T hcent η)

include lxfer in
/-- **The passages of a bundle's lift through `V` and `Vᵛ` commute with the cuts returning to the place** ((L4)), at
the lift `B.base` of a bundle, for instance that of the pairs of loops `pairLoopsBundle … true`. -/
theorem bundle_liftPass_returning_comm (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    B.base.R [true] * ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]) =
        (returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix B.base.Λ.L B.base.Λ.L ℂ)) * B.base.R [true] ∧
      B.base.R [false] * ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false]) =
        (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.base.Λ.L B.base.Λ.L ℂ)) *
          B.base.R [false] :=
  ⟨liftPass_returning_comm M lxfer xfer roots conj keep positive d hpc B.base [true],
    liftPass_returning_comm M lxfer xfer roots conj keep positive d hpc B.base [false]⟩

end AtPlace

section RefFirst

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {d : FineCodeData M.X S.charts.right S.charts.left}

/-- **The blocks of the passage of the coarse classes through `V` out of the distinguished classes, with the
distinguished class first, are class projections**, which commute with the coordinates of the doubled wire and are
self-adjoint. -/
theorem loopHat_comm_L1_refFirst (b : Bool) (w : stringWire d (loopWord b)) (s : Bool) (x : (shoreFamily M).X s)
    (hx : (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass))
    (x' : (shoreFamily M).X s) :
    loopHat d b w * passageBlock (M.L1.pass s) x x' = passageBlock (M.L1.pass s) x x' * loopHat d b w ∧
      (passageBlock (M.L1.pass s) x x')ᴴ = passageBlock (M.L1.pass s) x x' := by
  have hC := (pair.classRefinement M.hadamard S.charts).2.2.1
  have hD := (pair.classRefinement M.hadamard S.charts).2.2.2.1
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · obtain rfl := eq_of_heq hx
    obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite S.charts
    obtain ⟨σ, hσ⟩ := S.charts.left.exists_perm_passageBlock_ref_out S.charts.leftForm M.hadamard.transpose
      (fun k _ _ h => entL.pointBlock_offDiag k h)
    have e : passageBlock (M.L1.pass false) S.charts.left.referenceClass x' =
        fineLeftOuter S.charts.right S.charts.left (σ x') := by
      rw [M.L1_leftBlock, hσ x', Matrix.diagonal_transpose]
      ext a c
      rw [fineLeftOuter_apply hC, Matrix.diagonal_apply]
      by_cases h : a = c
      · subst h; simp
      · simp [h]
    rw [e]
    exact ⟨loopHat_comm_leftOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w (σ x'),
      fineLeftOuter_conjTranspose S.charts.right S.charts.left hC (σ x')⟩
  · obtain rfl := eq_of_heq hx
    have e : passageBlock (M.L1.pass true) S.charts.right.referenceClass x' =
        fineRightOuter S.charts.right S.charts.left x' := by
      erw [M.L1_rightBlock]
      rw [S.charts.right.passageBlock_chargedPassage_ref_into S.charts.rightForm M.hadamard x',
        OddSupportPair.ShoreMatrices.transport_classDiag_eq_fineRightOuter (charts := S.charts) hD]
    rw [e]
    exact ⟨loopHat_comm_rightOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w x',
      fineRightOuter_conjTranspose S.charts.right S.charts.left x'⟩

end RefFirst

section CutRight

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

/-- **The lift carried back past `V`, cut at the place on `V`**: `(1 ⊗ Q_V) φ̃`, `Q_V = l(p) r(p)` the cut of
`𝒪 ⊗ V` returning to the place. -/
def liftPastLegInvCut (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Matrix (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true])) (strType q [true] × Y.Λ.L) ℂ :=
  ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]) * liftPastLegInv Y

/-- **The action of the lift entering from the right, cut at the place on `V`**: `liftPairActRight` with the cut
`liftPastLegInvCut`. -/
def liftPairActRightCut (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Fin q × Fin q) ((Fin q × Fin q) × Y.Λ.L) ℂ :=
  Matrix.of fun o p => ∑ g, ∑ c : Fin q, ∑ x, liftPastLegInvCut Y (x, (g, (c, ()))) ((p.1.2, ()), p.2) *
    a x o (p.1.1, c)

/-- **The trace over `Vᵛ` of the right action, cut at the place on `V`**: as `trace_liftPairActRight`. -/
theorem trace_liftPairActRightCut (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (l : Y.Λ.L) :
    ∑ o, liftPairActRightCut Y (pairHatAct d true ι) o (o, l) =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
        legTraceR (liftPastLegInvCut Y) ((pairRightIns d true)ᴴ * ι) (loopHat d true) l := by
  have hν : ∀ w : stringWire d (loopWord true), ∑ o, loopHat d true w o o =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) := fun w =>
    trace_fineCornerOf_mul d false w.1 w.2.1
  have hB : ∀ (x : Xo) (o c : Fin q), ∑ w, ((pairRightIns d true)ᴴ * ι) w x * loopHat d true w o c =
      ∑ z, ι z x * loopHat d true (pairSplit d true z).2 o c := by
    intro x o c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairRightIns, Matrix.of_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold legTraceR
  simp only [hB]
  simp only [liftPairActRightCut, pairHatAct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hν (pairSplit d true z).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

end CutRight

section CutRightBundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- The cut on `V` commutes with a map of the objects: `(K ⊗ 1)(1 ⊗ Q_V) φ̃_J = (1 ⊗ Q_V) φ̃_Z (1 ⊗ g̲^*)`. -/
theorem liftPastLegInvCut_insLiftAdjRight :
    (insAdjRight M xfer roots conj keep positive d hpc ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true])
          ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) *
        liftPastLegInvCut (pairLoopsBundle M xfer roots conj keep positive d hpc true).base =
      liftPastLegInvCut (centreWithProduct M xfer roots conj keep positive d hpc).B.base *
        ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ insLiftAdjRight M xfer roots conj keep positive d hpc) := by
  unfold liftPastLegInvCut
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    show insAdjRight M xfer roots conj keep positive d hpc ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] =
      ((1 : Matrix _ _ ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]) *
        (insAdjRight M xfer roots conj keep positive d hpc ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true])
            ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, liftPastLegInv_insLiftAdjRight, Matrix.mul_assoc]

/-- **The trace over `V` of the lift of `J` entering from the right, cut at the place**: as `legTraceR_pairRightIns`,
with the cut `Q_V` on both sides. -/
theorem legTraceR_pairRightIns_cut (l : (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L) :
    legTraceR (liftPastLegInvCut (pairLoopsBundle M xfer roots conj keep positive d hpc true).base)
        ((pairRightIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc) (loopHat d true) l =
      ∑ μ, (centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
          legTraceR (liftPastLegInvCut (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
            (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ *
        insLiftAdjRight M xfer roots conj keep positive d hpc μ l := by
  rw [pairRightIns_adj_incl, legTraceR_mul_right, Matrix.smul_kronecker, Matrix.smul_mul, legTraceR_smul,
    liftPastLegInvCut_insLiftAdjRight, legTraceR_mul_kron, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- **The trace over `Vᵛ` of the right action of `J`, cut at the place on `V`** (Lemma 15.17(b), Step 6):
`Σ_o υ′_c(o; o, λ) = ν (t/s)⁻¹ Σ_μ tr b′_c(μ) g̲^*(μ, λ)`, with the cut `Q_V` on both lifts. -/
theorem trace_slice_rightAct_cut (l : (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L) :
    ∑ o, liftPairActRightCut (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
        (pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl) o (o, l) =
      ∑ μ, ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
          ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
            legTraceR (liftPastLegInvCut (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
              (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ) *
        insLiftAdjRight M xfer roots conj keep positive d hpc μ l := by
  rw [trace_liftPairActRightCut]
  erw [legTraceR_pairRightIns_cut]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

end CutRightBundles

end SymPlGH.Paper.Section15Steps
