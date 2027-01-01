module

public import SymPlGH.Paper.Section14StepsPermutedCriterion
public import SymPlGH.Paper.Section14StepsPermutedClauses
public import SymPlGH.Paper.Section14StepsNumberedPieces
public import SymPlGH.Paper.Section14StepsDualCarrier
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Evaluation.Odd.Fine.SlotSwapSector

/-!
# Numbered parts and their duals for a wire passed with a permutation (Step P, Lemmas 14.32, 14.33)

For a family of label wires that passes a wire `Y` with a permutation `π` (`PermPasses`, Step P), the
passage `P_{NY}` of the list wire through `Y` (`PermPasses.Pn`):

* `listPass_ract_eq_rho`: the right action through any passage of the list wire of the family is
  `w ↦ P^{-1}(1 ⊗ rm_w)P`;
* `perm_numberedParts_matching` (**Lemma 14.32 for a wire passed with a permutation**): for a decomposition
  carried as in (ii)(f) of Step P, the numbered parts are an orthogonal resolution, each single, each
  with a matching;
* `tau_inv`, `dualPasses_Pn` (**the passage of the list wire through the dual is the mate**): for the
  dual of `Y`, passed with `π⁻¹`, `P_{NY^∨}(j, h)(t, i) = conj P_{NY}(j, t)(h, i)`;
* `perm_dual_matching`, `perm_dual_numberedParts` (**Lemma 14.33, the duals**): the dual of a single
  numbered part has the inverse matching.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedParts

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsDualParts
open SymPlGH.Paper.StepsDualCarrier SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermutedCriterion
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-! ### The right action through a passage of the list wire -/

/-- **The right action through a passage of the list wire of the family** is `w ↦ P^{-1}(1 ⊗ rm_w)P`. -/
theorem listPass_ract_eq_rho {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {Wn : NumWires (famAlg R) ι X J}
    {τ : ι → ι} {eX : ∀ i, X i ≃ X (τ i)} {eJ : ∀ i, J i → J (τ i)} {Y : Type} [Fintype Y] [DecidableEq Y]
    (L : ListPass (famAlg R) Wn τ eX eJ Y) (w : Fin k → ℂ) :
    (famAlg R).ract L.Pn w = rhoPass (famAlg R) L.Pn w := by
  have iso : L.Pnᴴ * L.Pn = 1 := by simpa [famAlg] using L.iso
  have coiso : L.Pn * L.Pnᴴ = 1 := by simpa [famAlg] using L.coiso
  let P : RefPassage (Fin k) Y ℂ := ⟨L.Pn, L.Pnᴴ, coiso, iso⟩
  have e := passRightAct_eq_numbered (famRegAlg R) (famRegAlg_assoc R) (famRegAlg_mul_unit R) P
    (passLeft_of_passMul (famRegAlg R) P fun y' v x y y'' => L.mul y' v x y'' y) L.unit w
  exact e.symm

/-! ### Numbered parts for a wire passed with a permutation -/

section Pieces

variable {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

include full in
/-- **Lemma 14.32 for a wire passed with a permutation**: let `L_s` decompose `Y` by `θ`, with
projections `Q_a` of rank at most one, the numbered parts commuting with both actions, and let the
decomposition be carried as in (ii)(f) of Step P: `θ = θ' f_s` with `θ'` decomposing by projections
`Q'_b` of rank at most one that pass as the labels of `L_{π(s)}`; and let `dim Y = dim L_s`. Then the
numbered parts are an orthogonal resolution of `N ⊗ Y`, one for each number, each single, and each
matches the simple summands of `N` on its left bijectively with those on its right. -/
theorem perm_numberedParts_matching (W : Wedderburn (famAlg R)) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (hΘ : ∀ j, (famAlg R).Commutes (K.Pn sort R full eX) (K.Pn sort R full eX) ((famWires R full).Theta θ j))
    (pii : Matrix (F.X (π s) × F.X (π s)) (F.X (π s) × F.X (π s)) ℂ)
    (hfix : pii * SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) =
      SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)))
    (θ' : Matrix Y (Y × F.X (π s)) ℂ)
    (passes' : ∀ b a, passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ * θ' =
      θ' * ∑ h, passageBlock K.fpass ⟨π s, h⟩ ⟨s, a⟩ ⊗ₖ passageBlock pii b h)
    (herm' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).IsHermitian)
    (idem' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)) * (Matrix.of fun y y' => θ' y (y', b)) =
      Matrix.of fun y y' => θ' y (y', b))
    (sum' : ∑ b, (Matrix.of fun y y' => θ' y (y', b)) = 1)
    (rank' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).rank ≤ 1)
    (hθ : θ = θ' * permFMat (K.permPass sort R full eX) s)
    (hcard : Fintype.card Y = Fintype.card (F.X s)) :
    ((∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
      (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
      (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
        if j = j' then (famWires R full).Theta θ j else 0) ∧
      ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ j, IsSingle (famAlg R) W (K.Pn sort R full eX)
      (LinearMap.range ((famWires R full).Theta θ j).mulVecLin)) ∧
    ∀ j, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult (famAlg R) W (K.Pn sort R full eX)
        (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) b c = if c = lam b then 1 else 0 := by
  set L := K.permPass sort R full eX
  have parts := (famWires R full).Theta_parts θ herm idem sum
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract L.Pn w = rhoPass (famAlg R) L.Pn w :=
    fun w _ => listPass_ract_eq_rho R L w
  have Θidem : ∀ j, (famWires R full).Theta θ j * (famWires R full).Theta θ j = (famWires R full).Theta θ j :=
    fun j => by rw [parts.2.2.1 j j]; simp
  have single : ∀ j, IsSingle (famAlg R) W L.Pn (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) := by
    intro j
    have right := permPass_criterion K sort R full eX s θ hΘ pii hfix θ' passes' herm' idem' sum' hθ j
    exact single_of_forms W L.iso L.coiso hρ (hΘ j) (Θidem j) ((famWires R full).γ s j) (NumWires.decQ θ)
      ((famWires R full).inN s j) (fun a => by rw [(famWires R full).mul_same]; simp)
      ((famWires R full).sum_x s j) idem rank rfl
      ((famWires R full).γ (π s) (PermPasses.numShift sort full eX s j))
      (fun b => Matrix.of fun y y' => θ' y (y', b))
      ((famWires R full).inN _ _) (fun a => by rw [(famWires R full).mul_same]; simp)
      ((famWires R full).sum_x _ _) idem' rank' right
  refine ⟨parts, single, fun j => ?_⟩
  exact matching_of_single W L.iso L.coiso hρ ((famWires R full).Theta θ) hΘ Θidem parts.2.2.2 single
    (by rw [hcard, Fintype.card_fin, full]) j

end Pieces

/-! ### The passage of the list wire through the dual -/

section Mate

theorem star_ite01 (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem mate_apply' {Y T : Type} (f : Matrix (Y × T) (T × Y) ℂ) (p : Y × T) (q : T × Y) :
    StepsDualYB.mate f p q = star (f (p.1, q.1) (p.2, q.2)) := by
  simp [StepsDualYB.mate, Matrix.conjTranspose_apply]

theorem mate_compress {Y T Kc : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    [Fintype Kc] [DecidableEq Kc] (E : Matrix T Kc ℂ) (M : Matrix (Y × T) (T × Y) ℂ) :
    StepsDualYB.mate (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * M * (E ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * StepsDualYB.mate M * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y', v⟩ ⟨t, y⟩
  simp only [mate_apply', Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, star_sum, star_mul', star_star, star_ite01]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mate_oneKron_mul {Y T : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    (G : Matrix T T ℂ) (M : Matrix (Y × T) (T × Y) ℂ) :
    StepsDualYB.mate (((1 : Matrix Y Y ℂ) ⊗ₖ G) * M) = StepsDualYB.mate M * (Gᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y', a'⟩ ⟨a, y⟩
  simp only [mate_apply', Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, star_sum, star_mul', star_ite01]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem orderedCable_mate {Y C : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
    (f : Matrix (Y × C) (C × Y) ℂ) (m : ℕ) :
    StepsDualYB.mate (orderedCablePassage f m) = orderedCablePassage (StepsDualYB.mate f) m := by
  ext ⟨y', a'⟩ ⟨a, y⟩
  have h : (List.ofFn fun i : Fin m => passageBlock (StepsDualYB.mate f) (a' i) (a i)).prod =
      (List.ofFn fun i : Fin m => passageBlock f (a i) (a' i)).prod.map (starRingEnd ℂ) := by
    rw [show ∀ M : Matrix Y Y ℂ, M.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix M from fun _ => rfl,
      map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    rw [StepsDualYB.passageBlock_mate]
    rfl
  rw [mate_apply']
  change star ((List.ofFn fun i : Fin m => passageBlock f (a i) (a' i)).prod y' y) =
    (List.ofFn fun i : Fin m => passageBlock (StepsDualYB.mate f) (a' i) (a i)).prod y' y
  rw [h]
  rfl

variable {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))
  (eX' : ∀ s, F.X s ≃ F.X (π⁻¹ s))

/-- The reorder of the slots for `π⁻¹` is the inverse of that for `π`. -/
theorem tau_inv : PermPasses.tau sort full eX' = (PermPasses.tau sort full eX)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  refine Equiv.ext fun i => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, PermPasses.tau, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  apply (slotSigma sort).injective
  rw [Equiv.apply_symm_apply]
  generalize slotSigma sort i = p
  rcases p with ⟨s, j⟩
  simp [Equiv.sigmaCongr]
  exact (Fin.heq_ext_iff (by simp)).2 (by simp)

/-- **The passage of the list wire through the dual is the mate of that through the wire**: for the
dual of `Y`, passed with `π⁻¹` by the mates (Step P (iv)), `P_{NY^∨}(j, h)(t, i) = conj P_{NY}(j, t)(h, i)`. -/
theorem dualPasses_Pn (j : Y) (h t : Fin k) (i : Y) :
    (dualPasses K).Pn sort R full eX' (j, h) (t, i) = star (K.Pn sort R full eX (j, t) (h, i)) := by
  have e : (dualPasses K).Pn sort R full eX' = StepsDualYB.mate (K.Pn sort R full eX) := by
    unfold PermPasses.Pn PermPasses.listCable
    rw [mate_compress, mate_oneKron_mul, PermPasses.cable, orderedCable_mate,
      CodeFamily.fρ_conjTranspose, ← tau_inv full eX eX']
    congr 1
    rw [show orderedCablePassage (StepsDualYB.mate K.fpass) (n + 2) = (dualPasses K).cable n from rfl,
      (dualPasses K).cable_exchange]
  rw [e]
  simp [StepsDualYB.mate, Matrix.conjTranspose_apply]

end Mate

/-! ### The dual of a numbered part for a wire passed with a permutation -/

section Dual

variable {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))
  (eX' : ∀ s, F.X s ≃ F.X (π⁻¹ s))

theorem perm_proj : ((1 : Matrix Y Y ℂ) ⊗ₖ (famAlg R).O) * K.Pn sort R full eX = K.Pn sort R full eX :=
  (K.permPass sort R full eX).proj

/-- **The dual of a single numbered part has the inverse matching** (Lemma 14.33), for a wire passed
with a permutation: the mate `Θ^∨` on `N ⊗ Y^∨`, the right action being taken through the passage of
the list wire through the dual, which the family passes with `π⁻¹`. -/
theorem perm_dual_matching (W : Wedderburn (famAlg R)) {Θ : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (K.Pn sort R full eX) (K.Pn sort R full eX) Θ) (idem : Θ * Θ = Θ)
    (lam : W.B ≃ W.B)
    (hlam : ∀ b c, pairMult (famAlg R) W (K.Pn sort R full eX) (LinearMap.range Θ.mulVecLin) b c =
      if c = lam b then 1 else 0) :
    (famAlg R).Commutes ((dualPasses K).Pn sort R full eX') ((dualPasses K).Pn sort R full eX')
        (cupMate (famAlg R) (K.Pn sort R full eX) Θ) ∧
      ∀ c b, pairMult (famAlg R) W ((dualPasses K).Pn sort R full eX')
        (LinearMap.range (cupMate (famAlg R) (K.Pn sort R full eX) Θ).mulVecLin) c b =
          if b = lam.symm c then 1 else 0 := by
  set L := K.permPass sort R full eX
  set L' := (dualPasses K).permPass sort R full eX'
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract L.Pn w = rhoPass (famAlg R) L.Pn w :=
    fun w _ => listPass_ract_eq_rho R L w
  have hρ' : ∀ w, (famAlg R).InNum w → (famAlg R).ract L'.Pn w = rhoPass (famAlg R) L'.Pn w :=
    fun w _ => listPass_ract_eq_rho R L' w
  exact ⟨cupMate_commutes L.proj L.iso L.coiso L.unit (fam_unit_inNum R) hρ
      (dualPasses_Pn R K full eX eX') hT,
    dual_matching L.proj L.iso L.coiso L.unit (fam_unit_inNum R) hρ (dualPasses_Pn R K full eX eX') W
      L'.coiso hρ' hT idem lam hlam⟩

end Dual

end SymPlGH.Paper.StepsPermutedParts
