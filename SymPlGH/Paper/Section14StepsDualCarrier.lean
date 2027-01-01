module

public import SymPlGH.Paper.Section14StepsDualParts
public import SymPlGH.Paper.Section14StepsNumberedPieces
public import SymPlGH.Paper.Section14StepsPermutedClauses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dual of a numbered part for the family of label wires (Lemma 14.33, Lemma 14.38(c))

The dual `X^∨` of a carrier `X` of the family is the same space with the dual basis, passed by the
mates of the passages (Lemma 13.10, `dualCarrier`). The passage of the list wire through `X^∨` is
the mate of that through `X` (`compPass_dualCarrier`), so the calculus of `Section14StepsDualParts`
applies:

* `fam_cupMate_commutes`, `fam_pair_cupMate`, `fam_cupMate_cup`, `fam_cupMate_mul`,
  `fam_pair_snake_left`, `fam_pair_snake_right`, `fam_cupMate_apply_cups`: the mate, the cup, the
  pairing and (14.mate) for the family;
* `fam_cupMate_Theta`: `Θ_j^∨(w) = ∑_a (1 ⊗ Q_aᵀ)(w · γ_j(e_a))`;
* `fam_dual_matching`: the dual of a single numbered part with the matching `λ` has the inverse
  matching;
* `fam_dual_numberedParts` (Lemma 14.33, the duals, with Lemma 14.32): for a decomposition as in
  Lemma 14.32 every numbered part has a matching `λ`, and the dual of the numbered part has `λ⁻¹`;
* `map_clause` (Lemma 14.26(ii)(d)): `P_{NY'} (1 ⊗ ψ) = (ψ ⊗ 1) P_{NY}`, and `1 ⊗ ψ` commutes with
  both actions.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDualCarrier

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsDualParts
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The Yang-Baxter relation for mates through a unitary crossing -/

/-- **Lemma 13.10 for a unitary crossing**: if `C`, `f`, `g` satisfy the Yang-Baxter relation and `C`
is unitary, then so do `C`, `f̄`, `ḡ`. -/
theorem mate_yb {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] {C : Matrix (B × A) (A × B) ℂ} {f : Matrix (X × A) (A × X) ℂ}
    {g : Matrix (X × B) (B × X) ℂ} (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (hf : StepsDualYB.IsPassage f) (hg : StepsDualYB.IsPassage g) (yb : ProbeHalfBraid C f g) :
    ProbeHalfBraid C (StepsDualYB.mate f) (StepsDualYB.mate g) := by
  have inv := StepsDualYB.probeHalfBraid_adjoint iso coiso yb
  have hfb := StepsDualYB.passageBlock_mate_of_hermitian f (StepsDualYB.blocks_of_isPassage hf).hermitian
  have hgb := StepsDualYB.passageBlock_mate_of_hermitian g (StepsDualYB.blocks_of_isPassage hg).hermitian
  have hfH : ∀ a x, (passageBlock f a x)ᴴ = passageBlock f a x :=
    fun a x => ((StepsDualYB.blocks_of_isPassage hf).hermitian a x).eq
  have hgH : ∀ a x, (passageBlock g a x)ᴴ = passageBlock g a x :=
    fun a x => ((StepsDualYB.blocks_of_isPassage hg).hermitian a x).eq
  intro p u q v
  have h := congrArg Matrix.conjTranspose (inv v q u p)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hfH, hgH, Matrix.conjTranspose_apply, star_star] at h
  simp only [hfb, hgb, ← Matrix.transpose_mul, ← Matrix.transpose_smul, ← Matrix.transpose_sum]
  exact congrArg Matrix.transpose h.symm

/-! ### The dual carrier -/

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

theorem carrier_isPassage (P : F.Carrier Y) (s : σ) : StepsDualYB.IsPassage (P.pass s) :=
  (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (P.pass s)).2
    ⟨(P.magic s).hermitian, (P.magic s).idempotent, (P.magic s).rowSum, (P.magic s).columnSum⟩

/-- **The dual of a carrier** (Lemma 13.10): the same space with the dual basis, each code passing it by
the mate of its passage. -/
def dualCarrier (P : F.Carrier Y) : F.Carrier Y where
  pass := fun s => StepsDualYB.mate (P.pass s)
  unitary := fun s => ⟨(StepsDualYB.mate_isPassage (carrier_isPassage P s)).1,
    (StepsDualYB.mate_isPassage (carrier_isPassage P s)).2.1⟩
  magic := fun s => StepsDualYB.blocks_of_isPassage (StepsDualYB.mate_isPassage (carrier_isPassage P s))
  braid := fun s t => mate_yb (F.unitary s t).1 (F.unitary s t).2 (carrier_isPassage P s)
    (carrier_isPassage P t) (P.braid s t)

theorem cableBlocks_mate {N : ℕ} (P : F.Carrier Y) (sort : Fin N → σ) (a c : F.Tup sort) (y' y : Y) :
    cableBlocks (fun i => (dualCarrier P).pass (sort i)) a c y' y =
      star (cableBlocks (fun i => P.pass (sort i)) c a y' y) := by
  have h : cableBlocks (fun i => (dualCarrier P).pass (sort i)) a c =
      (cableBlocks (fun i => P.pass (sort i)) c a).map (starRingEnd ℂ) := by
    unfold cableBlocks
    rw [show ∀ M : Matrix Y Y ℂ, M.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix M from fun _ => rfl,
      map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    change passageBlock (StepsDualYB.mate (P.pass (sort i))) (a i) (c i) = _
    rw [StepsDualYB.passageBlock_mate]
    rfl
  rw [h]
  rfl

/-- **The passage of the list wire through the dual is the mate of that through the wire**:
`D (j, h) (t, i) = conj P (j, t) (h, i)`. -/
theorem compPass_dualCarrier (P : F.Carrier Y) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (j : Y) (h t : Fin k) (i : Y) :
    F.compPass (dualCarrier P) sort ι (j, h) (t, i) = star (F.compPass P sort ι (j, t) (h, i)) := by
  rw [F.compPass_apply, F.compPass_apply, star_sum]
  simp only [star_sum, star_mul', star_star, cableBlocks_mate]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### The mate for the family -/

section Family

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (P : F.Carrier Y)

theorem fam_unit_inNum : (famAlg R).InNum (famAlg R).u := by
  simp [NumAlg.InNum, famAlg]

theorem fam_inNum (w : Fin k → ℂ) : (famAlg R).InNum w := by
  simp [NumAlg.InNum, famAlg]

include full in
/-- The mate of a map commuting with both actions commutes with both actions of `N` on `N ⊗ X^∨`. -/
theorem fam_cupMate_commutes {T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) :
    (famAlg R).Commutes (F.compPass (dualCarrier P) sort R.ι) (F.compPass (dualCarrier P) sort R.ι)
      (cupMate (famAlg R) (F.compPass P sort R.ι) T) :=
  cupMate_commutes (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_unit_inNum R) (fun w _ => fam_ract_eq_rho R P w)
    (compPass_dualCarrier P sort R.ι) hT

theorem fam_rightLinear {T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) :
    RightLinear (famAlg R) (F.compPass P sort R.ι) T :=
  fun _ hx => theta_rho (fun w _ => fam_ract_eq_rho R P w) hT hx

include full in
/-- **`(ST)^∨ = T^∨ S^∨`** (14.mate) for the family. -/
theorem fam_cupMate_mul {S T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hS : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) S)
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) :
    cupMate (famAlg R) (F.compPass P sort R.ι) (S * T) =
      cupMate (famAlg R) (F.compPass P sort R.ι) T * cupMate (famAlg R) (F.compPass P sort R.ι) S :=
  cupMate_mul (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_unit_inNum R) (fam_rightLinear R P hS) hT.1.1

include full in
/-- **`pair (T^∨ ⊗ 1) = pair (1 ⊗ T)`** (14.mate) for the family. -/
theorem fam_pair_cupMate {T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) (y x : Fin k × Y → ℂ) :
    dualPair (famAlg R) (F.compPass P sort R.ι) (cupMate (famAlg R) (F.compPass P sort R.ι) T *ᵥ y) x =
      dualPair (famAlg R) (F.compPass P sort R.ι) y (T *ᵥ x) :=
  pair_cupMate (famPass R full P).proj (famPass R full P).coiso (fam_rightLinear R P hT) hT.1.2
    (famPass R full P).iso y x

include full in
/-- **The first snake identity** for the family: `∑_i (1 ⊗ e_i) · pair(1 ⊗ ē_i, x) = x`. -/
theorem fam_pair_snake_left (x : Fin k × Y → ℂ) :
    ∑ i, rhoPass (famAlg R) (F.compPass P sort R.ι)
      (dualPair (famAlg R) (F.compPass P sort R.ι) (numUnitL (famAlg R) i) x) *ᵥ numUnitL (famAlg R) i = x :=
  pair_snake_left (famPass R full P).proj (famPass R full P).iso (famPass R full P).unit
    (by simp [famAlg])

include full in
/-- **The second snake identity** for the family: `∑_i λ(pair(y, 1 ⊗ e_i)) (1 ⊗ ē_i) = y`. -/
theorem fam_pair_snake_right (y : Fin k × Y → ℂ) :
    ∑ i, (famAlg R).lact (dualPair (famAlg R) (F.compPass P sort R.ι) y (numUnitL (famAlg R) i)) *ᵥ
      numUnitL (famAlg R) i = y :=
  pair_snake_right (famPass R full P).unit (by simp [famAlg])

include full in
/-- **The mate is given by the cups** for the family: `T^∨ = (pair ⊗ 1)(1 ⊗ T ⊗ 1)(1 ⊗ cup)`. -/
theorem fam_cupMate_apply_cups {T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) (y : Fin k × Y → ℂ) :
    cupMate (famAlg R) (F.compPass P sort R.ι) T *ᵥ y =
      ∑ i, (famAlg R).lact (dualPair (famAlg R) (F.compPass P sort R.ι) y (T *ᵥ numUnitL (famAlg R) i)) *ᵥ
        numUnitL (famAlg R) i :=
  cupMate_apply_cups (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_rightLinear R P hT) hT.1.2 y

include full in
/-- **`(T ⊗ 1) cup = (1 ⊗ T^∨) cup`** (14.mate) for the family, in the components of
`(N ⊗ X) ⊗_N (N ⊗ X^∨)` along the `1 ⊗ ē_j`. -/
theorem fam_cupMate_cup {T : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T) (j : Y) :
    T *ᵥ numUnitL (famAlg R) j = ∑ i, rhoPass (famAlg R) (F.compPass P sort R.ι)
      (fun t => (cupMate (famAlg R) (F.compPass P sort R.ι) T *ᵥ numUnitL (famAlg R) i) (t, j)) *ᵥ
        numUnitL (famAlg R) i :=
  cupMate_cup (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_rightLinear R P hT) hT.1.2 hT.1.1 j

include full in
/-- **The formula for the dual of a numbered part** for the family:
`Θ_j^∨(w) = ∑_a (1 ⊗ Q_aᵀ)(w · γ_j(e_a))`, the right action on `N ⊗ X^∨` being taken through the
passage of the list wire through the dual. -/
theorem fam_cupMate_Theta (s : σ) (θ : Matrix Y (F.X s × Y) ℂ) (j : Fin (F.slotCount sort s)) :
    cupMate (famAlg R) (F.compPass P sort R.ι) ((famWires R full).Theta θ j) =
      ∑ a, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (NumWires.decQ θ a)ᵀ) *
        (famAlg R).ract (F.compPass (dualCarrier P) sort R.ι) ((famWires R full).γ s j a) :=
  cupMate_Theta (famPass R full P).iso (famPass R full P).unit (fam_unit_inNum R)
    (compPass_dualCarrier P sort R.ι) _ (fun _ => fam_inNum R _) _

include full in
/-- **The dual of a single numbered part has the inverse matching** (Lemma 14.33, second half) for the
family. -/
theorem fam_dual_matching (W : Wedderburn (famAlg R)) {Θ : Matrix (Fin k × Y) (Fin k × Y) ℂ}
    (hT : (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) Θ) (idem : Θ * Θ = Θ)
    (lam : W.B ≃ W.B)
    (hlam : ∀ b c, pairMult (famAlg R) W (F.compPass P sort R.ι) (LinearMap.range Θ.mulVecLin) b c =
      if c = lam b then 1 else 0) :
    ∀ c b, pairMult (famAlg R) W (F.compPass (dualCarrier P) sort R.ι)
      (LinearMap.range (cupMate (famAlg R) (F.compPass P sort R.ι) Θ).mulVecLin) c b =
        if b = lam.symm c then 1 else 0 :=
  dual_matching (famPass R full P).proj (famPass R full P).iso (famPass R full P).coiso
    (famPass R full P).unit (fam_unit_inNum R) (fun w _ => fam_ract_eq_rho R P w)
    (compPass_dualCarrier P sort R.ι) W (famPass R full (dualCarrier P)).coiso
    (fun w _ => fam_ract_eq_rho R (dualCarrier P) w) hT idem lam hlam

/-- **Lemma 14.33, the duals, for a decomposition as in Lemma 14.32**: every numbered part `Θ_j` has a
matching `λ`, a bijection of the simple summands preserving their sizes, and the dual of the numbered
part, the range of the mate `Θ_j^∨` on `N ⊗ X^∨`, is single with the inverse matching: between `γ'`
and `γ` it is zero unless `γ = λ⁻¹(γ')`, and has the multiplicity one then. -/
theorem fam_dual_numberedParts (W : Wedderburn (famAlg R)) (s : σ)
    (θ : Matrix Y (F.X s × Y) ℂ) (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (Q' : F.X s → Matrix Y Y ℂ) (carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q')
    (rank' : ∀ a, (Q' a).rank ≤ 1) (hcard : Fintype.card Y = Fintype.card (F.X s))
    (j : Fin (F.slotCount sort s)) :
    ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      (∀ b c, pairMult (famAlg R) W (F.compPass P sort R.ι)
        (LinearMap.range ((famWires R full).Theta θ j).mulVecLin) b c = if c = lam b then 1 else 0) ∧
      ∀ c b, pairMult (famAlg R) W (F.compPass (dualCarrier P) sort R.ι)
        (LinearMap.range (cupMate (famAlg R) (F.compPass P sort R.ι)
          ((famWires R full).Theta θ j)).mulVecLin) c b = if b = lam.symm c then 1 else 0 := by
  obtain ⟨parts, _, match_⟩ := fam_numberedParts_matching R full W s P θ hθ herm idem sum rank Q' carried
    rank' hcard
  obtain ⟨lam, hsize, hlam⟩ := match_ j
  refine ⟨lam, hsize, hlam, ?_⟩
  exact fam_dual_matching R full P W (fam_Theta_commutes R full s P θ hθ j)
    (by rw [parts.2.2.1 j j]; simp) lam hlam

end Family

/-! ### Lemma 14.26(ii)(d) -/

section Maps

open SymPlGH.Paper.StepsPermuted

variable {π : Equiv.Perm σ} {Y' : Type} [Fintype Y'] [DecidableEq Y'] (K : PermPasses F π Y)
  (K' : PermPasses F π Y') {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

/-- **Lemma 14.26(ii)(d)**: if `Y'` is a second wire that the family passes with the same permutation,
by passages `f'_s`, and `ψ : Y → Y'` satisfies `f'_s (1 ⊗ ψ) = (ψ ⊗ 1) f_s` for all `s`, then
`P_{NY'} (1 ⊗ ψ) = (ψ ⊗ 1) P_{NY}`, and `1 ⊗ ψ` commutes with both actions of `N`. -/
theorem map_clause {ψ : Matrix Y' Y ℂ} (hψ : ∀ s b a, K'.fBlock s b a * ψ = ψ * K.fBlock s b a) :
    K'.Pn sort R full eX * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) =
        (ψ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * K.Pn sort R full eX ∧
      ∀ w : Fin k → ℂ,
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).lact w =
            (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) ∧
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) * (famAlg R).ract (K.Pn sort R full eX) w =
            (famAlg R).ract (K'.Pn sort R full eX) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ψ) :=
  ⟨Pn_map K K' sort R full eX hψ, fun w => map_commutes K K' sort R full eX hψ w⟩

end Maps

end SymPlGH.Paper.StepsDualCarrier
