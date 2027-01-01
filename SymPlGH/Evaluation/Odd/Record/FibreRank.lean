module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRank
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts

/-!
# The fibre bound of (Section 15)

See Section 15.

The route counts columns. The class average `P` absorbs the place permutation of every class-even permutation on the
right, and a place permutation sends a basis vector to a signed basis vector. Two basis tuples with the same numbers
of each basis index on each class differ by a class-preserving permutation `h`; writing `h = g r` with `g` class-even
and `r` a fixed representative of the signs of `h` on the classes, the column of `P` at the second tuple is a multiple
of `P r e_x` for a fixed tuple `x` of those numbers. So the columns of `P` lie in the span of at most
`2^{|C|} · ((N + 1)^d)^{|C|}` vectors (`rank_le_card_of_cols`, `fibreRankBound`), and the rank of the corner is
polynomial (`rank_stateMat_corner_poly`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum
open scoped BigOperators

/-- **A matrix whose columns are multiples of the images of a family has rank at most the size of the family.** -/
theorem rank_le_card_of_cols {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] (P : Matrix X X ℂ)
    (N : Q → X → ℂ) (h : ∀ y, ∃ q, ∃ c : ℂ, P.col y = c • (P *ᵥ N q)) : P.rank ≤ Fintype.card Q := by
  rw [← Matrix.finrank_span_range_col]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := ℂ) fun q => P *ᵥ N q)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨q, c, hc⟩ := h y
  rw [hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- Casting a spin along an equality of pieces keeps its value. -/
theorem val_cast_spin {a b : Fin V.pieces} (e : a = b) (s : V.spinFamily a) :
    (cast (congrArg V.spinFamily e) s).val = s.val := by
  subst e
  rfl

/-- **A place permutation sends a basis vector to a signed basis vector.** -/
theorem permOp_col (U : List (Fin V.pieces)) (h : Perm (Fin U.length)) (hl : ∀ i, U.get (h⁻¹ i) = U.get i)
    (x : WordIdx V.spin U) :
    ∃ c : ℂ, c ≠ 0 ∧ (V.permOp U h).col x =
      c • Pi.single ((V.wordFun U).symm (permIdx V.spinFamily U.get U.get h (fun i => (hl i).symm)
        (V.wordFun U x))) 1 := by
  refine ⟨sgn ℂ (koszulExp V.spinFamily V.spinDeg U.get h (V.wordFun U x)), ?_, ?_⟩
  · unfold sgn; split_ifs <;> norm_num
  · funext y
    simp only [Matrix.col_apply, permOp, hl, implies_true, ↓reduceDIte, Matrix.submatrix_apply, permMat,
      Matrix.of_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hy : V.wordFun U y = permIdx V.spinFamily U.get U.get h (fun i => (hl i).symm) (V.wordFun U x)
    · have : y = (V.wordFun U).symm (permIdx V.spinFamily U.get U.get h (fun i => (hl i).symm) (V.wordFun U x)) := by
        rw [← hy, Equiv.symm_apply_apply]
      simp [this]
    · have : y ≠ (V.wordFun U).symm (permIdx V.spinFamily U.get U.get h (fun i => (hl i).symm) (V.wordFun U x)) := by
        intro e; apply hy; rw [e, Equiv.apply_symm_apply]
      simp [hy, this]

end VerShared

namespace VerificationData

open VerShared (classAverageOp classAverageOp_mul_permOp letters_of_classEven mem_classPerms opCoords permOp permOp_mul
  wordFun)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The column of a matrix as the image of a basis vector. -/
theorem col_eq_mulVec_single {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (x : X) :
    M.col x = M *ᵥ Pi.single x 1 := by
  funext r
  simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

section Counting

variable (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)

end Counting
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (ClassEven)
section Counting
variable (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)

/-- The class and the basis index at a position. -/
def posKey (x : WordIdx V.spin U) (i : Fin U.length) : C × ℕ := (cls i, (V.wordFun U x i).val)

/-- The numbers of each basis index below `d` on each class. -/
def classCounts (d : ℕ) (x : WordIdx V.spin U) : C → Fin d → Fin (U.length + 1) := fun c v =>
  ⟨(Finset.univ.filter fun i => posKey U cls x i = (c, v.val)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

omit [Fintype C] in
/-- Tuples with the same class counts have the same number of positions at every key. -/
theorem card_fiber_eq {d : ℕ} (hd : ∀ i, V.spin (U.get i) ≤ d) {x y : WordIdx V.spin U}
    (h : classCounts U cls d x = classCounts U cls d y) (k : C × ℕ) :
    (Finset.univ.filter fun i => posKey U cls x i = k).card =
      (Finset.univ.filter fun i => posKey U cls y i = k).card := by
  by_cases hk : k.2 < d
  · have := congrArg Fin.val (congrFun (congrFun h k.1) ⟨k.2, hk⟩)
    simpa [classCounts] using this
  · have h0 : ∀ z : WordIdx V.spin U, (Finset.univ.filter fun i => posKey U cls z i = k) = ∅ := by
      intro z
      refine Finset.filter_false_of_mem fun i _ hi => hk ?_
      rw [← hi]
      exact lt_of_lt_of_le (V.wordFun U z i).isLt (hd i)
    rw [h0, h0]

omit [Fintype C] in
/-- **Tuples with equal counts differ by a class-preserving permutation.** -/
theorem exists_perm_of_counts {d : ℕ} (hd : ∀ i, V.spin (U.get i) ≤ d) {x y : WordIdx V.spin U}
    (h : classCounts U cls d x = classCounts U cls d y) :
    ∃ σ : Perm (Fin U.length), ∀ i, posKey U cls y (σ i) = posKey U cls x i := by
  classical
  have e : ∀ k, {a // posKey U cls x a = k} ≃ {b // posKey U cls y b = k} := fun k =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact card_fiber_eq U cls hd h k)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

/-- The signs of a class-preserving permutation on the classes. -/
def classPattern (σ : Perm (Fin U.length)) (hp : ∀ i, cls (σ i) = cls i) : C → Bool := fun c =>
  decide (Perm.sign (σ.subtypePerm (p := fun i => cls i = c) fun i => by rw [hp i]) = 1)

open Classical in
/-- A fixed class-preserving permutation with given signs on the classes, when one exists. -/
def patternRep (j : C → Bool) : Perm (Fin U.length) :=
  if hex : ∃ σ : Perm (Fin U.length), ∃ hp : ∀ i, cls (σ i) = cls i, classPattern U cls σ hp = j then
    hex.choose else 1

/-- When a class-preserving permutation has the pattern `j`, the representative of `j` preserves the classes and has
the pattern `j`. -/
theorem patternRep_spec {j : C → Bool}
    (hex : ∃ σ : Perm (Fin U.length), ∃ hp : ∀ i, cls (σ i) = cls i, classPattern U cls σ hp = j) :
    ∃ hp : ∀ i, cls (patternRep U cls j i) = cls i, classPattern U cls (patternRep U cls j) hp = j := by
  classical
  unfold patternRep
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

omit [Fintype C] in
/-- Two class-preserving permutations with the same pattern have the same sign on every class. -/
theorem sign_eq_of_pattern {σ τ : Perm (Fin U.length)} (hσ : ∀ i, cls (σ i) = cls i)
    (hτ : ∀ i, cls (τ i) = cls i) (h : classPattern U cls σ hσ = classPattern U cls τ hτ) (c : C) :
    Perm.sign (σ.subtypePerm (p := fun i => cls i = c) fun i => by rw [hσ i]) =
      Perm.sign (τ.subtypePerm (p := fun i => cls i = c) fun i => by rw [hτ i]) := by
  have hc := congrFun h c
  simp only [classPattern, decide_eq_decide] at hc
  rcases Int.units_eq_one_or (Perm.sign (σ.subtypePerm (p := fun i => cls i = c) fun i => by rw [hσ i])) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Perm.sign (τ.subtypePerm (p := fun i => cls i = c) fun i => by rw [hτ i])) with h2 | h2
  · rw [h1, h2]
  · exact absurd (hc.mp h1) (by rw [h2]; decide)
  · exact absurd (hc.mpr h2) (by rw [h1]; decide)
  · rw [h1, h2]

omit [Fintype C] in
/-- **Two class-preserving permutations with the same signs differ by a class-even one.** -/
theorem classEven_mul_inv_of_pattern {σ τ : Perm (Fin U.length)} (hσ : ∀ i, cls (σ i) = cls i)
    (hτ : ∀ i, cls (τ i) = cls i) (h : classPattern U cls σ hσ = classPattern U cls τ hτ) :
    ClassEven cls (σ * τ⁻¹) := by
  have hτ' : ∀ i, cls (τ⁻¹ i) = cls i := fun i => by simpa using (hτ (τ⁻¹ i)).symm
  refine ⟨fun i => by rw [Perm.mul_apply, hσ, hτ'], fun c => ?_⟩
  have e : (σ * τ⁻¹).subtypePerm (p := fun i => cls i = c) (fun i => by rw [Perm.mul_apply, hσ, hτ']) =
      σ.subtypePerm (p := fun i => cls i = c) (fun i => by rw [hσ i]) *
        (τ.subtypePerm (p := fun i => cls i = c) (fun i => by rw [hτ i]))⁻¹ := rfl
  rw [e, Perm.sign_mul, Perm.sign_inv, sign_eq_of_pattern U cls hσ hτ h c, Int.units_mul_self]

end Counting
end VerShared

namespace VerificationData

open VerShared (classAverageOp classAverageOp_mul_permOp letters_of_classEven mem_classPerms opCoords permOp permOp_mul
  wordFun)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Counting
variable (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)

end Counting

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (ClassEven col_eq_mulVec_single)

open Classical in
/-- **The fibre bound** (Section 15): the class average has rank at most `(2 (N + 1)^d)^{|C|}`. -/
theorem fibreRankBound : V.FibreRankBound := by
  classical
  intro U C _ _ cls d hcls hd
  set P := V.classAverageOp U cls
  -- the family of vectors
  let N : (C → Bool) × (C → Fin d → Fin (U.length + 1)) → WordIdx V.spin U → ℂ := fun q =>
    if hu : ∃ x, classCounts U cls d x = q.2 then
      V.permOp U (patternRep U cls q.1) *ᵥ Pi.single hu.choose 1 else 0
  have hcard : Fintype.card ((C → Bool) × (C → Fin d → Fin (U.length + 1))) =
      (2 * (U.length + 1) ^ d) ^ Fintype.card C := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, mul_pow]
  rw [← hcard]
  refine rank_le_card_of_cols P N fun y => ?_
  have hu : ∃ x, classCounts U cls d x = classCounts U cls d y := ⟨y, rfl⟩
  set x := hu.choose with hx
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts U cls hd hu.choose_spec
  have hpσ : ∀ i, cls (σ i) = cls i := fun i => congrArg Prod.fst (hσ i)
  set j := classPattern U cls σ hpσ
  obtain ⟨hpr, hjr⟩ := patternRep_spec U cls ⟨σ, hpσ, rfl⟩ (j := j)
  set r := patternRep U cls j
  have hg : ClassEven cls (σ * r⁻¹) := classEven_mul_inv_of_pattern U cls hpσ hpr hjr.symm
  have hlσ : ∀ i, U.get (σ⁻¹ i) = U.get i := fun i => hcls _ _ (by simpa using (hpσ (σ⁻¹ i)).symm)
  have hlr : ∀ i, U.get (r⁻¹ i) = U.get i := fun i => hcls _ _ (by simpa using (hpr (r⁻¹ i)).symm)
  have hlg := letters_of_classEven U cls hcls hg
  -- the permuted tuple is `y`
  have hy : V.wordFun U y = permIdx V.spinFamily U.get U.get σ (fun i => (hlσ i).symm) (V.wordFun U x) := by
    funext i
    apply Fin.ext
    rw [show (permIdx V.spinFamily U.get U.get σ (fun i => (hlσ i).symm) (V.wordFun U x) i) =
      cast (congrArg V.spinFamily (hlσ i)) (V.wordFun U x (σ⁻¹ i)) from rfl, val_cast_spin (hlσ i)]
    have := congrArg Prod.snd (hσ (σ⁻¹ i))
    simp only [posKey] at this
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
    rw [hx]
    exact this
  obtain ⟨c, hc0, hcol⟩ := permOp_col U σ hlσ x
  rw [← hy, Equiv.symm_apply_apply] at hcol
  refine ⟨(j, classCounts U cls d y), c⁻¹, ?_⟩
  have hN : N (j, classCounts U cls d y) = V.permOp U r *ᵥ Pi.single x 1 := by
    simp only [N]
    rw [dite_eq_left_of_eq_true (eq_true hu)]
  rw [hN, col_eq_mulVec_single]
  have hey : Pi.single y (1 : ℂ) = c⁻¹ • (V.permOp U σ *ᵥ Pi.single x 1) := by
    rw [← col_eq_mulVec_single, hcol, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hσgr : V.permOp U σ = V.permOp U (σ * r⁻¹) * V.permOp U r := by
    rw [V.permOp_mul U r (σ * r⁻¹) hlr hlg, inv_mul_cancel_right]
  rw [hey, Matrix.mulVec_smul, hσgr, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    classAverageOp_mul_permOp U cls hcls ((mem_classPerms U cls _).mpr hg)]

end VerShared

namespace VerificationData
open VerShared (fibreRankBound)

open VerShared (classAverageOp classAverageOp_mul_permOp letters_of_classEven mem_classPerms opCoords permOp permOp_mul
  wordFun)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The rank of the corner is polynomial in the length of the word** (Section 15):
`rank 𝔇 ≤ (2 (N + 1)^d)^{|C|} · dim (e R)`, with no hypothesis beyond the snake identities and standard bends. -/
theorem rank_stateMat_corner_poly (snake : R.Snake) (hb : R.StandardBends) (U : List (Fin V.pieces)) {C : Type}
    [Fintype C] [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : V.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) (d : ℕ) (hd : ∀ i, V.spin (U.get i) ≤ d) :
    (V.stateMat U D).rank ≤ (2 * (U.length + 1) ^ d) ^ Fintype.card C * (R.leftMul V.comp).rank :=
  rank_stateMat_corner_le snake hb fibreRankBound U cls hcls D hD d hd

end VerificationData

end SymPlGH.Evaluation.Odd.Record
