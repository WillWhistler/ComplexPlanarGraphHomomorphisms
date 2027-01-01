module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueCuts
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Record.FrameSlotPoints

/-!
# Section 15.11, group D10: the part of a bundle at a place is cut by an orthogonal projection (Lemma 15.59)

For a list algebra `𝒩` and a place `c = (𝔩, 𝔯)`, the part of `𝒩 ⊗ X̲` on which the labels of the bundle are the entries
of the list at `c` is the range of

  `Θ_c = ∑_q R_{γ_c(e_q)} ⊗ l(e_q)`,  `γ_c = γ_𝔩 ⊗ γ_𝔯`,

the sum over the pairs `q` of a coarse class of rows and a coarse class of columns, `l` the left action of the list
algebra `𝒪` with one number of each kind on the bundle. It is the left action of `𝒪` on the bundle with the numbers of
`c` at its label legs (Lemma 13.21), so it is an orthogonal projection that commutes with the two actions of `𝒩`
(Lemma 15.59, proof).

* `passageBlock_cross_star`, `cableBlocks_star`: the blocks of a crossing, and of a cable of crossings, with the two
  labels exchanged are the complex conjugates.
* `listRight_slotPoint_herm`: the right multiplication by `γ_j(e_a)` is self-adjoint, for every label `a`.
* `frameProd_slotPoint_lt`: `γ_j(e_a) γ_i(e_c)`, `i < j`, is the block of the crossing of the code of `j` through the
  code of `i`, read at the entries at `i` and `j`.
* `labelAct`, `labelAct_block`: the action `e_a ⊗ y ↦ E_a y` of a label wire on a wire; natural for the passages, it
  satisfies the block equation of Lemma 13.21(b).
* `slotForm_adjRight_comm`: `∑_a R_{γ_j(e_a)} ⊗ E_a` commutes with the right action of `𝒩` on `𝒩 ⊗ Y` when `E` is a
  natural action of the label wire of the number `j` (Lemma 13.21(b) for lists).
* `MixedLiteral`, `bundleSort`, `frameMul_bundleSort`: when the two coarse codes pass each other by the exchange, `𝒪`
  is the algebra of the functions on the pairs of coarse classes.
* `coarseActL`, `coarseActR`: the left actions of the two coarse label wires on a bimodule wire over `𝒪`.
* `bundleTheta`, `bundleTheta_eq`: `Θ_c`, the product of the two sums at `𝔩` and at `𝔯`.
* `bundleTheta_projection` (Lemma 15.59): `Θ_c` is an orthogonal projection commuting with both actions of `𝒩`, the
  right action through a passage of the coarse classes through the bundle for which their actions are natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable (F : CodeFamily Bool)

/-- **The blocks of a crossing with the two labels exchanged are the conjugates.** -/
theorem passageBlock_cross_star (u s : Bool) (a b : F.X u) (x y : F.X s) :
    passageBlock (F.cross u s) a b x y = star (passageBlock (F.cross u s) b a x y) := by
  change F.cross u s (x, a) (b, y) = star (F.cross u s (x, b) (a, y))
  rw [F.opposite s u]
  simp only [conjTranspose_apply, star_star]
  have h := congrFun (congrFun ((F.magic s u).hermitian y x).eq a) b
  simp only [conjTranspose_apply] at h
  exact h

theorem passageBlock_cross_map (u s : Bool) (a b : F.X u) :
    passageBlock (F.cross u s) a b = (passageBlock (F.cross u s) b a).map (starRingEnd ℂ) := by
  ext x y
  rw [Matrix.map_apply, passageBlock_cross_star F u s a b x y]
  rfl

/-- **A cable of blocks with the conjugation symmetry has it.** -/
theorem cableBlocks_star {Y : Type} [Fintype Y] [DecidableEq Y] : ∀ {k : ℕ} {C : Fin k → Type}
    (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ),
    (∀ i a b, passageBlock (P i) a b = (passageBlock (P i) b a).map (starRingEnd ℂ)) →
    ∀ a c : (∀ i, C i), cableBlocks P a c = (cableBlocks P c a).map (starRingEnd ℂ)
  | 0, _, P, _, a, c => by
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil]
    exact (Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)).symm
  | k + 1, C, P, h, a, c => by
    rw [cableBlocks_succ, cableBlocks_succ P c a, Matrix.map_mul, h 0 (a 0) (c 0),
      cableBlocks_star (fun i => P i.succ) (fun i => h i.succ)]

/-- **The right multiplication by the image of a label at a number is self-adjoint.** -/
theorem listRight_slotPoint_herm : ∀ {N : ℕ} (sort : Fin N → Bool) (j : Fin N) (c : F.X (sort j)),
    (listRight F sort (slotPoint F sort j c))ᴴ = listRight F sort (slotPoint F sort j c)
  | 0, _, j, _ => j.elim0
  | N + 1, sort, j, c => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have e : ∀ Z X : F.Tup sort, listRight F sort (slotPoint F sort 0 c) Z X =
          (if X 0 = Z 0 then 1 else 0) * F.headCross sort (Fin.tail Z) (Fin.tail X) (Z 0) c := by
        intro Z X
        simp only [listRight, rightMulM, Matrix.of_apply, slotPoint]
        exact FrameChain.rightMul_headPoint F sort Z X c
      ext Z X
      rw [conjTranspose_apply, e, e]
      by_cases h : Z 0 = X 0
      · have hs := cableBlocks_star (fun i : Fin N => F.cross (sort i.succ) (sort 0))
          (fun i a b => passageBlock_cross_map F _ _ a b) (Fin.tail Z) (Fin.tail X)
        simp only [h, ite_true, one_mul, CodeFamily.headCross]
        rw [hs, Matrix.map_apply]
        simp
      · simp [h, Ne.symm h]
    · have e : ∀ Z X : F.Tup sort, listRight F sort (slotPoint F sort j'.succ c) Z X =
          (if X 0 = Z 0 then 1 else 0) * listRight F (fun i : Fin N => sort i.succ)
            (slotPoint F (fun i : Fin N => sort i.succ) j' c) (Fin.tail Z) (Fin.tail X) := by
        intro Z X
        have h := FrameChain.rightMul_headConst F sort Z X (slotPoint F (fun i : Fin N => sort i.succ) j' c)
        simp only [listRight, rightMulM, Matrix.of_apply]
        exact h
      have ih := listRight_slotPoint_herm (fun i : Fin N => sort i.succ) j' c
      ext Z X
      rw [conjTranspose_apply, e, e]
      have hx := congrFun (congrFun ih (Fin.tail Z)) (Fin.tail X)
      rw [conjTranspose_apply] at hx
      by_cases h : Z 0 = X 0
      · simp only [h, ite_true, one_mul, hx]
      · simp [h, Ne.symm h]

/-- **Two images at two numbers, the later first**: `γ_j(e_a) γ_i(e_c)` for `i < j` is the block of the crossing of the
code of `j` through the code of `i`, read at the entries at `j` and `i`. -/
theorem frameProd_slotPoint_lt : ∀ {N : ℕ} (sort : Fin N → Bool) (i j : Fin N), i < j →
    ∀ (a : F.X (sort j)) (c : F.X (sort i)),
      F.frameProd sort (slotPoint F sort j a) (slotPoint F sort i c) =
        fun z => passageBlock (F.cross (sort j) (sort i)) (z j) a (z i) c
  | 0, _, i, _, _, _, _ => i.elim0
  | N + 1, sort, i, j, hij, a, c => by
    obtain ⟨j', rfl⟩ : ∃ j' : Fin N, j = j'.succ := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (Fin.not_lt_zero _)
      · exact ⟨j', rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · funext z
      have e1 : F.frameProd sort (slotPoint F sort j'.succ a) (slotPoint F sort 0 c) z =
          ∑ x, slotPoint F sort j'.succ a x * ∑ y, F.frameMul sort z (x, y) * (if y 0 = c then 1 else 0) := by
        simp only [CodeFamily.frameProd, slotPoint, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e1]
      simp only [FrameChain.rightMul_headPoint]
      rw [F.sum_tup_succ sort]
      simp only [slotPoint, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons]
      rw [Finset.sum_eq_single (z 0)]
      · simp only [ite_true]
        have hs := sum_cableBlocks_input (fun i : Fin N => F.cross (sort i.succ) (sort 0))
          (fun i a => (F.magic _ _).rowSum a) j' (Fin.tail z) a
        have hs' := congrFun (congrFun hs (z 0)) c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hs'
        simp only [one_mul, CodeFamily.headCross]
        exact hs'
      · intro b _ hb
        simp [hb]
      · simp
    · have ih := frameProd_slotPoint_lt (fun k : Fin N => sort k.succ) i' j' (Fin.succ_lt_succ_iff.mp hij) a c
      show F.frameProd sort (F.headConst sort (slotPoint F (fun k : Fin N => sort k.succ) j' a))
          (F.headConst sort (slotPoint F (fun k : Fin N => sort k.succ) i' c)) = _
      rw [F.frameProd_headConst, ih]
      rfl

end Blocks

section SlotForms

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The action of a label wire on a wire**, `e_a ⊗ y ↦ E_a y`. -/
def labelAct {s : Bool} (E : F.X s → Matrix Y Y ℂ) : Matrix Y (F.X s × Y) ℂ :=
  Matrix.of fun y p => E p.1 y p.2

/-- **A natural action of a label wire, in blocks**: when `e_a ⊗ y ↦ E_a y` commutes with the passages of the codes,
the block `B_{x c}` of the passage of a code `u` through `Y` carries `E_{a'}` across as the code `u` passes the label
wire. -/
theorem labelAct_block (P : F.Carrier Y) {s : Bool} (E : F.X s → Matrix Y Y ℂ)
    (hN : Carrier.Hom ((F.lineCarrier s).tensor P) P (labelAct E)) (u : Bool) (x c : F.X u) (a' : F.X s) :
    passageBlock (P.pass u) x c * E a' =
      ∑ h, ∑ a, passageBlock (F.cross u s) h c a a' • (E a * passageBlock (P.pass u) x h) := by
  ext y y''
  have h := congrFun (congrFun (hN u x c) y) (a', y'')
  simp only [Matrix.mul_apply, labelAct, Matrix.of_apply, Carrier.tensor_pass, CodeFamily.lineCarrier_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Fintype.sum_prod_type] at h
  rw [Matrix.mul_apply, h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  calc ∑ a, ∑ y', ∑ hh, E a y y' * (passageBlock (F.cross u s) hh c a a' * passageBlock (P.pass u) x hh y' y'')
      = ∑ a, ∑ hh, ∑ y', E a y y' * (passageBlock (F.cross u s) hh c a a' * passageBlock (P.pass u) x hh y' y'') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ hh, ∑ a, ∑ y', E a y y' * (passageBlock (F.cross u s) hh c a a' * passageBlock (P.pass u) x hh y' y'') :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq Y] in
theorem theta_sum_kron_left {α A B C D : Type} [Fintype α] (M : α → Matrix A B ℂ) (Nm : Matrix C D ℂ) :
    (∑ i, M i) ⊗ₖ Nm = ∑ i, M i ⊗ₖ Nm := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq Y] in
theorem theta_sum_kron_right {α A B C D : Type} [Fintype α] (Nm : Matrix A B ℂ) (M : α → Matrix C D ℂ) :
    Nm ⊗ₖ (∑ i, M i) = ∑ i, Nm ⊗ₖ M i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

omit [DecidableEq Y] in
theorem theta_sum4_reorder {A B C D M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M]
    (f : A → B → C → D → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : ∀ a : A, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ b, ∑ d, f a b c d := fun a => Finset.sum_comm
  have h2 : ∀ (c : C) (a : A), ∑ b, ∑ d, f a b c d = ∑ d, ∑ b, f a b c d := fun c a => Finset.sum_comm
  have h3 : ∀ c : C, ∑ a : A, ∑ d, ∑ b, f a b c d = ∑ d, ∑ a, ∑ b, f a b c d := fun c => Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun a _ => h2 c a).trans (h3 c)

/-- The right multiplication by a combination of elements, with two indices. -/
theorem listRight_lincomb2 {A B : Type} [Fintype A] [Fintype B] (w : A → B → ℂ) (v : A → B → F.Tup sort → ℂ) :
    listRight F sort (fun z => ∑ a, ∑ b, w a b * v a b z) = ∑ a, ∑ b, w a b • listRight F sort (v a b) := by
  ext k' k
  simp only [listRight, rightMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The product of two sums at two numbers.** -/
theorem slotForm_mul_slotForm (i j : Fin N) (Mc : F.X (sort j) → Matrix Y Y ℂ) (Nc : F.X (sort i) → Matrix Y Y ℂ) :
    slotForm sort j Mc * slotForm sort i Nc =
      ∑ a, ∑ c, listRight F sort (F.frameProd sort (slotPoint F sort i c) (slotPoint F sort j a)) ⊗ₖ (Mc a * Nc c) := by
  rw [slotForm, slotForm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_kronecker_mul, listRight_mul]

theorem adjRight_addVec (P : F.Carrier Y) (η η' : F.Tup sort → ℂ) :
    adjRight F sort P (η + η') = adjRight F sort P η + adjRight F sort P η' := by
  ext p q
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem adjRight_scaleVec (P : F.Carrier Y) (r : ℂ) (η : F.Tup sort → ℂ) :
    adjRight F sort P (r • η) = r • adjRight F sort P η := by
  ext p q
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **A natural action of the label wire of a number commutes with the right action at a point of a number**
(Lemma 13.21(b) for lists, on the generators). -/
theorem slotForm_adjRight_slotPoint (P : F.Carrier Y) (j : Fin N) (E : F.X (sort j) → Matrix Y Y ℂ)
    (hN : Carrier.Hom ((F.lineCarrier (sort j)).tensor P) P (labelAct E)) (hE : ∀ a, (E a)ᴴ = E a)
    (i : Fin N) (x : F.X (sort i)) :
    slotForm sort j E * adjRight F sort P (slotPoint F sort i x) =
      adjRight F sort P (slotPoint F sort i x) * slotForm sort j E := by
  have hA := adjRight_slotForm sort i x P
  simp only [placeOne, listGamma] at hA
  rw [hA]
  have hB : ∀ c, (passageBlock (P.pass (sort i)) x c)ᴴ = passageBlock (P.pass (sort i)) x c :=
    fun c => ((P.magic (sort i)).hermitian x c).eq
  rcases lt_trichotomy i j with hij | rfl | hij
  · -- `i < j`
    rw [slotForm_mul_slotForm, slotForm_mul_slotForm]
    have key : ∀ (a' : F.X (sort j)) (c' : F.X (sort i)), E a' * passageBlock (P.pass (sort i)) x c' =
        ∑ c, ∑ a, passageBlock (F.cross (sort j) (sort i)) a' a c' c •
          (passageBlock (P.pass (sort i)) x c * E a) := by
      intro a' c'
      have h := congrArg Matrix.conjTranspose (labelAct_block P E hN (sort i) x c' a')
      rw [Matrix.conjTranspose_mul, hE, hB, Matrix.conjTranspose_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE, hB]
      congr 1
      change star (F.cross (sort i) (sort j) (a, c) (c', a')) = F.cross (sort j) (sort i) (c', a') (a, c)
      rw [F.opposite (sort i) (sort j), conjTranspose_apply]
    have hI : ∀ (a : F.X (sort j)) (c : F.X (sort i)),
        F.frameProd sort (slotPoint F sort i c) (slotPoint F sort j a) =
          fun z => slotPoint F sort i c z * slotPoint F sort j a z :=
      fun a c => FrameChain.frameProd_slotPoints F sort i j hij c a
    have hJ : ∀ (a : F.X (sort j)) (c : F.X (sort i)),
        F.frameProd sort (slotPoint F sort j a) (slotPoint F sort i c) =
          fun z => ∑ a', ∑ c', passageBlock (F.cross (sort j) (sort i)) a' a c' c *
            (slotPoint F sort i c' z * slotPoint F sort j a' z) := by
      intro a c
      rw [frameProd_slotPoint_lt F sort i j hij]
      funext z
      simp only [slotPoint, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (z j)]
      · simp only [ite_true]
        rw [Finset.sum_eq_single (z i)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp only [hI]
    simp only [hJ, listRight_lincomb2, theta_sum_kron_left, smul_kronecker, ← kronecker_smul]
    rw [theta_sum4_reorder]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [← theta_sum_kron_right]
    exact congrArg _ (key a' c')
  · -- `i = j`
    refine slotForm_comm sort i (fun c => ?_)
    have h := labelAct_block P E hN (sort i) x c c
    have hc : ∀ h a : F.X (sort i), passageBlock (F.cross (sort i) (sort i)) h c a c =
        if a = c ∧ h = c then 1 else 0 := by
      intro hh a
      have e := congrFun (congrFun (F.fixesCopy (sort i)) (a, hh)) c
      simp only [Matrix.mul_apply, copyMatrix, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at e
      change F.cross (sort i) (sort i) (a, hh) (c, c) = _
      rw [Finset.sum_eq_single c, Finset.sum_eq_single c] at e
      · simpa using e
      · intro b _ hb; simp [hb]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp only [hc, ite_smul, one_smul, zero_smul] at h
    rw [Finset.sum_eq_single c, Finset.sum_eq_single c] at h
    · simpa using h.symm
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · -- `j < i`
    rw [slotForm_mul_slotForm, slotForm_mul_slotForm]
    have key : ∀ (a' : F.X (sort j)) (c' : F.X (sort i)), passageBlock (P.pass (sort i)) x c' * E a' =
        ∑ a, ∑ c, passageBlock (F.cross (sort i) (sort j)) c' c a' a •
          (E a * passageBlock (P.pass (sort i)) x c) := by
      intro a' c'
      rw [labelAct_block P E hN (sort i) x c' a', Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      congr 1
      rw [passageBlock_cross_star F (sort i) (sort j) c c' a a']
      have e := congrFun (congrFun ((F.magic (sort i) (sort j)).hermitian c' c).eq a') a
      rw [conjTranspose_apply] at e
      exact e
    have hI : ∀ (a : F.X (sort j)) (c : F.X (sort i)),
        F.frameProd sort (slotPoint F sort j a) (slotPoint F sort i c) =
          fun z => slotPoint F sort j a z * slotPoint F sort i c z :=
      fun a c => FrameChain.frameProd_slotPoints F sort j i hij a c
    have hJ : ∀ (a : F.X (sort j)) (c : F.X (sort i)),
        F.frameProd sort (slotPoint F sort i c) (slotPoint F sort j a) =
          fun z => ∑ c', ∑ a', passageBlock (F.cross (sort i) (sort j)) c' c a' a *
            (slotPoint F sort j a' z * slotPoint F sort i c' z) := by
      intro a c
      rw [frameProd_slotPoint_lt F sort j i hij]
      funext z
      simp only [slotPoint, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (z i)]
      · simp only [ite_true]
        rw [Finset.sum_eq_single (z j)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp only [hI]
    conv_rhs => rw [Finset.sum_comm]
    simp only [hJ, listRight_lincomb2, theta_sum_kron_left, smul_kronecker, ← kronecker_smul]
    rw [theta_sum4_reorder]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [← theta_sum_kron_right]
    exact congrArg _ (key a' c').symm

/-- **Lemma 13.21(b) for lists, at one number**: for a natural action `E` of the label wire of the number `j` on `Y`,
by orthogonal projections, `∑_a R_{γ_j(e_a)} ⊗ E_a` commutes with the right action of the list algebra on `𝒩 ⊗ Y`. -/
theorem slotForm_adjRight_comm (P : F.Carrier Y) (j : Fin N) (E : F.X (sort j) → Matrix Y Y ℂ)
    (hN : Carrier.Hom ((F.lineCarrier (sort j)).tensor P) P (labelAct E)) (hE : ∀ a, (E a)ᴴ = E a)
    (η : F.Tup sort → ℂ) :
    slotForm sort j E * adjRight F sort P η = adjRight F sort P η * slotForm sort j E := by
  refine frame_induction F sort (fun η => slotForm sort j E * adjRight F sort P η =
    adjRight F sort P η * slotForm sort j E) (fun i x => slotForm_adjRight_slotPoint sort P j E hN hE i x) ?_ ?_ ?_ ?_ η
  · simp only [adjRight_unit, Matrix.mul_one, Matrix.one_mul]
  · intro v w hv hw
    simp only [adjRight_addVec, Matrix.mul_add, Matrix.add_mul, hv, hw]
  · intro r v hv
    simp only [adjRight_scaleVec, Matrix.mul_smul, Matrix.smul_mul, hv]
  · intro v w hv hw
    rw [adjRight_mul, ← Matrix.mul_assoc, hw, Matrix.mul_assoc, hv, Matrix.mul_assoc]

end SlotForms

section Bundle

variable {F : CodeFamily Bool}

/-- **The two coarse codes pass each other by the exchange**: the blocks of a crossing of two different codes are the
identity on the diagonal of the labels and zero off it (true for the codes of the coarse classes of rows and of
columns, `shoreFamily_mixedLiteral`). -/
def MixedLiteral (F : CodeFamily Bool) : Prop :=
  ∀ s t : Bool, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0

/-- The sorts of the list algebra `𝒪 = 𝒞_L ⊗ 𝒞_R` with one number of each kind. -/
abbrev bundleSort : Fin 2 → Bool := ![false, true]

theorem bundleTup_ext (t t' : F.Tup bundleSort) (h0 : t 0 = t' 0) (h1 : t 1 = t' 1) : t = t' := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem frameMul_bundleSort (hM : MixedLiteral F) (Z X y : F.Tup bundleSort) :
    F.frameMul bundleSort Z (X, y) = if X = Z ∧ y = Z then 1 else 0 := by
  have h := FrameChain.rightMul_twoHead F (N := 0) bundleSort Z X (y 0) (y (Fin.succ 0))
  have hm : passageBlock (F.cross (bundleSort 1) (bundleSort 0)) (Z 1) (X 1) = if Z 1 = X 1 then 1 else 0 :=
    hM _ _ (by decide) _ _
  have hi : ∀ y' : F.Tup bundleSort, ((if y' 0 = y 0 then (1 : ℂ) else 0) *
      (if y' (Fin.succ 0) = y (Fin.succ 0) then 1 else 0)) = if y' = y then 1 else 0 := by
    intro y'
    by_cases hy : y' = y
    · subst hy; rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul]
    · rw [if_neg hy]
      by_cases h0 : y' 0 = y 0
      · have h1 : ¬ y' (Fin.succ 0) = y (Fin.succ 0) := fun h1 => hy (bundleTup_ext y' y h0 h1)
        rw [if_neg h1, mul_zero]
      · rw [if_neg h0, zero_mul]
  simp only [hi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [h]
  simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.mul_one, Fintype.sum_unique, Matrix.one_apply]
  change (if X 0 = Z 0 then (1 : ℂ) else 0) * (passageBlock (F.cross (bundleSort 1) (bundleSort 0)) (Z 1) (X 1) (Z 0)
    (y 0) * (if Z 1 = y 1 then 1 else 0)) = _
  rw [hm]
  by_cases h0 : X 0 = Z 0
  · by_cases h1 : Z 1 = X 1
    · by_cases h2 : Z 0 = y 0
      · by_cases h3 : Z 1 = y 1
        · have e1 : X = Z := bundleTup_ext X Z h0 h1.symm
          have e2 : y = Z := bundleTup_ext y Z h2.symm h3.symm
          rw [if_pos h0, if_pos h1, Matrix.one_apply, if_pos h2, if_pos h3, if_pos ⟨e1, e2⟩]; ring
        · rw [if_neg h3, mul_zero, mul_zero, if_neg fun e => h3 (by rw [e.2])]
      · rw [if_pos h1, Matrix.one_apply_ne h2, zero_mul, mul_zero, if_neg fun e => h2 (by rw [e.2])]
    · rw [if_neg h1, Matrix.zero_apply, zero_mul, mul_zero, if_neg fun e => h1 (by rw [e.1])]
  · rw [if_neg h0, zero_mul, if_neg fun e => h0 (by rw [e.1])]

/-- **In `𝒪` the left multiplication is diagonal.** -/
theorem leftMulM_bundleSort (hM : MixedLiteral F) (η : F.Tup bundleSort → ℂ) :
    leftMulM (F.frameMul bundleSort) η = Matrix.diagonal η := by
  ext k' k
  simp only [leftMulM, Matrix.of_apply, frameMul_bundleSort hM, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k']
  · by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [hb]
  · simp

theorem leftMulM_bundleSort_slotPoint_herm (hM : MixedLiteral F) (i : Fin 2) (a : F.X (bundleSort i)) :
    (leftMulM (F.frameMul bundleSort) (slotPoint F bundleSort i a))ᴴ =
      leftMulM (F.frameMul bundleSort) (slotPoint F bundleSort i a) := by
  rw [leftMulM_bundleSort hM, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply, slotPoint]
  split_ifs <;> simp

/-- **Points at numbers of different kinds commute** when the two codes pass each other by the exchange. -/
theorem slotPoint_comm_mixed (hM : MixedLiteral F) {N : ℕ} (sort : Fin N → Bool) (i j : Fin N)
    (hs : sort i ≠ sort j) (a : F.X (sort i)) (b : F.X (sort j)) :
    F.frameProd sort (slotPoint F sort i a) (slotPoint F sort j b) =
      F.frameProd sort (slotPoint F sort j b) (slotPoint F sort i a) := by
  have hij : i ≠ j := fun h => hs (h ▸ rfl)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [FrameChain.frameProd_slotPoints F sort i j h, frameProd_slotPoint_lt F sort i j h]
    funext z
    rw [hM (sort j) (sort i) (Ne.symm hs) (z j) b]
    simp only [slotPoint]
    by_cases h1 : z j = b
    · simp only [h1, if_true, Matrix.one_apply, one_mul, mul_one]
    · simp only [h1, if_false, Matrix.zero_apply, mul_zero]
  · rw [FrameChain.frameProd_slotPoints F sort j i h, frameProd_slotPoint_lt F sort j i h]
    funext z
    rw [hM (sort i) (sort j) hs (z i) a]
    simp only [slotPoint]
    by_cases h1 : z i = a
    · simp only [h1, if_true, Matrix.one_apply, mul_one]
    · simp only [h1, if_false, Matrix.zero_apply, mul_zero]

variable {L : Type} [Fintype L] [DecidableEq L]

theorem bimod_l_zero {N : ℕ} {sort : Fin N → Bool}
    (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L) : B.l 0 = 0 := by
  have h := B.l_smul 0 0
  rwa [zero_smul, zero_smul] at h

theorem bimod_l_sum {N : ℕ} {sort : Fin N → Bool} (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L)
    {ι : Type} (s : Finset ι) (f : ι → F.Tup sort → ℂ) : B.l (∑ i ∈ s, f i) = ∑ i ∈ s, B.l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bimod_l_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, B.l_add, ih]

/-- **The left action of the coarse classes of rows** on a bimodule wire over `𝒪`: `E_a = l(γ_0(e_a))`. -/
def coarseActL (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (a : F.X false) :
    Matrix L L ℂ :=
  B.l (slotPoint F bundleSort 0 a)

/-- **The left action of the coarse classes of columns** on a bimodule wire over `𝒪`: `E_b = l(γ_1(e_b))`. -/
def coarseActR (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (b : F.X true) :
    Matrix L L ℂ :=
  B.l (slotPoint F bundleSort 1 b)

/-- The basis element `e_q = γ_0(e_a) γ_1(e_b)` of `𝒪` at the pair `q = (a, b)`. -/
def bundlePoint (a : F.X false) (b : F.X true) : F.Tup bundleSort → ℂ :=
  F.frameProd bundleSort (slotPoint F bundleSort 0 a) (slotPoint F bundleSort 1 b)

variable {N : ℕ} (sort : Fin N → Bool) (l r : Fin N) (hl : sort l = false) (hr : sort r = true)

/-- **The projection `Θ_c` of the part of `𝒩 ⊗ X̲` at the place `c = (𝔩, 𝔯)`** (Lemma 15.59):
`Θ_c = ∑_{(a, b)} R_{γ_𝔩(e_a) γ_𝔯(e_b)} ⊗ l(e_{(a, b)})`, the labels of the bundle being the entries of the list at the
place. -/
def bundleTheta (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) :
    Matrix (F.Tup sort × L) (F.Tup sort × L) ℂ :=
  ∑ a : F.X (sort l), ∑ b : F.X (sort r),
    listRight F sort (place F sort l r a b) ⊗ₖ
      B.l (bundlePoint (cast (congrArg F.X hl) a) (cast (congrArg F.X hr) b))

/-- The action of the coarse classes of rows read at the number `𝔩`. -/
def thetaActL (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (a : F.X (sort l)) :
    Matrix L L ℂ :=
  coarseActL B (cast (congrArg F.X hl) a)

/-- The action of the coarse classes of columns read at the number `𝔯`. -/
def thetaActR (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (b : F.X (sort r)) :
    Matrix L L ℂ :=
  coarseActR B (cast (congrArg F.X hr) b)

variable {sort l r hl hr}
variable (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)

theorem coarseAct_comm (hM : MixedLiteral F) (a : F.X false) (b : F.X true) :
    coarseActR B b * coarseActL B a = coarseActL B a * coarseActR B b := by
  rw [coarseActR, coarseActL, ← B.l_mul, ← B.l_mul]
  congr 1
  exact (slotPoint_comm_mixed hM bundleSort 1 0 (by decide) b a)

theorem coarseActL_herm (hM : MixedLiteral F) (a : F.X false) : (coarseActL B a)ᴴ = coarseActL B a :=
  B.l_adj _ _ (leftMulM_bundleSort_slotPoint_herm hM 0 a)

theorem coarseActR_herm (hM : MixedLiteral F) (b : F.X true) : (coarseActR B b)ᴴ = coarseActR B b :=
  B.l_adj _ _ (leftMulM_bundleSort_slotPoint_herm hM 1 b)

theorem coarseActL_idem (a : F.X false) : coarseActL B a * coarseActL B a = coarseActL B a := by
  rw [coarseActL, ← B.l_mul]
  exact congrArg B.l ((listGamma_mul F bundleSort 0 a a).trans (if_pos rfl))

theorem coarseActR_idem (b : F.X true) : coarseActR B b * coarseActR B b = coarseActR B b := by
  rw [coarseActR, ← B.l_mul]
  exact congrArg B.l ((listGamma_mul F bundleSort 1 b b).trans (if_pos rfl))

theorem slotForm_herm' (j : Fin N) (E : F.X (sort j) → Matrix L L ℂ) (hE : ∀ a, (E a)ᴴ = E a) :
    (slotForm sort j E)ᴴ = slotForm sort j E := by
  rw [slotForm, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [conjTranspose_kronecker, hE]
  congr 1
  exact listRight_slotPoint_herm F sort j c

theorem bundleTheta_eq (hM : MixedLiteral F) :
    bundleTheta sort l r hl hr B = slotForm sort r (thetaActR sort r hr B) * slotForm sort l (thetaActL sort l hl B) := by
  rw [slotForm_mul_slotForm, bundleTheta, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [thetaActR, thetaActL, coarseAct_comm B hM, coarseActL, coarseActR, ← B.l_mul]
  rfl

theorem bundleTheta_factors_comm (hM : MixedLiteral F) :
    slotForm sort r (thetaActR sort r hr B) * slotForm sort l (thetaActL sort l hl B) =
      slotForm sort l (thetaActL sort l hl B) * slotForm sort r (thetaActR sort r hr B) := by
  have hs : sort l ≠ sort r := by rw [hl, hr]; decide
  rw [slotForm_mul_slotForm, slotForm_mul_slotForm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [slotPoint_comm_mixed hM sort l r hs a b, thetaActR, thetaActL, coarseAct_comm B hM]

/-- **`Θ_c` is an idempotent** (Lemma 15.59, proof). -/
theorem bundleTheta_idem (hM : MixedLiteral F) :
    bundleTheta sort l r hl hr B * bundleTheta sort l r hl hr B = bundleTheta sort l r hl hr B := by
  rw [bundleTheta_eq B hM]
  have hc := bundleTheta_factors_comm (sort := sort) (l := l) (r := r) (hl := hl) (hr := hr) B hM
  have iR := slotForm_idem sort r (Mc := thetaActR sort r hr B) fun b => coarseActR_idem B _
  have iL := slotForm_idem sort l (Mc := thetaActL sort l hl B) fun a => coarseActL_idem B _
  calc slotForm sort r (thetaActR sort r hr B) * slotForm sort l (thetaActL sort l hl B) *
        (slotForm sort r (thetaActR sort r hr B) * slotForm sort l (thetaActL sort l hl B))
      = slotForm sort r (thetaActR sort r hr B) * (slotForm sort l (thetaActL sort l hl B) *
          slotForm sort r (thetaActR sort r hr B)) * slotForm sort l (thetaActL sort l hl B) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hc]
        simp only [← Matrix.mul_assoc]
        rw [iR, Matrix.mul_assoc, iL]

/-- **`Θ_c` is self-adjoint** (Lemma 15.59, proof). -/
theorem bundleTheta_herm (hM : MixedLiteral F) :
    (bundleTheta sort l r hl hr B)ᴴ = bundleTheta sort l r hl hr B := by
  rw [bundleTheta_eq B hM, Matrix.conjTranspose_mul,
    slotForm_herm' r (thetaActR sort r hr B) fun b => coarseActR_herm B hM _,
    slotForm_herm' l (thetaActL sort l hl B) fun a => coarseActL_herm B hM _]
  exact (bundleTheta_factors_comm B hM).symm

/-- **`Θ_c` commutes with the left action of `𝒩`.** -/
theorem bundleTheta_adjLeft (hM : MixedLiteral F) (η : F.Tup sort → ℂ) :
    bundleTheta sort l r hl hr B * adjLeft F sort η = adjLeft F sort η * bundleTheta sort l r hl hr B := by
  rw [bundleTheta_eq B hM, adjLeft, Matrix.mul_assoc, ← listLeft_kron_slotForm, ← Matrix.mul_assoc,
    ← listLeft_kron_slotForm, Matrix.mul_assoc]

theorem labelAct_hom_cast (P : F.Carrier L) {s s' : Bool} (h : s' = s) (E : F.X s → Matrix L L ℂ)
    (hN : Carrier.Hom ((F.lineCarrier s).tensor P) P (labelAct E)) :
    Carrier.Hom ((F.lineCarrier s').tensor P) P (labelAct fun c => E (cast (congrArg F.X h) c)) := by
  subst h
  exact hN

/-- **`Θ_c` commutes with the right action of `𝒩`** when the two coarse label wires act naturally on the bundle,
that is, when the left actions of the coarse classes commute with their passages through the bundle (Lemma 13.21(b),
Lemma 15.59, proof). -/
theorem bundleTheta_adjRight (hM : MixedLiteral F) (P : F.Carrier L)
    (hNL : Carrier.Hom ((F.lineCarrier false).tensor P) P (labelAct (coarseActL B)))
    (hNR : Carrier.Hom ((F.lineCarrier true).tensor P) P (labelAct (coarseActR B))) (η : F.Tup sort → ℂ) :
    bundleTheta sort l r hl hr B * adjRight F sort P η = adjRight F sort P η * bundleTheta sort l r hl hr B := by
  have cL := slotForm_adjRight_comm sort P l (thetaActL sort l hl B) (labelAct_hom_cast P hl _ hNL)
    (fun a => coarseActL_herm B hM _) η
  have cR := slotForm_adjRight_comm sort P r (thetaActR sort r hr B) (labelAct_hom_cast P hr _ hNR)
    (fun b => coarseActR_herm B hM _) η
  rw [bundleTheta_eq B hM, Matrix.mul_assoc, cL, ← Matrix.mul_assoc, cR, Matrix.mul_assoc]

/-- **Lemma 15.59, the projection**: `Θ_c` is an orthogonal projection on `𝒩 ⊗ X̲` that commutes with the two actions of
`𝒩`. -/
theorem bundleTheta_projection (hM : MixedLiteral F) (P : F.Carrier L)
    (hNL : Carrier.Hom ((F.lineCarrier false).tensor P) P (labelAct (coarseActL B)))
    (hNR : Carrier.Hom ((F.lineCarrier true).tensor P) P (labelAct (coarseActR B))) :
    bundleTheta sort l r hl hr B * bundleTheta sort l r hl hr B = bundleTheta sort l r hl hr B ∧
      (bundleTheta sort l r hl hr B)ᴴ = bundleTheta sort l r hl hr B ∧
      (∀ η, bundleTheta sort l r hl hr B * adjLeft F sort η = adjLeft F sort η * bundleTheta sort l r hl hr B) ∧
      (∀ η, bundleTheta sort l r hl hr B * adjRight F sort P η =
        adjRight F sort P η * bundleTheta sort l r hl hr B) :=
  ⟨bundleTheta_idem B hM, bundleTheta_herm B hM, bundleTheta_adjLeft B hM, bundleTheta_adjRight B hM P hNL hNR⟩

end Bundle

end SymPlGH.Paper.Section15Steps
