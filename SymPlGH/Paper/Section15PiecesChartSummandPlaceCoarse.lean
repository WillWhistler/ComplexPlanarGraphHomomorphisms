module

public import SymPlGH.Paper.Section15PiecesChartSummandPlace
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Paper.Section15StepsNumberingsLemmaFull
public import SymPlGH.Paper.Section15BundlesReferencePointLiteral

/-!
# The lift at a place reads the right label through the passage, at the coarse numbering (Lemma 15.72, Step 8)

On the part `Θ_c` of `𝒩_O ⊗ X̲` at the place `c = (l, r)` of the coarse numbering, the right action of the place
projection `R_{γ_l(e_a) γ_r(e_b)}`, carried through the passage of the numbering through the bundle, is the right
action `r(e_{(a, b)})` of the point of `𝒪` on the bundle.

* `pass_rightMul`, `compPass_slotRight`: **the place projection of a number passes the bundle by the blocks of the
  code of the number**, `c (R_{γ_i(e_x)} ⊗ 1) = ∑_{x'} (1 ⊗ R_{γ_i(e_{x'})}) c (1 ⊗ B_{x' x})`;
* `coarse_pass_theta`, `coarse_theta_reads_right`: the computation on `Θ_c`, in the abstract;
* `pairEqualLabels_eq_sum`: `Δ = ∑_g (e_g ⊗ 1)(1 ⊗ e_g)`;
* `bundle_label_passes`, `bundle_right_label_eq`: **a label of `𝒪` that passes a vector of the bundle enters with
  its left label and leaves with its right label**, `∑_h l(e_h) B_{g h} = r(e_g)` (from `Δ` acting alike on the two
  sides of the lift at the first numbers, Lemma 15.45 (10a), Lemma 15.58);
* `coarseThetaReadsRight_holds`: **the lift at a place reads the right label through the passage, at the coarse
  numbering** (`CoarseThetaReadsRight`), for every bundle and every opening.

Paper: Lemma 15.72 (Step 8); Lemma 15.45 (10a); Lemma 15.58; (11c); Lemma 15.56.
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

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section PassRight

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  {ι : Type} [Fintype ι]

/-- Three sums in the reverse order. -/
theorem coarse_sum_perm {A B C Mm : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid Mm]
    (f : A → B → C → Mm) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c :=
  calc _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Entries of a product with `1 ⊗ A` on the left. -/
theorem coarse_oneKron_mul_apply {Z : Type} (A : Matrix X X ℂ) (G : Matrix (Y × X) Z ℂ) (y' : Y) (v : X) (w : Z) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ A) * G) (y', v) w = ∑ t, A v t * G (y', t) w := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Entries of a product with `1 ⊗ B` on the right. -/
theorem coarse_mul_oneKron_apply {Z : Type} (G : Matrix Z (X × Y) ℂ) (Bm : Matrix Y Y ℂ) (w : Z) (x : X) (y : Y) :
    (G * ((1 : Matrix X X ℂ) ⊗ₖ Bm)) w (x, y) = ∑ y₁, G w (x, y₁) * Bm y₁ y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entries of a product with `A ⊗ 1` on the right. -/
theorem coarse_mul_kronOne_apply {Z : Type} (G : Matrix Z (X × Y) ℂ) (A : Matrix X X ℂ) (w : Z) (x : X) (y : Y) :
    (G * (A ⊗ₖ (1 : Matrix Y Y ℂ))) w (x, y) = ∑ t, G w (t, y) * A t x := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A passage natural for the product carries a right multiplication through**: if `z` passes `e` as
`c (z ⊗ e) = ∑_b B_b e ⊗ z_b`, then `c (R_z ⊗ 1) = ∑_b (1 ⊗ R_{z_b}) c (1 ⊗ B_b)`. -/
theorem pass_rightMul
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {z : Matrix X Unit ℂ} {B : ι → Matrix Y Y ℂ} {zb : ι → Matrix X Unit ℂ}
    (hz : ∀ e : Matrix Y Unit ℂ, c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b) :
    c * ((m * insertRightUnit z) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (m * insertRightUnit (zb b))) * c * ((1 : Matrix X X ℂ) ⊗ₖ B b) := by
  have hp := Evaluation.Odd.Fine.pass_point_apply hz
  ext ⟨y', v⟩ ⟨x', y⟩
  simp only [Matrix.sum_apply, coarse_mul_oneKron_apply, coarse_oneKron_mul_apply, coarse_mul_kronOne_apply,
    CodeFamily.mul_insertRightUnit_apply]
  calc ∑ t, c (y', v) (t, y) * ∑ a, m t (x', a) * z a ()
      = ∑ a, z a () * ∑ t, c (y', v) (t, y) * m t (x', a) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, z a () * ∑ y₁, ∑ s, ∑ t, c (y₁, s) (a, y) * c (y', t) (x', y₁) * m v (t, s) := by
        simp_rw [passMul]
    _ = ∑ y₁, ∑ s, ∑ t, c (y', t) (x', y₁) * m v (t, s) * ∑ a, c (y₁, s) (a, y) * z a () := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁, ∑ b, (∑ t, (∑ s, m v (t, s) * zb b s ()) * c (y', t) (x', y₁)) * B b y₁ y := by
        simp_rw [hp]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [coarse_sum_perm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_comm

end PassRight

section Slots

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The place projection of a number passes a carrier by the blocks of the code of the number**:
`c (R_{γ_i(e_x)} ⊗ 1) = ∑_{x'} (1 ⊗ R_{γ_i(e_{x'})}) c (1 ⊗ B_{x' x})`. -/
theorem compPass_slotRight (s : σ) (x : F.X s) (i : Fin (n + 2)) :
    F.compPass P sort R.ι * (R.slotRight ⟨s, x⟩ i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ x' : F.X s, ((1 : Matrix Y Y ℂ) ⊗ₖ R.slotRight ⟨s, x'⟩ i) * F.compPass P sort R.ι *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ passageBlock (P.pass s) x' x) :=
  pass_rightMul (R.compPass_mul' P) (fun e => R.compPass_compSlotImage_code F P s x i e)

end Slots

section Assembly

variable {Kn Y Af At : Type} [Fintype Kn] [DecidableEq Kn] [Fintype Y] [DecidableEq Y] [Fintype Af] [DecidableEq Af]
  [Fintype At] [DecidableEq At]

theorem coarse_oneKron_sum {ι : Type} [Fintype ι] (f : ι → Matrix Y Y ℂ) :
    ∑ i, (1 : Matrix Kn Kn ℂ) ⊗ₖ f i = (1 : Matrix Kn Kn ℂ) ⊗ₖ ∑ i, f i := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

variable (P : Matrix (Y × Kn) (Kn × Y) ℂ) (fR : Af → Matrix Kn Kn ℂ) (tR : At → Matrix Kn Kn ℂ)
  (Bf : Af → Af → Matrix Y Y ℂ) (Bt : At → At → Matrix Y Y ℂ) (lv rv : Af → At → Matrix Y Y ℂ)

/-- The projection `∑_{(a, b)} R_{(a, b)} ⊗ l(e_{(a, b)})` of the place, in the abstract. -/
abbrev coarseTheta : Matrix (Kn × Y) (Kn × Y) ℂ := ∑ a, ∑ b, (tR b * fR a) ⊗ₖ lv a b

/-- **The passage of the part at a place**: with the two place projections passing by the blocks `B^f`, `B^t`, and
`∑_h B^t B^f l(e_h) = r(e_g)`, `P Θ = ∑_g (1 ⊗ R_g) P (1 ⊗ r(e_g))`. -/
theorem coarse_pass_theta
    (hpf : ∀ x, P * (fR x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ x', ((1 : Matrix Y Y ℂ) ⊗ₖ fR x') * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ Bf x' x))
    (hpt : ∀ x, P * (tR x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ x', ((1 : Matrix Y Y ℂ) ⊗ₖ tR x') * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ Bt x' x))
    (hft : ∀ x y, fR x * tR y = tR y * fR x)
    (hE : ∀ a b, ∑ a', ∑ b', Bt b b' * Bf a a' * lv a' b' = rv a b) :
    P * coarseTheta fR tR lv =
      ∑ a, ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (fR a * tR b)) * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) := by
  have term : ∀ a' b', P * ((tR b' * fR a') ⊗ₖ lv a' b') = ∑ a'', ∑ b'',
      ((1 : Matrix Y Y ℂ) ⊗ₖ (fR a'' * tR b'')) * P *
        ((1 : Matrix Kn Kn ℂ) ⊗ₖ (Bt b'' b' * Bf a'' a' * lv a' b')) := by
    intro a' b'
    have hk : (tR b' * fR a') ⊗ₖ lv a' b' = (fR a' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((tR b' ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix Kn Kn ℂ) ⊗ₖ lv a' b')) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, hft]
    rw [hk, ← Matrix.mul_assoc, hpf, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    have hm : (1 : Matrix Kn Kn ℂ) ⊗ₖ Bf a'' a' * ((tR b' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Kn Kn ℂ) ⊗ₖ lv a' b')) =
        (tR b' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Kn Kn ℂ) ⊗ₖ (Bf a'' a' * lv a' b')) := by
      simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, hpt, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b'' _ => ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ fR a''), ← mul_kronecker_mul, Matrix.one_mul,
      ← mul_kronecker_mul, Matrix.one_mul]
  rw [coarseTheta]
  simp only [Matrix.mul_sum, term]
  rw [finset_sum4_reorder]
  refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => ?_
  simp only [← Matrix.mul_sum, coarse_oneKron_sum, hE]

/-- **The part at a place reads the right label through the passage**, in the abstract: under the hypotheses of
`coarse_pass_theta`, with the place projections orthogonal self-adjoint idempotents, the right actions `r(e_g)`
orthogonal, and the two actions self-adjoint and commuting, `Θ P^* (1 ⊗ R_{(a, b)}) P = Θ (1 ⊗ r(e_{(a, b)}))`. -/
theorem coarse_theta_reads_right (hP : Pᴴ * P = 1)
    (hpf : ∀ x, P * (fR x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ x', ((1 : Matrix Y Y ℂ) ⊗ₖ fR x') * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ Bf x' x))
    (hpt : ∀ x, P * (tR x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ x', ((1 : Matrix Y Y ℂ) ⊗ₖ tR x') * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ Bt x' x))
    (hft : ∀ x y, fR x * tR y = tR y * fR x)
    (hff : ∀ x x', fR x * fR x' = if x = x' then fR x else 0)
    (htt : ∀ y y', tR y * tR y' = if y = y' then tR y else 0)
    (hfh : ∀ x, (fR x)ᴴ = fR x) (hth : ∀ y, (tR y)ᴴ = tR y)
    (hrr : ∀ a b a' b', rv a' b' * rv a b = if a' = a ∧ b' = b then rv a b else 0)
    (hlr : ∀ a b a' b', lv a b * rv a' b' = rv a' b' * lv a b)
    (hlh : ∀ a b, (lv a b)ᴴ = lv a b) (hrh : ∀ a b, (rv a b)ᴴ = rv a b)
    (hE : ∀ a b, ∑ a', ∑ b', Bt b b' * Bf a a' * lv a' b' = rv a b) (a : Af) (b : At) :
    coarseTheta fR tR lv * (Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * P) =
      coarseTheta fR tR lv * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) := by
  have hPT := coarse_pass_theta P fR tR Bf Bt lv rv hpf hpt hft hE
  have hSS : ∀ a'' b'', (tR b * fR a) * (fR a'' * tR b'') = if a = a'' ∧ b = b'' then tR b * fR a else 0 := by
    intro a'' b''
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fR a), hff]
    by_cases ha : a = a''
    · subst ha
      rw [if_pos rfl, hft, ← Matrix.mul_assoc, htt]
      by_cases hb : b = b''
      · subst hb; rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
      · rw [if_neg hb, if_neg (fun h => hb h.2), Matrix.zero_mul]
    · rw [if_neg ha, if_neg (fun h => ha h.1), Matrix.zero_mul, Matrix.mul_zero]
  -- the place projection passes the part at the place as the right label
  have hleft : ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * (P * coarseTheta fR tR lv) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) := by
    rw [hPT, Matrix.mul_sum]
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hSS]
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => by
        rw [if_neg (fun h => ha' h.1.symm)]; simp) (by simp),
      Finset.sum_eq_single b (fun b' _ hb' => by rw [if_neg (fun h => hb' h.2.symm)]; simp) (by simp),
      if_pos ⟨rfl, rfl⟩]
  have hright : P * coarseTheta fR tR lv * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * (P * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b)) := by
    rw [hPT, Matrix.sum_mul]
    simp only [Matrix.sum_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hrr]
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => by
        rw [if_neg (fun h => ha' h.1)]; simp) (by simp),
      Finset.sum_eq_single b (fun b' _ hb' => by rw [if_neg (fun h => hb' h.2)]; simp) (by simp),
      if_pos ⟨rfl, rfl⟩, hft]
  have hmid : Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * P * coarseTheta fR tR lv =
      coarseTheta fR tR lv * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) := by
    calc Pᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * P * coarseTheta fR tR lv
        = Pᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ (tR b * fR a)) * (P * coarseTheta fR tR lv)) := by
          simp only [Matrix.mul_assoc]
      _ = Pᴴ * (P * coarseTheta fR tR lv * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b)) := by
          rw [hleft, hright, Matrix.mul_assoc]
      _ = _ := by simp only [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hTh : (coarseTheta fR tR lv)ᴴ = coarseTheta fR tR lv := by
    simp only [coarseTheta, Matrix.conjTranspose_sum, conjTranspose_kronecker, Matrix.conjTranspose_mul, hfh, hth,
      hlh, hft]
  have hSh : (tR b * fR a)ᴴ = tR b * fR a := by rw [Matrix.conjTranspose_mul, hfh, hth, hft]
  have hcomm : ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) * coarseTheta fR tR lv =
      coarseTheta fR tR lv * ((1 : Matrix Kn Kn ℂ) ⊗ₖ rv a b) := by
    simp only [coarseTheta, Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hlr]
  have h := congrArg Matrix.conjTranspose hmid
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_kronecker,
    Matrix.conjTranspose_one, hSh, hTh, hrh, Matrix.mul_assoc] at h
  rw [← hcomm, ← h]
  simp only [Matrix.mul_assoc]

end Assembly

section Wires

variable {G : Type} [Fintype G] {m : Matrix G (G × G) ℂ} {u : G → ℂ} {L : Type} [Fintype L] [DecidableEq L]

theorem coarse_bim_l_sum (Bw : BimoduleWire m u L) {ι : Type} (s : Finset ι) (f : ι → G → ℂ) :
    Bw.l (∑ i ∈ s, f i) = ∑ i ∈ s, Bw.l (f i) := by
  classical
  have h0 : Bw.l 0 = 0 := by have h := Bw.l_smul 0 0; rwa [zero_smul, zero_smul] at h
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Bw.l_add, ih]

theorem coarse_bim_r_sum (Bw : BimoduleWire m u L) {ι : Type} (s : Finset ι) (f : ι → G → ℂ) :
    Bw.r (∑ i ∈ s, f i) = ∑ i ∈ s, Bw.r (f i) := by
  classical
  have h0 : Bw.r 0 = 0 := by have h := Bw.r_smul 0 0; rwa [zero_smul, zero_smul] at h
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Bw.r_add, ih]

end Wires


section Alike

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]

include hM in
/-- **A point of `𝒪` crosses itself fixing the copy**, read at the outgoing point:
`tailCross(w, g; g, g) = [w = g]`. -/
theorem tailCross_diag (w g : F.Tup bundleSort) :
    F.tailCross bundleSort bundleSort w g g g = if w = g then 1 else 0 := by
  have e : ∀ (s : Bool) (p w₀ : F.X s), passageBlock (F.cross s s) p p w₀ p = if w₀ = p then 1 else 0 := by
    intro s p w₀
    have hh := congrFun (congrFun ((F.magic s s).hermitian p p).eq w₀) p
    rw [Matrix.conjTranspose_apply] at hh
    rw [← hh]
    change star (passageBlock (F.cross s s) p p p w₀) = _
    rw [passageBlock_self_diag F s p p w₀]
    by_cases h : w₀ = p <;> simp [h]
  rw [tailCross_bundle_bundle hM, e, e]
  by_cases h : w = g
  · subst h; simp
  · rw [if_neg h]
    by_cases h0 : w 0 = g 0
    · rw [if_neg (fun h1 => h (bundleTup_ext _ _ h0 h1)), mul_zero]
    · rw [if_neg h0, zero_mul]

include hM in
/-- **The diagonal block of `l(Δ) = r(Δ)` on the lift over `𝒪 ⊗ 𝒪'`**: if
`∑_g (l(e_g) ⊗ 1) λ_τ(e_g) = ∑_g (1 ⊗ R_{e_g}) ρ_r(e_g)`, with `λ_τ` the left action through the passage `τ` and `ρ_r`
the right action through the further lists, then `∑_h l(e_h) τ_{g h} = r(e_g)`. -/
theorem label_passes_of_alike (lB rB : (F.Tup bundleSort → ℂ) → Matrix L L ℂ)
    (τ : Matrix (L × F.Tup bundleSort) (F.Tup bundleSort × L) ℂ)
    (h : ∑ g : F.Tup bundleSort, (lB (Pi.single g 1) ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ)) *
        passLeftAct (F.frameMul bundleSort) τ (Pi.single g 1) =
      ∑ g : F.Tup bundleSort, ((1 : Matrix L L ℂ) ⊗ₖ listRight F bundleSort (Pi.single g 1)) *
        passRightAct F bundleSort bundleSort rB (Pi.single g 1))
    (g : F.Tup bundleSort) :
    ∑ h, lB (Pi.single h 1) * passageBlock τ g h = rB (Pi.single g 1) := by
  ext y' y
  have e := congrFun (congrFun h (y', g)) (y, g)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, passLeftAct, passRightAct, Matrix.of_apply, frameMul_bundleSort hM, listRight, Evaluation.Odd.Structure.rightMulM,
    Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and] at e
  simp only [tailCross_diag hM, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at e
  rw [← e]
  simp only [Matrix.sum_apply, Matrix.mul_apply, passageBlock]

end Alike

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Paper.Section15Steps.Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- `Δ` as a function: `1` where the two pairs of labels agree. -/
theorem pairEqualLabels_apply (z : (shoreFamily M).Tup bundleSort4) : pairEqualLabels M z = pairEqualDiag M z := by
  have h := congrFun (frameProd_unit_left_any (F := shoreFamily M) bundleSort4 (pairEqualLabels M)) z
  rw [← h]
  have hd := fun x => congrFun (congrFun (listRight_pairEqualLabels M) z) x
  simp only [listRight, rightMulM, Matrix.of_apply, Matrix.diagonal_apply] at hd
  simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one, hd, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **`Δ` is the sum of the products of a point of `𝒪` with the same point of `𝒪'`**:
`Δ = ∑_g (e_g ⊗ 1)(1 ⊗ e_g)`. -/
theorem pairEqualLabels_eq_sum :
    pairEqualLabels M = ∑ g : (shoreFamily M).Tup bundleSort, (shoreFamily M).frameProd bundleSort4
      ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single g 1))
      (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single g 1)) := by
  simp only [frameProd_appendedConst_tailVec]
  funext z
  rw [pairEqualLabels_apply]
  simp only [Finset.sum_apply, Pi.single_apply]
  obtain ⟨a, b, rfl⟩ : ∃ a b, z = (shoreFamily M).tupJoin bundleSort bundleSort a b :=
    ⟨_, _, ((shoreFamily M).tupJoin_tupSplit bundleSort bundleSort z).symm⟩
  simp only [pairEqualDiag, (shoreFamily M).tupSplit_tupJoin]
  have hj : ∀ g, ((shoreFamily M).tupJoin bundleSort bundleSort a b = (shoreFamily M).tupJoin bundleSort bundleSort g g)
      ↔ a = g ∧ b = g := by
    intro g
    constructor
    · intro h
      have e := congrArg ((shoreFamily M).tupSplit bundleSort bundleSort) h
      rw [(shoreFamily M).tupSplit_tupJoin, (shoreFamily M).tupSplit_tupJoin, Prod.mk.injEq] at e
      exact e
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [hj]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_eq_single a (fun g _ hg => if_neg fun h => hg h.1.symm) (by simp), if_pos ⟨rfl, rfl⟩]
  · rw [if_neg hab, Finset.sum_eq_zero fun g _ => if_neg fun h => hab (h.1.trans h.2.symm)]

include lxfer in
/-- **A label of `𝒪` that passes a vector of the bundle enters with its left label and leaves with its right label**
(the print, Step 8; Lemma 15.45 (10a), Lemma 15.58): read through the longer lift, `Δ` acts alike on the two sides
of `X^♮₁`, and on the diagonal block at `g` this is `∑_h l(e_h) B_{g h} = r(e_g)`, with `B_{g h}` the blocks of the
passage of `𝒪` through the bundle. -/
theorem bundle_label_passes
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (g : (shoreFamily M).Tup bundleSort) :
    ∑ h, (show Matrix B.L B.L ℂ from B.base.Λ.bim.l (Pi.single h 1)) * passageBlock ((shoreFamily M).framePassage
        (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort) g h =
      (show Matrix B.L B.L ℂ from B.base.Λ.bim.r (Pi.single g 1)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have ha1 := bundleFirst_equalLabels_alike M xfer roots conj keep positive d lxfer hpc B
  obtain ⟨hrt, hlt, hla, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  have hτ := bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  rw [pairEqualLabels_eq_sum, coarse_bim_l_sum, coarse_bim_r_sum] at ha1
  have hl : ∀ g : (shoreFamily M).Tup bundleSort, B.first.Λ.bim.l ((shoreFamily M).frameProd bundleSort4
      ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single g 1))
      (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single g 1))) =
      ((show Matrix B.L B.L ℂ from B.base.Λ.bim.l (Pi.single g 1)) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *
        passLeftAct ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).framePassage
          (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort) (Pi.single g 1) := by
    intro g
    rw [← prodVec_eq_frameProd, B.first.Λ.bim.l_mul, hla, hlt, hτ]
  have hr : ∀ g : (shoreFamily M).Tup bundleSort, B.first.Λ.bim.r ((shoreFamily M).frameProd bundleSort4
      ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single g 1))
      (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single g 1))) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ listRight (shoreFamily M) bundleSort (Pi.single g 1)) *
        passRightAct (shoreFamily M) bundleSort bundleSort (fun η => show Matrix B.L B.L ℂ from B.base.Λ.bim.r η)
          (Pi.single g 1) := by
    intro g
    rw [← prodVec_eq_frameProd, B.first.Λ.bim.r_mul, hra, hrt]
  rw [Finset.sum_congr rfl fun g _ => hl g, Finset.sum_congr rfl fun g _ => hr g] at ha1
  exact label_passes_of_alike hM _ _ _ ha1 g


include lxfer in
/-- **The passing labels read the right label** (the adjoint form of `bundle_label_passes`, at the point
`(a, b)` of `𝒪`): `∑_{(a', b')} B^t_{b b'} B^f_{a a'} l(e_{(a', b')}) = r(e_{(a, b)})`. -/
theorem bundle_right_label_eq
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (a : (shoreFamily M).X false) (b : (shoreFamily M).X true) :
    ∑ a', ∑ b', passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass true) b b' *
        passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass false) a a' *
        (show Matrix B.L B.L ℂ from B.base.Λ.bim.l (bundlePoint a' b')) =
      (show Matrix B.L B.L ℂ from B.base.Λ.bim.r (bundlePoint a b)) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have h := bundle_label_passes M xfer roots conj keep positive d lxfer hpc B (bundleMk a b)
  have hlh : ∀ q, (show Matrix B.L B.L ℂ from B.base.Λ.bim.l (Pi.single q 1))ᴴ = B.base.Λ.bim.l (Pi.single q 1) :=
    fun q => bimod_l_point_herm hM B.base.Λ.bim q
  have hrh : ∀ q, (show Matrix B.L B.L ℂ from B.base.Λ.bim.r (Pi.single q 1))ᴴ = B.base.Λ.bim.r (Pi.single q 1) :=
    fun q => bimod_r_point_herm hM B.base.Λ.bim q
  have hb : ∀ (s : Bool) x x', (passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass s) x x')ᴴ =
      passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass s) x x' :=
    fun s x x' => (((bundleCodeCarrier M xfer roots conj keep positive d B).magic s).hermitian x x').eq
  calc _ = ∑ a', ∑ b', ((show Matrix B.L B.L ℂ from B.base.Λ.bim.l (Pi.single (bundleMk a' b') 1)) *
        passageBlock ((shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort)
          (bundleMk a b) (bundleMk a' b'))ᴴ := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [passageBlock_framePassage_pair, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hlh, hb, hb,
          bundlePoint_single]
        rfl
    _ = (∑ q, (show Matrix B.L B.L ℂ from B.base.Λ.bim.l (Pi.single q 1)) *
        passageBlock ((shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort)
          (bundleMk a b) q)ᴴ := by
        rw [Matrix.conjTranspose_sum, ← sum_bundleMk]
    _ = _ := by rw [h, hrh, bundlePoint_single]

include lxfer in
/-- **The lift at a place reads the right label through the passage, at the coarse numbering**
(`CoarseThetaReadsRight`; the print, Step 8; Lemma 15.45 (10a), Lemma 15.58; (15.bundleplace)): for every bundle and
every opening, on the part `Θ_c` of `𝒩_O ⊗ X̲` at the place `c = (l, r)`, the place projection
`R_{γ_l(e_a) γ_r(e_b)}`, carried through the passage of the numbering through `X̲`, acts as `r(e_{(a, b)})`. -/
theorem coarseThetaReadsRight_holds (O : OuterOpening (shoreFamily M))
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    CoarseThetaReadsRight M xfer roots conj keep positive d hpc O B := by
  intro l r a b _ _
  have hM := shoreFamily_mixedLiteral (M := M)
  have hr0 : B.base.Λ.bim.r 0 = 0 := by
    have h := B.base.Λ.bim.r_smul 0 0; rwa [zero_smul, zero_smul] at h
  have hff : ∀ (s : Bool) (i : Fin (O.n + 2)) (x x' : (shoreFamily M).X s),
      O.res.slotRight ⟨s, x⟩ i * O.res.slotRight ⟨s, x'⟩ i = if x = x' then O.res.slotRight ⟨s, x⟩ i else 0 := by
    intro s i x x'
    by_cases h : x = x'
    · subst h; rw [if_pos rfl, slotRight_idem]
    · rw [if_neg h]
      exact slotRight_mul_ne O.res i (fun e => h (eq_of_heq (Sigma.mk.inj e).2))
  exact coarse_theta_reads_right ((shoreFamily M).compPass (bundleCodeCarrier M xfer roots conj keep positive d B)
      O.sort O.res.ι)
    (fun x => O.res.slotRight ⟨false, x⟩ l) (fun y => O.res.slotRight ⟨true, y⟩ r)
    (fun x' x => passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass false) x' x)
    (fun y' y => passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass true) y' y)
    (fun a b => show Matrix B.L B.L ℂ from B.base.Λ.bim.l (bundlePoint a b))
    (fun a b => show Matrix B.L B.L ℂ from B.base.Λ.bim.r (bundlePoint a b))
    (O.res.compPass_unitary' _).1
    (fun x => compPass_slotRight O.res _ false x l) (fun y => compPass_slotRight O.res _ true y r)
    (fun x y => slotRight_comm_mixed O.res hM x y l r)
    (hff false l) (hff true r)
    (fun x => O.res.slotRight_herm _ _) (fun y => O.res.slotRight_herm _ _)
    (fun a b a' b' => by
      change B.base.Λ.bim.r (bundlePoint a' b') * B.base.Λ.bim.r (bundlePoint a b) = _
      rw [← B.base.Λ.bim.r_mul, prodVec_eq_frameProd, bundlePoint_mul hM]
      by_cases h : a' = a ∧ b' = b
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, hr0])
    (fun a b a' b' => B.base.Λ.bim.comm _ _)
    (fun a b => by rw [bundlePoint_single]; exact bimod_l_point_herm hM B.base.Λ.bim _)
    (fun a b => by rw [bundlePoint_single]; exact bimod_r_point_herm hM B.base.Λ.bim _)
    (bundle_right_label_eq M xfer roots conj keep positive d lxfer hpc B) a b

end Bundle

end SymPlGH.Paper.Section15Steps
