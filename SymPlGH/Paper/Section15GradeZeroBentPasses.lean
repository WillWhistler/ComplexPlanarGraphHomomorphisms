module

public import SymPlGH.Paper.Section15GradeZeroLetterShift
public import SymPlGH.Paper.Section15GradeZeroNeutralFinish
public import SymPlGH.Paper.Section15GradeZeroNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "total grade zero": the part of grade zero passes the bent vector

At a component of the fine opening the numbered parts of total grade zero of a string `X` of one side and their
duals, compressed to the component, are `1 ⊗ P_X` (Lemma 15.30); the string shifts the index by its total grade
(`string_shift_cut`, every letter shifting the index by `letterShiftAt_all`). So `S^X_{0,e} P_X = [e = 0] P_X`
(`stringShift_gradeZero`), and by (15.reader) the part of grade zero passes the bent vector of `v v^*`
(`bentPasses_of_side`). With (15.keeps) this gives Lemma 15.31 for the strings of one side
(`fineNeutral_oneSide`).

* `compressY W M = (Wᴴ ⊗ 1) M (W ⊗ 1)`, `compressY_gradeSumM`: the compression of the numbered parts.
* `numParts_compress`: the numbered parts of total grade zero on the component are `1 ⊗ P_X`.
* `stringShift_gradeZero`: `S^X_{0,e} P_X = [e = 0] P_X`.
* `bentPasses_of_side`: `R_X (x ⊗ E_v) = E_v ⊗ x` for `x` in the part of grade zero, `v` realisable.
* `fineNeutral_oneSide`: (15.keeps) and (15.neutral) for the strings of one side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  {K r Y : Type} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y]

/-- The compression `(Wᴴ ⊗ 1) M (W ⊗ 1)` to the coordinates `W`. -/
def compressY (W : Matrix K r ℂ) (M : Matrix (K × Y) (K × Y) ℂ) : Matrix (r × Y) (r × Y) ℂ :=
  (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (W ⊗ₖ (1 : Matrix Y Y ℂ))

variable (W : Matrix K r ℂ) (hW : Wᴴ * W = 1)

theorem compressY_kron (U : Matrix K K ℂ) (R : Matrix Y Y ℂ) : compressY W (U ⊗ₖ R) = (Wᴴ * U * W) ⊗ₖ R := by
  unfold compressY
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem compressY_sum {α : Type} (s : Finset α) (M : α → Matrix (K × Y) (K × Y) ℂ) :
    compressY W (∑ a ∈ s, M a) = ∑ a ∈ s, compressY W (M a) := by
  unfold compressY
  rw [Matrix.mul_sum, Matrix.sum_mul]

include hW in
theorem compressY_one : compressY W (1 : Matrix (K × Y) (K × Y) ℂ) = 1 := by
  unfold compressY
  rw [Matrix.mul_one, ← mul_kronecker_mul, hW, Matrix.mul_one, Matrix.one_kronecker_one]

theorem compressY_zero : compressY W (0 : Matrix (K × Y) (K × Y) ℂ) = 0 := by
  unfold compressY
  rw [Matrix.mul_zero, Matrix.zero_mul]

include hW in
theorem compressY_mul (A B : Matrix (K × Y) (K × Y) ℂ)
    (hB : ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * B = B * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    compressY W (A * B) = compressY W A * compressY W B := by
  unfold compressY
  have e1 : (W ⊗ₖ (1 : Matrix Y Y ℂ)) * (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = (W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (W ⊗ₖ (1 : Matrix Y Y ℂ)) = W ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hW, Matrix.mul_one, Matrix.mul_one]
  calc (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (A * B) * (W ⊗ₖ (1 : Matrix Y Y ℂ))
      = (Wᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * A * (B * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (W ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.mul_assoc B, e2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hB, ← e1]; simp only [Matrix.mul_assoc]

/-- The numbered part of a letter commutes with the projection `W Wᴴ` of the coordinates. -/
theorem numLetter_comm (u : ι → κ → Matrix K K ℂ) (hu : ∀ γ x, (W * Wᴴ) * u γ x = u γ x * (W * Wᴴ))
    (R : κ → Matrix Y Y ℂ) (h : ι) :
    ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * numLetter u R h = numLetter u R h * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold numLetter
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hu, Matrix.one_mul, Matrix.mul_one]

theorem gradeSumM_comm (u : ι → κ → Matrix K K ℂ) (hu : ∀ γ x, (W * Wᴴ) * u γ x = u γ x * (W * Wᴴ)) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (F : ι → Matrix (K × Y) (K × Y) ℂ),
      (∀ g, ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F g = F g * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) →
      ∀ γ, ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * gradeSumM u w F γ =
        gradeSumM u w F γ * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))
  | [], _, hF, γ => hF γ
  | l :: w, F, hF, γ => by
    refine gradeSumM_comm u hu w _ (fun g => ?_) γ
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Matrix.mul_assoc, numLetter_comm W u hu, Matrix.mul_assoc, hF, Matrix.mul_assoc]

include hW in
/-- **The compression of the numbered parts** to the coordinates `W` of a projection commuting with the
numbers: the numbered parts of the compressed numbers. -/
theorem compressY_gradeSumM (u : ι → κ → Matrix K K ℂ) (hu : ∀ γ x, (W * Wᴴ) * u γ x = u γ x * (W * Wᴴ)) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (F : ι → Matrix (K × Y) (K × Y) ℂ),
      (∀ g, ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F g = F g * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) →
      ∀ γ, compressY W (gradeSumM u w F γ) =
        gradeSumM (fun γ x => Wᴴ * u γ x * W) w (fun g => compressY W (F g)) γ
  | [], _, _, _ => rfl
  | l :: w, F, hF, γ => by
    have hF' : ∀ g, ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (∑ h, numLetter u l.2 h * F (if l.1 then g + h else g - h)) =
        (∑ h, numLetter u l.2 h * F (if l.1 then g + h else g - h)) * ((W * Wᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      intro g
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mul_assoc, numLetter_comm W u hu, Matrix.mul_assoc, hF, Matrix.mul_assoc]
    show compressY W (gradeSumM u w _ γ) = gradeSumM _ w _ γ
    rw [compressY_gradeSumM u hu w _ hF' γ]
    congr 1
    funext g
    rw [compressY_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [compressY_mul W hW _ _ (hF _)]
    congr 1
    unfold numLetter
    rw [compressY_sum]
    exact Finset.sum_congr rfl fun x _ => compressY_kron W _ _

end Compress

section Cut

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- A component has a coordinate. -/
theorem cut_r_pos : 0 < c.r := by
  have h := c.hk
  by_contra h0
  have hr0 : c.r = 0 := by omega
  have hsub : Subsingleton (cornerAlg c.hV) := by
    constructor
    intro x y
    apply Subtype.ext
    ext i j
    exact (Fin.cast hr0 i).elim0
  have := Module.finrank_eq_card_basis (cornerRefFrobenius c.hV).basis
  rw [Module.finrank_zero_of_subsingleton, Fintype.card_fin] at this
  omega

/-- The number of the label `0` is `0` on the component: `u(g, 0) = [g = 0]`. -/
theorem cutU_col_root (g : CutNum c b) : cutU c b g (d.root b) = if g = 0 then 1 else 0 := by
  by_cases hg : g = 0
  · subst hg; rw [if_pos rfl, cutU_zero]
  · rw [if_neg hg]
    have h := (cutU_magic c b).col_mul g 0 (d.root b)
    rw [cutU_zero, Matrix.mul_one, if_neg hg] at h
    exact h

theorem numParts_comm (δs : List Bool) (γ : CutNum c b) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) *
        numParts c b δs γ =
      numParts c b δs γ *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) := by
  unfold numParts
  refine gradeSumM_comm c.V (cutΓ c b) (fun γ x => cutΓ_comm c b γ x) _ _ (fun g => ?_) γ
  split_ifs
  · rw [Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The numbered parts of total grade zero on the component are `1 ⊗ P_X`** (Lemma 15.30). -/
theorem numParts_compress (δs : List Bool) :
    compressY c.V (numParts c b δs 0) =
      (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ gradeZeroProj d (sideString b δs) := by
  unfold numParts
  rw [compressY_gradeSumM c.V c.hV.iso (cutΓ c b) (fun γ x => cutΓ_comm c b γ x) _ _ (fun g => by
    split_ifs
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.mul_zero, Matrix.zero_mul]) 0, ← numbered_gradeZeroProj c b δs]
  congr 1
  funext g
  rw [cutU_col_root]
  split_ifs
  · rw [compressY_one c.V c.hV.iso, Matrix.one_kronecker_one]
  · rw [compressY_zero, Matrix.zero_kronecker]

/-- **The shift of a string at the label `0` fixes its part of grade zero**: `S^X_{0,e} P_X = [e = 0] P_X`. -/
theorem stringShift_gradeZero (δs : List Bool) (e : Fin (fineCount d b)) :
    stringShift d b δs (d.root b) e * gradeZeroProj d (sideString b δs) =
      if e = d.root b then gradeZeroProj d (sideString b δs) else 0 := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have h := string_shift_cut c b (letterShiftAt_all c b) δs 0 e
  have hc := congrArg (compressY c.V) h
  have hP : ∀ M : Matrix (Fin c.k × stringWire d (sideString b δs)) (Fin c.k × stringWire d (sideString b δs)) ℂ,
      compressY c.V (cutPk c (sideString b δs) * M) = compressY c.V M := by
    intro M
    have e : (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) =
        c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ) := by
      rw [← mul_kronecker_mul, ← Matrix.mul_assoc, c.hV.iso, Matrix.one_mul, Matrix.mul_one]
    unfold compressY cutPk
    rw [← Matrix.mul_assoc (c.Vᴴ ⊗ₖ _), e]
  have hu0 : c.Vᴴ * cutΓ c b 0 e * c.V = if e = d.root b then 1 else 0 :=
    (cutU_magic c b).zero_row (cutU_zero c b) e
  rw [hP, hP, compressY_mul c.V c.hV.iso _ _ (numParts_comm c b δs 0),
    compressY_mul c.V c.hV.iso _ _ (numParts_comm c b δs 0), numParts_compress, compressY_kron, compressY_kron,
    Matrix.mul_one, c.hV.iso, hu0, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hc
  have hr := cut_r_pos c
  by_cases he : e = d.root b
  · rw [if_pos he] at hc ⊢
    ext a a'
    have := congrFun (congrFun hc (⟨0, hr⟩, a)) (⟨0, hr⟩, a')
    simpa [kroneckerMap_apply] using this
  · rw [if_neg he] at hc ⊢
    rw [Matrix.zero_kronecker] at hc
    ext a a'
    have := congrFun (congrFun hc (⟨0, hr⟩, a)) (⟨0, hr⟩, a')
    simpa [kroneckerMap_apply] using this

/-- **The step "total grade zero"** (Lemma 15.31): for a realisable nonzero vector `v` of a wire that the fine
classes of the sides `B` pass and a string of a side `b ∈ B` and their duals, the part of grade zero passes the bent vector of
`v v^*`: `R_X (x ⊗ E_v) = E_v ⊗ x` for `x` in the part of grade zero. -/
theorem FineSidesWire.bentPasses_of_side {B : Bool → Prop} (W : FineSidesWire d B) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart)
    (b : Bool) (hb : B b) (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b) (Pz : GradeZeroString d L) :
    W.BentPasses v L Pz := by
  obtain ⟨δ, rfl⟩ := exists_duals_of_side b L hL
  obtain ⟨Z, hZ0, -, -, hread⟩ := W.string_reader b hb hv real
  have hPS : ∀ e, stringShift d b δ (d.root b) e * Pz.P = if e = d.root b then Pz.P else 0 := by
    intro e
    rw [Pz.eq]
    exact stringShift_gradeZero b δ e
  have hn := W.norm_sq_ne_zero hv
  have hl : ∀ i j, W.lineProj v i j = (∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) (i, j) := by
    intro i j
    simp [FineSidesWire.lineProj, Matrix.mul_apply, bentVec, lineRankOne, Matrix.conjTranspose_apply]
  intro w x' x
  have h := congrFun (hread δ (fun x₀ => Pz.P x₀ x)) (w, x')
  have hR : ∀ e, (stringShift d b δ (d.root b) e *ᵥ fun x₀ => Pz.P x₀ x) x' =
      if e = d.root b then Pz.P x' x else 0 := by
    intro e
    have := congrFun (congrFun (hPS e) x') x
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct, this]
    split_ifs <;> rfl
  simp only [hR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hZ0] at h
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
  simp only [hl] at h
  apply mul_left_cancel₀ (inv_ne_zero hn)
  calc (∑ t, star (v t) * v t)⁻¹ * ∑ x₀, (∑ s, objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
          (stringPass d W.mate (δ.map fun du => (b, du))) (w, x') (x₀, s) * bentVec (lineRankOne v) s) * Pz.P x₀ x
      = ∑ x₀, ∑ s, objectPassPair (stringPass d W.pass (δ.map fun du => (b, du)))
          (stringPass d W.mate (δ.map fun du => (b, du))) (w, x') (x₀, s) *
            (Pz.P x₀ x * ((∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = (∑ t, star (v t) * v t)⁻¹ * bentVec (lineRankOne v) w * Pz.P x' x := h
    _ = _ := by ring

/-- **Lemma 15.31 for the strings of one side**, for a wire `T` that the fine classes of the sides `B` pass and a
side `b ∈ B` (the first sentence of Lemma 15.31 at `B = {b}`): if `T` has a nonzero
vector transparent for the passage of the side `b` and `v` is a realisable nonzero vector of `T`, then for every
string of fine classes of that side and their duals, (15.keeps) and (15.neutral) hold for its part of grade
zero. -/
theorem FineSidesWire.fineNeutral_oneSide {B : Bool → Prop} (W : FineSidesWire d B) (v : W.Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart)
    (hv : v ≠ 0) (b : Bool) (hb : B b) (ht : ∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀)
    (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v := by
  obtain ⟨t₀, ht₀, htr⟩ := ht
  exact W.keeps_neutral_of_bentPasses L (fun l hl => by rw [hL l hl]; exact hb) Pz ht₀
    (fun l hl => by rw [hL l hl]; exact htr) hv (W.bentPasses_of_side hv real b hb L hL Pz)

/-- **The step "total grade zero"** (Lemma 15.31) for a wire that the fine classes pass
(`FineSidesWire.bentPasses_of_side`). -/
theorem bentPasses_of_side (W : FinePassedWire d) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart)
    (b : Bool) (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b) (Pz : GradeZeroString d L) :
    BentPasses W v L Pz :=
  W.toSides.bentPasses_of_side hv real b trivial L hL Pz

/-- **Lemma 15.31 for the strings of one side** (the first half of `FineNeutralPrinted`), for a wire that the fine
classes of both sides pass (`FineSidesWire.fineNeutral_oneSide`). -/
theorem fineNeutral_oneSide (W : FinePassedWire d) (v : W.Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart)
    (hv : v ≠ 0) (b : Bool) (ht : ∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀)
    (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v :=
  W.toSides.fineNeutral_oneSide v real hv b trivial ht L hL Pz

end Cut

end SymPlGH.Paper.Section15Steps
