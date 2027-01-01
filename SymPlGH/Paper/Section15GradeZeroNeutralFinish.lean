module

public import SymPlGH.Paper.Section15GradeZeroKeeps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31: (15.neutral) from the passage of the bent vector and (15.keeps)

Let `C` be the passage of a string through `T`, `C̄` its passage through the dual wire, `P` the projection onto the
part of grade zero, and `v ≠ 0` a vector of `T` with `E = v v^*` and `N = v^* v`. If the part of grade zero passes
the bent vector of `E` through `T ⊗ T̄` (`PassesVectorOn P R (bentVec E) P`, `R = (1 ⊗ C̄)(C ⊗ 1)`) and `C` keeps
the part (15.keeps), then (15.neutral) holds with the unitary `U = N⁻¹ B^* C (P ⊗ v)` of the part, `B = v ⊗ 1`
(`neutral_of_passesBent`): the map rule gives `C (1 ⊗ E)(P ⊗ 1) = (E ⊗ 1) C (P ⊗ 1)`, so that `C (P x ⊗ v)` lies in
`v ⊗ X`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

section Columns

variable {X T : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- The rank-one matrix `v v^*`. -/
def lineRankOne (v : T → ℂ) : Matrix T T ℂ := Matrix.of fun i j => v i * star (v j)

/-- The squared norm `v^* v`. -/
def sqNorm (v : T → ℂ) : ℂ := ∑ t, star (v t) * v t

theorem rankOne_mulVec (v : T → ℂ) : lineRankOne v *ᵥ v = sqNorm v • v := by
  funext i
  simp only [lineRankOne, Matrix.mulVec, dotProduct, Matrix.of_apply, sqNorm, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sqNorm_ne_zero {v : T → ℂ} (hv : v ≠ 0) : sqNorm v ≠ 0 := by
  intro h
  apply hv
  have h' : ∑ t, (Complex.normSq (v t) : ℂ) = 0 := by
    rw [← h]; unfold sqNorm
    exact Finset.sum_congr rfl fun t _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
  have h'' : ∑ t, Complex.normSq (v t) = 0 := by exact_mod_cast h'
  funext t
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Complex.normSq_nonneg (v t))).mp h'' t (Finset.mem_univ _)
  simpa using this

theorem colIn_smul (c : ℂ) (v : T → ℂ) (Z : Matrix X X ℂ) : colIn (c • v) Z = c • colIn v Z := by
  ext p x; simp [colIn]; ring

theorem colOut_colOut_adj (v : T → ℂ) :
    colOut v (1 : Matrix X X ℂ) * (colOut v (1 : Matrix X X ℂ))ᴴ = lineRankOne v ⊗ₖ (1 : Matrix X X ℂ) := by
  ext ⟨t, x⟩ ⟨t', x'⟩
  by_cases h : x = x'
  · subst h; simp [colOut, lineRankOne, Matrix.mul_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
  · simp [colOut, lineRankOne, Matrix.mul_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem colOut_adj_colOut (v : T → ℂ) :
    (colOut v (1 : Matrix X X ℂ))ᴴ * colOut v (1 : Matrix X X ℂ) = sqNorm v • (1 : Matrix X X ℂ) := by
  ext x x'
  by_cases h : x = x'
  · subst h; simp [colOut, Matrix.mul_apply, Matrix.one_apply, sqNorm, Fintype.sum_prod_type]
  · simp [colOut, Matrix.mul_apply, Matrix.one_apply, sqNorm, Fintype.sum_prod_type, h, Ne.symm h]

theorem colIn_adj_colIn (v : T → ℂ) (Z Z' : Matrix X X ℂ) :
    (colIn v Z)ᴴ * colIn v Z' = sqNorm v • (Zᴴ * Z') := by
  ext x x'
  simp only [colIn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, sqNorm, smul_eq_mul, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun (i : X) _ => Finset.sum_congr rfl (fun (t : T) _ => by ring))

theorem one_kron_colOut (v : T → ℂ) (Q Y : Matrix X X ℂ) :
    ((1 : Matrix T T ℂ) ⊗ₖ Q) * colOut v Y = colOut v (Q * Y) := by
  ext ⟨t, x'⟩ x
  simp only [Matrix.mul_apply, colOut, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.mul_sum]
  rw [Fintype.sum_eq_single t (fun b hb => by simp [Ne.symm hb])]
  exact Finset.sum_congr rfl fun _ _ => by simp only [ite_true]; ring

theorem colIn_mulVec (v : T → ℂ) (Z : Matrix X X ℂ) (x : X → ℂ) :
    colIn v Z *ᵥ x = fun r => (Z *ᵥ x) r.1 * v r.2 := by
  funext r
  simp only [colIn, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem colOut_mulVec (v : T → ℂ) (Z : Matrix X X ℂ) (x : X → ℂ) :
    colOut v Z *ᵥ x = fun p => v p.1 * (Z *ᵥ x) p.2 := by
  funext p
  simp only [colOut, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Columns

/-- **(15.neutral) from the bent vector and (15.keeps)**: for a unitary passage `C` of an object through `T`
with a passage `C̄` through the dual wire for which the pair passes the cup of `T`, a Hermitian idempotent `P`
kept by `C`, and `v ≠ 0`: if the range of `P` passes the bent vector of `v v^*`, then
`C (x ⊗ v) = v ⊗ U x` on the range of `P`, with a unitary `U` of the range. -/
theorem neutral_of_passesBent {X T : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
    (C Cb : Matrix (T × X) (X × T) ℂ) (hCu : Cᴴ * C = 1)
    (hcup : PassesVector (objectPassPair C Cb) wire_cup 1) {P : Matrix X X ℂ} (hPh : Pᴴ = P) (hPi : P * P = P)
    (hkeep : KeepsPart P C) {v : T → ℂ} (hv : v ≠ 0)
    (hpass : PassesVectorOn P (objectPassPair C Cb) (bentVec (lineRankOne v)) P) :
    NeutralRelation P C v := by
  set E := lineRankOne v
  set N := sqNorm v
  have hN := sqNorm_ne_zero hv
  have key := map_rule C Cb C hcup E P hpass
  set Y := C * colIn v P with hY
  set B := colOut v (1 : Matrix X X ℂ) with hB
  -- `(E ⊗ 1) Y = N Y`
  have hEY : (E ⊗ₖ (1 : Matrix X X ℂ)) * Y = N • Y := by
    have e1 := congrArg (fun M => M * colIn v (1 : Matrix X X ℂ)) key
    simp only [Matrix.mul_assoc, kron_colIn, Matrix.mul_one, kron_colIn_right] at e1
    rw [rankOne_mulVec, colIn_smul, Matrix.mul_smul] at e1
    rw [hY]
    exact e1.symm
  set U := N⁻¹ • (Bᴴ * Y) with hU
  have hBUm : B * U = colOut v U := by rw [hB, colOut_mul, Matrix.one_mul]
  have hBU : colOut v U = Y := by
    calc colOut v U = B * U := hBUm.symm
      _ = N⁻¹ • (B * Bᴴ * Y) := by rw [hU, Matrix.mul_smul, Matrix.mul_assoc]
      _ = N⁻¹ • ((E ⊗ₖ (1 : Matrix X X ℂ)) * Y) := by rw [hB, colOut_colOut_adj]
      _ = Y := by rw [hEY, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hYP : Y * P = Y := by rw [hY, Matrix.mul_assoc, colIn_mul, hPi]
  have hUP : U * P = U := by rw [hU, Matrix.smul_mul, Matrix.mul_assoc, hYP]
  have hPY : ((1 : Matrix T T ℂ) ⊗ₖ P) * Y = Y := by
    rw [hY, ← Matrix.mul_assoc, ← hkeep, Matrix.mul_assoc, kron_colIn, hPi]
  have hPU : P * U = U := by
    apply colOut_cancel hv
    rw [← one_kron_colOut, hBU, hPY]
  have hUU : Uᴴ * U = P := by
    have e1 : Yᴴ * Y = N • P := by
      rw [hY, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hCu, Matrix.one_mul,
        colIn_adj_colIn, hPh, hPi]
    have e2 : Yᴴ * Y = N • (Uᴴ * U) := by
      rw [← hBU, ← hBUm, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB,
        colOut_adj_colOut, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have e3 := e1.symm.trans e2
    have := congrArg (fun M => N⁻¹ • M) e3
    simp only [smul_smul] at this
    rw [inv_mul_cancel₀ hN, one_smul, one_smul] at this
    exact this.symm
  refine ⟨U, by rw [hUP, hPU], by rw [hUU, hPi], fun x hx => ?_⟩
  have e : (fun r : X × T => x r.1 * v r.2) = colIn v P *ᵥ x := by rw [colIn_mulVec, hx]
  rw [e, Matrix.mulVec_mulVec, ← hY, ← hBU, colOut_mulVec]

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-- **The part of grade zero passes the bent vector of `v v^*`** through `T ⊗ T̄`, for a wire that the fine
classes of the sides `B` pass. -/
def FineSidesWire.BentPasses {B : Bool → Prop} (W : FineSidesWire d B) (v : W.Tw → ℂ) (L : List FineLetter)
    (Pz : GradeZeroString d L) : Prop :=
  PassesVectorOn Pz.P (objectPassPair (stringPass d W.pass L) (stringPass d W.mate L)) (bentVec (lineRankOne v)) Pz.P

/-- **Lemma 15.31 for one string of letters of the sides `B`**, from the step "total grade zero": if `t₀ ≠ 0` is
transparent for the passages of the letters of `L` and the part of grade zero passes the bent vector of `v v^*`,
then (15.keeps) and (15.neutral) hold. -/
theorem FineSidesWire.keeps_neutral_of_bentPasses {B : Bool → Prop} (W : FineSidesWire d B) (L : List FineLetter)
    (hL : ∀ l ∈ L, B l.1) (Pz : GradeZeroString d L)
    {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0) (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (hbent : W.BentPasses v L Pz) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v := by
  have hk := W.keeps_gradeZero L hL Pz ht₀ ht
  exact ⟨hk, neutral_of_passesBent _ _ (W.string_unitary L hL).1
    (passesVector_wireCup_of_cupRel (W.string_cupRel L hL)) Pz.herm Pz.idem hk hv hbent⟩

/-- **The part of grade zero passes the bent vector of `v v^*`** through `T ⊗ T̄` (the step "total grade zero" of
the proof of Lemma 15.31): `R_X (x ⊗ E_v) = E_v ⊗ x` for `x` in the part of grade zero. -/
def BentPasses (W : FinePassedWire d) (v : W.Tw → ℂ) (L : List FineLetter) (Pz : GradeZeroString d L) : Prop :=
  PassesVectorOn Pz.P (objectPassPair (stringPass d W.pass L) (stringPass d W.mate L)) (bentVec (lineRankOne v)) Pz.P

/-- **Lemma 15.31 for one string**, from the step "total grade zero": if `t₀ ≠ 0` is transparent for the passages
of the letters of `L` and the part of grade zero passes the bent vector of `v v^*`, then (15.keeps) and
(15.neutral) hold. -/
theorem keeps_neutral_of_bentPasses (W : FinePassedWire d) (L : List FineLetter) (Pz : GradeZeroString d L)
    {t₀ : W.Tw → ℂ} (ht₀ : t₀ ≠ 0) (ht : ∀ l ∈ L, Transparent (W.pass l.1) t₀) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (hbent : BentPasses W v L Pz) :
    KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v :=
  W.toSides.keeps_neutral_of_bentPasses L (fun _ _ => trivial) Pz ht₀ ht hv hbent

end SymPlGH.Paper.Section15Steps
