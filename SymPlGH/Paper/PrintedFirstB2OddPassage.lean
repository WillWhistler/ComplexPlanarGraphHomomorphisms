module

public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.OddMomentTranslations
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge
public import SymPlGH.Evaluation.Ordinary.CodeAdjoint

/-!
# The passage of the label wire through the odd wire (Lemma 17.7)

On an ordinary sheet with unit diagonal, scale one and finite type, with an odd residue `r₀` below the
period at which a moment does not vanish, let `c` be the passage of two colour wires through two colour
wires (`cpairM … pair`), `ι` the isometric chart of the odd wire (`probeRefChart`), `E` the projection
onto `vec(𝒜′)` (`pinchChannel`) and `P_K` the projection onto the label wire `K` of the grades
(`codePK`).

* `odd_label_pass_commutes`: `c (E ⊗ ι ι*) = (ι ι* ⊗ E) c`.
* `odd_label_pass_restricts`: `c (P_K ⊗ 1) = (1 ⊗ P_K) c`.
* `pair_passes_vac`: `c (k₀ ⊗ w) = w ⊗ k₀` for every vector `w` of two colour wires.
* `oddLabelPassage`: the restriction `R = (ι* ⊗ P_K) c (P_K ⊗ ι)`, from `K ⊗ X` to `X ⊗ K`, is unitary
  between the two ranges: `R* R = P_K ⊗ 1` and `R R* = 1 ⊗ P_K`; and `R (k₀ ⊗ y) = y ⊗ k₀`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB2

open SymPlGH.Paper.OddMoment
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.ChannelProjection
open scoped Matrix Kronecker BigOperators

section OddPassage

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

private theorem kron_mulVec_tensorVec' {X X' Y Y' : Type} [Fintype X'] [Fintype Y']
    (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ) (u : X' → ℂ) (v : Y' → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec u v = tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [mulVec, dotProduct, tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The passage of two colour wires through two colour wires, on the coordinates of the colour wires. -/
abbrev cPP : Matrix ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order))
    ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order)) ℂ :=
  cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair

include scale in
/-- The label wire passes the letter: `c_strand (P_K ⊗ 1) = (1 ⊗ P_K) c_strand`. -/
private theorem strand_nat :
    pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *
        (codePK (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK (liftAtoms L frt)) *
        pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) :=
  (PartsPrinted.lemma_17_6_printed L hdiag scale frt).1.1

include scale in
/-- **The label wire passes every word**: naturality of the crossing of the pair for `P_K`. -/
theorem codePK_naturalLeft (W : Word Unit) :
    NaturalLeft (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)))
      (codeCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) (X := pair) (X' := pair)
      (codePK (liftAtoms L frt)) W :=
  naturalLeft_of_letters _ _ _ (fun _ => (naturalLeft_iff
    (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)))
    (codeCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) (X := pair) (X' := pair)
    (codePK (liftAtoms L frt)) (.letter ())).mpr (strand_nat L hdiag scale frt)) W

include scale in
/-- **The passage of two colour wires through two restricts to the label wire**:
`c (P_K ⊗ 1) = (1 ⊗ P_K) c`. -/
theorem odd_label_pass_restricts :
    cPP L hdiag frt * (codePK (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order)
        (Fin L.order × Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
          codePK (liftAtoms L frt)) * cPP L hdiag frt :=
  cpairM_naturalLeft (codePK_naturalLeft L hdiag scale frt pair)

include scale hr₀ hrh₀ hW₀ in
/-- **The passage of two colour wires through two commutes with `ι ι*` on `vec(𝒜′)`**:
`c (E ⊗ ι ι*) = (ι ι* ⊗ E) c`. -/
theorem odd_label_pass_commutes :
    cPP L hdiag frt *
        (pinchChannel (liftAtoms L frt) ⊗ₖ (probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ)) =
      ((probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ) ⊗ₖ pinchChannel (liftAtoms L frt)) *
        cPP L hdiag frt :=
  chartRange_intertwines (range_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀)
    (pinch_natE L hdiag scale frt pair)

include scale in
/-- **The vector `k₀` of the zero grade passes two colour wires unchanged**:
`c (k₀ ⊗ w) = w ⊗ k₀`. -/
theorem pair_passes_vac (w : Fin L.order × Fin L.order → ℂ) :
    cPP L hdiag frt *ᵥ tensorVec (vacVec (liftAtoms L frt)) w = tensorVec w (vacVec (liftAtoms L frt)) := by
  set D := triangleDataOfLift L hdiag
  set PK := codePK (liftAtoms L frt)
  set k := vacVec (liftAtoms L frt)
  have hs : ∀ y : Fin L.order → ℂ, pairCross D PK *ᵥ tensorVec k y = tensorVec y k :=
    (PartsPrinted.lemma_17_6_printed L hdiag scale frt).2.2.1
  -- entrywise form of the strand passage
  have hs' : ∀ (y : Fin L.order → ℂ) (a : Fin L.order) (x' : Fin L.order × Fin L.order),
      ∑ kk : Fin L.order × Fin L.order, ∑ b : Fin L.order, cpair D PK strand (a, x') (kk, b) * (k kk * y b) =
        y a * k x' := by
    intro y a x'
    have := congrFun (hs y) (a, x')
    simp only [mulVec, dotProduct, tensorVec] at this
    rw [Fintype.sum_prod_type] at this
    exact this
  classical
  funext ⟨⟨y, w'⟩, x'⟩
  set cs := cpair D PK strand
  calc (cPP L hdiag frt *ᵥ tensorVec k w) ((y, w'), x')
      = ∑ kk : Fin L.order × Fin L.order, ∑ y₀ : Fin L.order, ∑ w₀ : Fin L.order,
          ∑ x'' : Fin L.order × Fin L.order,
            cs (y, x'') (kk, y₀) * cs (w', x') (x'', w₀) * (k kk * w (y₀, w₀)) := by
        simp only [mulVec, dotProduct]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun kk _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun w₀ _ => ?_
        rw [← Finset.sum_mul]
        exact congrArg (· * (k kk * w (y₀, w₀))) (cpair_tensor D PK strand strand y w' x' kk y₀ w₀)
    _ = ∑ kk : Fin L.order × Fin L.order, ∑ w₀ : Fin L.order, ∑ y₀ : Fin L.order,
          ∑ x'' : Fin L.order × Fin L.order,
            cs (y, x'') (kk, y₀) * cs (w', x') (x'', w₀) * (k kk * w (y₀, w₀)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w₀ : Fin L.order, ∑ kk : Fin L.order × Fin L.order, ∑ y₀ : Fin L.order,
          ∑ x'' : Fin L.order × Fin L.order,
            cs (y, x'') (kk, y₀) * cs (w', x') (x'', w₀) * (k kk * w (y₀, w₀)) := Finset.sum_comm
    _ = ∑ w₀ : Fin L.order, ∑ kk : Fin L.order × Fin L.order, ∑ x'' : Fin L.order × Fin L.order,
          ∑ y₀ : Fin L.order,
            cs (y, x'') (kk, y₀) * cs (w', x') (x'', w₀) * (k kk * w (y₀, w₀)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w₀ : Fin L.order, ∑ x'' : Fin L.order × Fin L.order, ∑ kk : Fin L.order × Fin L.order,
          ∑ y₀ : Fin L.order,
            cs (y, x'') (kk, y₀) * cs (w', x') (x'', w₀) * (k kk * w (y₀, w₀)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w₀ : Fin L.order, ∑ x'' : Fin L.order × Fin L.order,
          cs (w', x') (x'', w₀) * (w (y, w₀) * k x'') := by
        refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun x'' _ => ?_
        rw [← hs' (fun b => w (b, w₀)) y x'', Finset.mul_sum]
        refine Finset.sum_congr rfl fun kk _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y₀ _ => by ring
    _ = ∑ w₀ : Fin L.order, w (y, w₀) * (if w₀ = w' then k x' else 0) := by
        refine Finset.sum_congr rfl fun w₀ _ => ?_
        have h1 := hs' (fun b => if b = w₀ then (1 : ℂ) else 0) w' x'
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
        have h2 : ∑ x'' : Fin L.order × Fin L.order, cs (w', x') (x'', w₀) * (w (y, w₀) * k x'') =
            w (y, w₀) * ∑ x'' : Fin L.order × Fin L.order, cs (w', x') (x'', w₀) * k x'' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h2, h1]
        by_cases h : w₀ = w'
        · subst h; simp
        · have h' : ¬ (w' = w₀) := fun e => h e.symm
          simp only [h, h', ite_false, zero_mul, mul_zero]
    _ = tensorVec w k ((y, w'), x') := by
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ w']
        simp [tensorVec]

/-- **The restriction of the passage to the label wire and the odd wire**:
`R = (ι* ⊗ P_K) c (P_K ⊗ ι)`, from `K ⊗ X` to `X ⊗ K`. -/
def oddLabelPassage : Matrix (Fin L.order × (Fin L.order × Fin L.order))
    ((Fin L.order × Fin L.order) × Fin L.order) ℂ :=
  ((probeRefChart L hdiag r₀)ᴴ ⊗ₖ codePK (liftAtoms L frt)) * cPP L hdiag frt *
    (codePK (liftAtoms L frt) ⊗ₖ probeRefChart L hdiag r₀)

include scale hr₀ hrh₀ hW₀ in
/-- **The restriction is a unitary passage of the label wire through the odd wire, which `k₀` passes
unchanged**: `R* R = P_K ⊗ 1`, `R R* = 1 ⊗ P_K` and `R (k₀ ⊗ y) = y ⊗ k₀`. -/
theorem oddLabelPassage_laws :
    (oddLabelPassage L hdiag frt (r₀ := r₀))ᴴ * oddLabelPassage L hdiag frt (r₀ := r₀) =
        codePK (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ∧
      oddLabelPassage L hdiag frt (r₀ := r₀) * (oddLabelPassage L hdiag frt (r₀ := r₀))ᴴ =
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK (liftAtoms L frt) ∧
      ∀ y : Fin L.order → ℂ, oddLabelPassage L hdiag frt (r₀ := r₀) *ᵥ
          tensorVec (vacVec (liftAtoms L frt)) y = tensorVec y (vacVec (liftAtoms L frt)) := by
  set D := triangleDataOfLift L hdiag
  set C := liftAtoms L frt
  set PK := codePK C
  set E := pinchChannel C
  set J := probeRefChart L hdiag r₀
  set c := cPP L hdiag frt
  set Q := J * Jᴴ
  have hJ : Jᴴ * J = 1 := oddIso_isometry _ (probeRefPhi_norm L hW₀)
  have hc : cᴴ * c = (1 : Matrix ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order))
      ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order)) ℂ) := crossing_isometry (codeAlphabet D PK) (codeCross D PK)
    (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair pair
  have hc' : c * cᴴ = (1 : Matrix ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order))
      ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order)) ℂ) := crossing_coisometry (codeAlphabet D PK) (codeCross D PK)
    (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair pair
  have hPK := codePK_proj C
  have hEPK : E * PK = PK := pinch_mul_codePK (C := C)
  have hPKE : PK * E = PK := by
    have := congrArg Matrix.conjTranspose hEPK
    rwa [conjTranspose_mul, hPK.hermitian, (pinch_orth C).hermitian] at this
  have hF1 : c * (PK ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * c :=
    odd_label_pass_restricts L hdiag scale frt
  have hF4 : c * (E ⊗ₖ Q) = (Q ⊗ₖ E) * c := odd_label_pass_commutes L hdiag scale frt hr₀ hrh₀ hW₀
  have hQJ : Q * J = J := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  -- `K = c (P_K ⊗ ι)` lies in the range of `ι ι* ⊗ P_K`
  set Kt := c * (PK ⊗ₖ J) with hKt
  have k1 : Kt = (Q ⊗ₖ E) * Kt := by
    calc Kt = c * ((E ⊗ₖ Q) * (PK ⊗ₖ J)) := by rw [← mul_kronecker_mul, hEPK, hQJ]
      _ = (Q ⊗ₖ E) * Kt := by rw [← Matrix.mul_assoc, hF4, Matrix.mul_assoc]
  have k2 : Kt = ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * Kt := by
    calc Kt = c * ((PK ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)) *
          (PK ⊗ₖ J)) := by rw [← mul_kronecker_mul, hPK.idempotent, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, hF1, Matrix.mul_assoc]
  have k3 : (Q ⊗ₖ PK) * Kt = Kt := by
    have e : Q ⊗ₖ PK = (Q ⊗ₖ E) *
        ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, hEPK]
    rw [e, Matrix.mul_assoc, ← k2, ← k1]
  have hR : oddLabelPassage L hdiag frt (r₀ := r₀) = (Jᴴ ⊗ₖ PK) * Kt := by
    simp only [oddLabelPassage, hKt, Matrix.mul_assoc]; rfl
  -- `c (P_K ⊗ ι ι*) c* = ι ι* ⊗ P_K`
  have k4 : c * (PK ⊗ₖ Q) * cᴴ = Q ⊗ₖ PK := by
    have e : PK ⊗ₖ Q = (PK ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)) *
        (E ⊗ₖ Q) := by rw [← mul_kronecker_mul, Matrix.one_mul, hPKE]
    rw [e]
    calc c * ((PK ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)) * (E ⊗ₖ Q)) * cᴴ
        = (c * (PK ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ))) * (E ⊗ₖ Q) * cᴴ := by simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * c) * (E ⊗ₖ Q) * cᴴ := by rw [hF1]
      _ = ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * (c * (E ⊗ₖ Q)) * cᴴ := by simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * ((Q ⊗ₖ E) * c) * cᴴ := by rw [hF4]
      _ = ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ PK) * (Q ⊗ₖ E) * (c * cᴴ) := by simp only [Matrix.mul_assoc]
      _ = Q ⊗ₖ PK := by rw [hc', Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hPKE]
  refine ⟨?_, ?_, fun y => ?_⟩
  · rw [hR, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, hPK.hermitian,
      Matrix.mul_assoc, ← Matrix.mul_assoc (J ⊗ₖ PK), ← mul_kronecker_mul, hPK.idempotent, k3, hKt,
      conjTranspose_mul, conjTranspose_kronecker, hPK.hermitian, Matrix.mul_assoc,
      ← Matrix.mul_assoc cᴴ, hc, Matrix.one_mul, ← mul_kronecker_mul, hPK.idempotent, hJ]
  · rw [hR, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, hPK.hermitian]
    have e : Kt * Ktᴴ = Q ⊗ₖ PK := by
      rw [hKt, conjTranspose_mul, conjTranspose_kronecker, hPK.hermitian, Matrix.mul_assoc,
        ← Matrix.mul_assoc (PK ⊗ₖ J), ← mul_kronecker_mul, hPK.idempotent, ← Matrix.mul_assoc, k4]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kt, e, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hPK.idempotent, hPK.idempotent]
    simp only [Q, Matrix.mul_assoc, hJ, Matrix.mul_one]
    rfl
  · have hv : PK *ᵥ vacVec C = vacVec C := codePK_vac (C := C)
    rw [oddLabelPassage, ← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_tensorVec', hv,
      pair_passes_vac L hdiag scale frt, kron_mulVec_tensorVec', mulVec_mulVec, hJ, one_mulVec, hv]

end OddPassage

end SymPlGH.Paper.PrintedFirstB2
