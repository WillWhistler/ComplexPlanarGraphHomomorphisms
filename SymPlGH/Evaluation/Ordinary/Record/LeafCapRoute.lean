module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineLeaf

/-!
# The odd leaf as the cap after the endpoint

See Lemma 17.19.

The odd leaf of the line `(r, !o)` is the cap of the odd letter `o` and its dual after the endpoint of the line on the
odd letter `o` (the unit of the strand beside the line, then the odd weight) beside the identity of the dual letter
(`leaf_cap_route`, checked in host coordinates: both are the costate of the line beside the weight of the line on the
classes, `leaf_cap_host`). So at every reading the leaf is the cap after the endpoint (`leafReadX_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- A parity of an odd leaf gives the parity of the odd weights of the same line. -/
theorem oddLeaf_parity_field (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) (o' : Bool) :
    RoleParity (CompiledRole.oddField r o' : CompiledRole L.period W) := by
  have h : Odd (r : ℕ) := hk
  exact (Nat.odd_add.mp (h.add_even (SymPlGH.Evaluation.Parity.lift_period_even L))).mpr
    (SymPlGH.Evaluation.Parity.lift_period_even L)

/-- The leaf host on a pure tensor. -/
theorem leafHost_mulVec_vkron {n : ℕ} {γ : Type} [Fintype γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ)
    (a : γ → ℂ) (b : Fin n → ℂ) : leafHost w t *ᵥ vkron a b = fun _ => (tᴴ *ᵥ a) 0 * (w ⬝ᵥ b) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, leafHost, Matrix.of_apply, vkron, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun C _ => ?_
  ring

/-- The pairing of the classes on a pure tensor. -/
theorem classCap_mulVec_vkron {n : ℕ} (a b : Fin n → ℂ) : classCap (n := n) *ᵥ vkron a b = fun _ => a ⬝ᵥ b := by
  ext u
  simp only [Matrix.mulVec, dotProduct, classCap, vkron, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.sum_eq_single C (fun D _ hD => ite_eq_right_iff.mpr fun h => absurd h.symm hD) (by simp)]
  simp

/-- The endpoint of a line in host coordinates: the costate of the line times the weight. -/
theorem endHost_mulVec {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ)
    (ht : tᴴ * t = 1) (v : γ → ℂ) :
    (fieldHost w t * ((t * tᴴ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))) *
        (ofEquiv (Equiv.prodUnique γ Unit) * ((t * tᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *ᵥ v =
      (tᴴ *ᵥ v) 0 • w := by
  have hu : (ofEquiv (Equiv.prodUnique γ Unit))ᴴ *ᵥ v = vkron v (fun _ => (1 : ℂ)) := by
    rw [ofEquiv_adj_mulVec']
    ext ⟨y, u⟩
    simp [vkron]
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)) *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => 1 := by
    ext C
    simp [unitMatrix, Matrix.mulVec, dotProduct]
  have htt : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu,
    Matrix.conjTranspose_kronecker, htt, Matrix.conjTranspose_one, kron_mulVec_vkron, kron_mulVec_vkron,
    Matrix.one_mulVec, h1, fieldHost_mulVec]
  have e : tᴴ *ᵥ ((t * tᴴ) *ᵥ ((t * tᴴ) *ᵥ v)) = tᴴ *ᵥ v := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  rw [e]
  congr 1
  funext C
  ring

/-- **The odd leaf is the cap after the endpoint of the line on the dual odd letter**, in host coordinates. -/
theorem leaf_cap_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hJ : J₁ᴴ * J₁ = 1) (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    leafHost w t * ((1 : Matrix γ γ ℂ) ⊗ₖ J₂)ᴴ =
      classCap (n := n) * (J₁ ⊗ₖ J₂)ᴴ *
        ((J₁ * fieldHost w t * ((t * tᴴ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) *
          (1 : Matrix Unit Unit ℂ))) * (ofEquiv (Equiv.prodUnique γ Unit) * ((t * tᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) ⊗ₖ
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) := by
  refine Matrix.ext_of_mulVec_single fun ⟨y, x⟩ => ?_
  rw [single_vkron, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, kron_mulVec_vkron, kron_mulVec_vkron,
    Matrix.conjTranspose_kronecker, kron_mulVec_vkron, Matrix.one_mulVec, Matrix.one_mulVec, leafHost_mulVec_vkron,
    classCap_mulVec_vkron, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, iso_mulVec J₁ hJ,
    ← Matrix.mul_assoc, endHost_mulVec w t ht]
  funext u
  rw [smul_dotProduct, smul_eq_mul]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The odd leaf of the line `(r, !o)` is the cap of the odd letter `o` after the endpoint of the line beside the
identity** (Lemma 17.19). -/
theorem leaf_cap_route (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r (!o) : CompiledRole L.period W)) :
    (statePalette P words).read' (leafDiagS P words r (!o) hk) =
      (statePalette P words).read' (.comp (.tensor (endDiagS P words r o (oddLeaf_parity_field r (!o) hk o))
        (.id _)) (capDiagS P words o)) := by
  apply stateExp_injective
  rw [stateExp_leafDiagS, stateExp_read'_comp, stateExp_capDiagS]
  simp only [endDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateExp_oddFieldDiagS, unitAGen_val,
    stateRange_line, stateRange_empty, stateRange_even, stateRange_odd]
  exact leaf_cap_host _ _ (oddChartOf_iso P o) _ _ (lineCol_iso P r (!o))

section Reading

universe u v

variable {P words} {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The odd leaf at a reading is the cap of the odd letter after the endpoint of the line on its
dual** (Lemma 17.19). -/
theorem leafReadX_cap (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r (!o) : CompiledRole L.period W)) :
    leafReadX R r (!o) hk = (endRead R r o (oddLeaf_parity_field r (!o) hk o) ▷ _) ≫ capReadX P words R o := by
  show (R.e _ _).inv ≫ R.diag (fun g => stateGenH P words g) (leafDiagS P words r (!o) hk) ≫ R.e₀.hom = _
  rw [diag_eq_of_read' P words R (leaf_cap_route P words r o hk)]
  rw [show R.diag (fun g => stateGenH P words g) (.comp (.tensor (endDiagS P words r o
      (oddLeaf_parity_field r (!o) hk o)) (.id _)) (capDiagS P words o)) =
      ((R.e _ _).hom ≫ (rd R (endDiagS P words r o (oddLeaf_parity_field r (!o) hk o)) ⊗ₘ 𝟙 _) ≫ (R.e _ _).inv) ≫
        rd R (capDiagS P words o) from rfl, rd_endDiagS]
  simp only [capReadX, tensorHom_id, Category.assoc, Iso.inv_hom_id_assoc]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
