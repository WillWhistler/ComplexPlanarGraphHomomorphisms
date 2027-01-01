module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix

/-!
# The bridge of a code with the pin cable, matrix algebra (Lemma 15.17)

Lemma 15.17 (the mutual symmetries of the bundles, read at the pins).

* `pins_cancel`: the adjoint of the pin cable of a lift, against the inverse passage of the points of the pair past
  its word, is the identity of the coordinates, for a unitary passage;
* `centre_bridge_algebra`: **from the reading of the square of a code and a lift on the words of their realization
  lists and the reading of the host cable at the pair, the passage of the code through the lift after the reading of
  the realized identity and the range projection of the code agrees on the range of the code with the adjoint of the
  pin cable.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Bridge

variable {Tp Pt Bx Bu Wl Wu Hc BUX BXU R1 C1 Ix Bw : Type} [Fintype Tp] [DecidableEq Tp] [Fintype Pt]
  [DecidableEq Pt] [Fintype Bx] [DecidableEq Bx] [Fintype Bu] [DecidableEq Bu] [Fintype Wl] [DecidableEq Wl]
  [Fintype Wu] [DecidableEq Wu] [Fintype Hc] [DecidableEq Hc] [Fintype BUX] [DecidableEq BUX] [Fintype BXU]
  [DecidableEq BXU] [Fintype R1] [DecidableEq R1] [Fintype C1] [DecidableEq C1] [Fintype Ix] [DecidableEq Ix]
  [Fintype Bw] [DecidableEq Bw]

/-- The pins of a lift passing back across its word, against the inverse passage of the points of the pair, cancel.
-/
theorem pins_cancel (FP : Matrix (Bx × Tp) (Tp × Bx) ℂ) (PP : Matrix (Wl × Pt) (Pt × Wl) ℂ) (hPP : PP * PPᴴ = 1)
    (pinE : Tp ≃ Pt) (wX : Wl ≃ Bx)
    (hFP : ∀ b t t' b₂, FP (b, t) (t', b₂) = PP (wX.symm b, pinE t) (pinE t', wX.symm b₂))
    (φ : Pt × Wu → Tp × Bu) (hφ : ∀ p w, (φ (p, w)).1 = pinE.symm p) (wU : Wu ≃ Bu) (hφ' : ∀ p w, (φ (p, w)).2 = wU w) :
    ((FPᴴ ⊗ₖ (1 : Matrix Bu Bu ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)ᴴ.submatrix
        (Prod.map id φ) id *
      ((Fine.passInMat PP Wu)ᴴ).submatrix (fun r : Tp × (Bx × Bu) => (pinE r.1, (wX.symm r.2.1, wU.symm r.2.2)))
        id =
      Matrix.of fun (r : Bx × (Pt × Wu)) (c : Wl × (Pt × Wu)) =>
        if wX.symm r.1 = c.1 ∧ r.2 = c.2 then (1 : ℂ) else 0 := by
  have key : ∀ a c : Wl × Pt, ∑ t : Tp, ∑ b₂ : Bx, PP a (pinE t, wX.symm b₂) * star (PP c (pinE t, wX.symm b₂)) =
      if a = c then 1 else 0 := by
    intro a c
    have h := congrFun (congrFun hPP a) c
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
    rw [← h]
    refine Fintype.sum_equiv pinE _ _ (fun t => ?_)
    exact Fintype.sum_equiv wX.symm _ _ (fun b₂ => by simp only [Matrix.conjTranspose_apply])
  ext ⟨b, p, w⟩ ⟨wl, p', w'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fine.passInMat, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Prod.map, id,
    Matrix.one_apply, star_mul', star_star, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hφ, hφ', hFP, Equiv.apply_symm_apply]
  have hin : ∀ A : ℂ, ∑ x₂ : Bu, (if w' = wU.symm x₂ then (if x₂ = wU w then A else 0) else 0) =
      if w' = w then A else 0 := by
    intro A
    rw [Finset.sum_eq_single (wU w)]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp only [apply_ite (star : ℂ → ℂ), star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, hin,
    starRingEnd_apply]
  by_cases hw : w' = w
  · subst hw
    simp only [ite_true]
    rw [key]
    by_cases hb : wX.symm b = wl
    · by_cases hp : p = p'
      · simp [hb, hp]
      · simp [hp]
    · simp [hb]
  · have hw' : ¬ (p, w) = (p', w') := fun h => hw (congrArg Prod.snd h).symm
    simp [hw, hw']

/-- A reindexing identity of the coordinates of a word, against a matrix: the matrix read at the moved coordinates. -/
theorem idx_mul {Z : Type} [Fintype Z] [DecidableEq Z] (wX : Wl ≃ Bx) (M : Matrix (Wl × (Pt × Wu)) Z ℂ) :
    (Matrix.of fun (r : Bx × (Pt × Wu)) (c : Wl × (Pt × Wu)) =>
        if wX.symm r.1 = c.1 ∧ r.2 = c.2 then (1 : ℂ) else 0) * M = M.submatrix (Prod.map wX.symm id) id := by
  ext ⟨b, i⟩ z
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Prod.map, id, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (wX.symm b, i)]
  · simp
  · rintro ⟨wl, i'⟩ _ hne
    rw [ite_eq_right_iff]
    exact fun h => absurd (Prod.ext h.1.symm h.2.symm) hne
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The bridge of a code with the pin cable** (Lemma 15.17), matrix algebra: from the reading of the square of the
code and the lift (`hread`, `hGI`, `hE`), the reading of the host cable at the pair (`h57`) and the pins of the lift
(`hFP`), the passage of the code through the lift after the reading of the realized identity and the range
projection of the code agrees on the range of the code with the adjoint of the pin cable. -/
theorem centre_bridge_algebra (CP : Matrix (Tp × BUX) (Tp × BXU) ℂ) (G : Matrix (Tp × BXU) (Tp × BUX) ℂ)
    (hG : CPᴴ = G) (E Iu : Matrix (Tp × BUX) (Tp × BUX) ℂ) (G1 : Matrix R1 C1 ℂ) (σr : Tp × BXU ≃ R1)
    (σc : Tp × BUX ≃ C1) (hread : G * E = G1.submatrix σr σc * Iu) (hGI : G * Iu = G) (aUX : BUX ≃ Bu × Bx)
    (aXU : BXU ≃ Bx × Bu) (FP : Matrix (Bx × Tp) (Tp × Bx) ℂ) (pinE : Tp ≃ Pt) (wU : Wu ≃ Bu) (wX : Wl ≃ Bx)
    (π1 : Pt × (Wl × Wu) ≃ R1) (π2 : Pt × (Wu × Wl) ≃ C1)
    (hσr : ∀ t b u, σr (t, aXU.symm (b, u)) = π1 (pinE t, (wX.symm b, wU.symm u)))
    (hσc : ∀ t u b, σc (t, aUX.symm (u, b)) = π2 (pinE t, (wU.symm u, wX.symm b)))
    (PP : Matrix (Wl × Pt) (Pt × Wl) ℂ) (hPP : PP * PPᴴ = 1)
    (hFP : ∀ b t t' b₂, FP (b, t) (t', b₂) = PP (wX.symm b, pinE t) (pinE t', wX.symm b₂))
    (TC : Matrix (Ix × (Pt × Wu)) ((Pt × Wu) × Ix) ℂ) (tWE : Ix ≃ Wl) (wTE : Bw ≃ Ix) (κ' : Bx ≃ Bw)
    (hcoh : ∀ b, tWE (wTE (κ' b)) = wX.symm b) (EE : Matrix (Pt × Wu) (Pt × Wu) ℂ)
    (h57 : G1.submatrix π1 π2 = ((Fine.passInMat PP Wu)ᴴ * (TC.submatrix (Prod.map tWE.symm id)
      (Prod.map id tWE.symm) * (EE ⊗ₖ (1 : Matrix Wl Wl ℂ)))).submatrix id
        (fun p : Pt × (Wu × Wl) => ((p.1, p.2.1), p.2.2)))
    (κ : Pt × Wu ≃ Pt × Bu) (hκ : ∀ p w, κ (p, w) = (p, wU w)) (emb : Matrix (Pt × Wu) Hc ℂ)
    (hE : E * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)).submatrix (((κ.trans (pinE.symm.prodCongr (Equiv.refl Bu))).prodCongr
        (Equiv.refl Bx)).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Tp).prodCongr aUX.symm))).symm id =
      Iu * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)).submatrix (((κ.trans (pinE.symm.prodCongr (Equiv.refl Bu))).prodCongr
        (Equiv.refl Bx)).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Tp).prodCongr aUX.symm))).symm id) :
    SymPlGH.CopyPartition.reindexCarrierPassage κ' (TC.submatrix (Prod.map wTE id) (Prod.map id wTE)) *
        (((EE ⊗ₖ (1 : Matrix Bx Bx ℂ)) * Iu.submatrix (((κ.trans (pinE.symm.prodCongr (Equiv.refl Bu))).prodCongr
          (Equiv.refl Bx)).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Tp).prodCongr aUX.symm)))
          (((κ.trans (pinE.symm.prodCongr (Equiv.refl Bu))).prodCongr (Equiv.refl Bx)).trans
            ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Tp).prodCongr aUX.symm)))) *
          (emb ⊗ₖ (1 : Matrix Bx Bx ℂ))) =
      ((CP.submatrix ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr aUX.symm))
          ((Equiv.refl _).prodCongr aXU.symm) *
          (FPᴴ ⊗ₖ (1 : Matrix Bu Bu ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)ᴴ.submatrix
          ((Equiv.refl _).prodCongr (κ.trans (pinE.symm.prodCongr (Equiv.refl _))))
          ((κ.trans (pinE.symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) *
        (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)) := by
  set ψ := ((κ.trans (pinE.symm.prodCongr (Equiv.refl Bu))).prodCongr (Equiv.refl Bx)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Tp).prodCongr aUX.symm)) with hψ
  set FF := (FPᴴ ⊗ₖ (1 : Matrix Bu Bu ℂ)).submatrix (Equiv.prodAssoc Tp Bx Bu).symm
    (Equiv.prodAssoc Bx Tp Bu).symm with hFF
  set N := Iu.submatrix ψ ψ * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)) with hN
  set φ := κ.trans (pinE.symm.prodCongr (Equiv.refl Bu)) with hφdef
  set ρ1 := (Equiv.prodAssoc Tp Bu Bx).trans ((Equiv.refl Tp).prodCongr aUX.symm) with hρ1
  set ρ2 := (Equiv.refl Tp).prodCongr aXU.symm with hρ2
  -- the pin cable side
  have hOL : ((CP.submatrix ρ1 ρ2 * FF)ᴴ).submatrix ((Equiv.refl Bx).prodCongr φ) (φ.prodCongr (Equiv.refl Bx)) =
      FFᴴ.submatrix (Prod.map id φ) id * G.submatrix ρ2 ψ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix CP, hG]
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rfl
  have hV : G.submatrix ρ2 ψ * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)) =
      (G * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)).submatrix ψ.symm id).submatrix ρ2 id := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
    exact (Fintype.sum_equiv ψ _ _ (fun k => by simp only [Equiv.symm_apply_apply])).trans rfl
  have hIV : Iu * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)).submatrix ψ.symm id = N.submatrix ψ.symm id := by
    ext r c
    simp only [hN, Matrix.submatrix_apply, Matrix.mul_apply, id, Equiv.apply_symm_apply]
    exact Fintype.sum_equiv ψ.symm _ _ (fun k => by simp only [Equiv.apply_symm_apply])
  have hGV : G * (emb ⊗ₖ (1 : Matrix Bx Bx ℂ)).submatrix ψ.symm id = G1.submatrix σr σc * N.submatrix ψ.symm id := by
    rw [← hIV, ← Matrix.mul_assoc, ← hread, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hGI]
  have hG1N : (G1.submatrix σr σc * N.submatrix ψ.symm id).submatrix ρ2 id =
      (G1.submatrix π1 π2).submatrix (fun r : Tp × (Bx × Bu) => (pinE r.1, (wX.symm r.2.1, wU.symm r.2.2)))
        (fun c : (Pt × Wu) × Bx => (c.1.1, (c.1.2, wX.symm c.2))) * N := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
    refine (Fintype.sum_equiv ψ _ _ (fun x => ?_)).symm
    obtain ⟨⟨p, w⟩, b⟩ := x
    obtain ⟨t, b₀, u⟩ := r
    have h1 : σr (ρ2 (t, (b₀, u))) = π1 (pinE t, (wX.symm b₀, wU.symm u)) := hσr t b₀ u
    have h2 : σc (ψ ((p, w), b)) = π2 (p, (w, wX.symm b)) := by
      have hψx : ψ ((p, w), b) = (pinE.symm p, aUX.symm (wU w, b)) := by
        simp [hψ, hρ1, hφdef, hκ]
      rw [hψx, hσc]
      simp
    rw [Equiv.symm_apply_apply, h1, h2]
  have hφ1 : ∀ p w, (φ (p, w)).1 = pinE.symm p := fun p w => by simp [hφdef, hκ]
  have hφ2 : ∀ p w, (φ (p, w)).2 = wU w := fun p w => by simp [hφdef, hκ]
  have hpins := pins_cancel FP PP hPP pinE wX hFP φ hφ1 wU hφ2
  set T57 := TC.submatrix (Prod.map tWE.symm id) (Prod.map id tWE.symm) * (EE ⊗ₖ (1 : Matrix Wl Wl ℂ)) with hT57
  have hM : (G1.submatrix π1 π2).submatrix (fun r : Tp × (Bx × Bu) => (pinE r.1, (wX.symm r.2.1, wU.symm r.2.2)))
        (fun c : (Pt × Wu) × Bx => (c.1.1, (c.1.2, wX.symm c.2))) =
      ((Fine.passInMat PP Wu)ᴴ).submatrix (fun r : Tp × (Bx × Bu) => (pinE r.1, (wX.symm r.2.1, wU.symm r.2.2))) id *
        T57.submatrix id (Prod.map id wX.symm) := by
    rw [h57]
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id, Prod.map]
  have hQ0 : SymPlGH.CopyPartition.reindexCarrierPassage κ' (TC.submatrix (Prod.map wTE id) (Prod.map id wTE)) =
      (TC.submatrix (Prod.map tWE.symm id) (Prod.map id tWE.symm)).submatrix (Prod.map wX.symm id)
        (Prod.map id wX.symm) := by
    have hc : ∀ b, wTE (κ' b) = tWE.symm (wX.symm b) := fun b => by rw [← hcoh b, Equiv.symm_apply_apply]
    ext ⟨b, i⟩ ⟨i', b'⟩
    simp [SymPlGH.CopyPartition.reindexCarrierPassage, hc]
  have hEE : (EE ⊗ₖ (1 : Matrix Wl Wl ℂ)).submatrix ((Equiv.refl (Pt × Wu)).prodCongr wX.symm)
      ((Equiv.refl (Pt × Wu)).prodCongr wX.symm) = EE ⊗ₖ (1 : Matrix Bx Bx ℂ) := by
    ext ⟨i, b⟩ ⟨i', b'⟩
    simp [Matrix.one_apply, wX.symm.injective.eq_iff]
  have hT : T57.submatrix (Prod.map wX.symm id) (Prod.map id wX.symm) =
      (TC.submatrix (Prod.map tWE.symm id) (Prod.map id tWE.symm)).submatrix (Prod.map wX.symm id)
        (Prod.map id wX.symm) * (EE ⊗ₖ (1 : Matrix Bx Bx ℂ)) := by
    rw [← hEE, hT57]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Pt × Wu)).prodCongr wX.symm) _).symm
  have hfin : (T57.submatrix id (Prod.map id wX.symm) * N).submatrix (Prod.map wX.symm id) id =
      T57.submatrix (Prod.map wX.symm id) (Prod.map id wX.symm) * N := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  rw [hOL]
  conv_rhs => rw [Matrix.mul_assoc, hV, hGV, hG1N, hM, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (T57.submatrix _ _ * N),
    hpins, idx_mul, hfin]
  rw [hQ0, hT, Matrix.mul_assoc, Matrix.mul_assoc]

end Bridge

section Range

variable {Tp Bu Bx Hc C : Type} [Fintype Tp] [DecidableEq Tp] [Fintype Bu] [DecidableEq Bu] [Fintype Bx]
  [DecidableEq Bx] [Fintype Hc] [DecidableEq Hc] [Fintype C] [DecidableEq C]

end Range

end SymPlGH.Evaluation.Odd.Record
