module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers
public import SymPlGH.Evaluation.Odd.Record.CodeAtomConj
public import SymPlGH.Evaluation.Odd.Fine.LiteralTwistBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letterwise bend of the total-zero projection on the carriers of a fine cut (Lemma 15.17)

See Lemmas 15.17 and 15.16.

On the carriers of a fine cut the middle exchange of two host letters is the middle exchange `twistMid` of the twist
`τ = d.exch false true` (`cTwist_mat`), so the total-zero projection is `Wᴴ (P_R ⊗ P_L) W` with
`P_i = Σ_x A_xᵀ ⊗ A_x` (`cTotalZero_mat`); the coordinate host cup is `Wᴴ (δ_R ⊗ δ_L)`. The transposes of the atoms
are atoms (`codeAtom_transpose`). Hence:

* **`cTotalZero_letterBend`**: when the atoms of the two strands pass `τ` literally,
  `(ĉ ⊗ ĉ) Φᵀ = Φ (ĉ ⊗ ĉ)` for `Φ = mat cTotalZero` and `ĉ = cupMat (Wᴴ (δ_R ⊗ δ_L))`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Decision.Spaces.Pair
  SymPlGH.CopyPartition
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The transpose of an atom is an atom**: `A_xᵀ = A_(σ x)`, the atoms being self-adjoint. -/
theorem codeAtom_transpose (i : Bool) (x : Fin (d.s i)) :
    ((d.D i).codeAtom x)ᵀ = (d.D i).codeAtom (d.atomConj i x) := by
  rw [← d.codeAtom_map_star i x]
  have h := ((d.D i).codeAtom_hermitian x).eq
  ext a b
  have e := congrFun (congrFun h b) a
  simp only [Matrix.conjTranspose_apply] at e
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact e.symm

end FineCodeData

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The middle exchange of two host carriers is the middle exchange of the twist.** -/
theorem cTwist_mat : PassedCarrier.mat c.cTwist = twistMid (d.exch false true) := by
  ext ⟨⟨r, r'⟩, ⟨l, l'⟩⟩ ⟨⟨s, k⟩, ⟨s', k'⟩⟩
  simp only [cTwist, Fine.twist, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_id,
    PassedCarrier.mat_associator_hom, PassedCarrier.mat_associator_inv, SymPlGH.Evaluation.Frames.Coord.permMatrix_mul,
    SymPlGH.Evaluation.Frames.Coord.mul_permMatrix, cExch]
  rfl

/-- **The total-zero projection of two host carriers** is `Wᴴ (P_R ⊗ P_L) W`, `P_i = Σ_x A_xᵀ ⊗ A_x`. -/
theorem cTotalZero_mat : PassedCarrier.mat c.cTotalZero =
    (twistMid (d.exch false true))ᴴ * ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
      (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) * twistMid (d.exch false true) := by
  simp only [cTotalZero, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_adj, cTwist_mat]
  rfl

/-- **The letterwise bend of the total-zero projection on the carriers** (Lemma 15.17): when the atoms of the two
strands pass the twist `τ = d.exch false true` literally, `(ĉ ⊗ ĉ) Φᵀ = Φ (ĉ ⊗ ĉ)` for `Φ = mat cTotalZero` and the
coordinate host cup `ĉ = cupMat (Wᴴ (δ_R ⊗ δ_L))`. -/
theorem cTotalZero_letterBend
    (hR : ∀ x, d.exch false true * ((1 : Matrix (FineProbeLabel S T false) (FineProbeLabel S T false) ℂ) ⊗ₖ
      (d.D true).codeAtom x) = ((d.D true).codeAtom x ⊗ₖ
        (1 : Matrix (FineProbeLabel S T false) (FineProbeLabel S T false) ℂ)) * d.exch false true)
    (hL : ∀ y, d.exch false true * ((d.D false).codeAtom y ⊗ₖ
      (1 : Matrix (FineProbeLabel S T true) (FineProbeLabel S T true) ℂ)) =
        ((1 : Matrix (FineProbeLabel S T true) (FineProbeLabel S T true) ℂ) ⊗ₖ (d.D false).codeAtom y) *
          d.exch false true) :
    (cupMat ((twistMid (d.exch false true))ᴴ * cupRL) ⊗ₖ cupMat ((twistMid (d.exch false true))ᴴ * cupRL)) *
        (PassedCarrier.mat c.cTotalZero)ᵀ =
      PassedCarrier.mat c.cTotalZero *
        (cupMat ((twistMid (d.exch false true))ᴴ * cupRL) ⊗ₖ cupMat ((twistMid (d.exch false true))ᴴ * cupRL)) := by
  rw [cTotalZero_mat]
  exact totalZero_letterBend (d.exch false true) (d.F.exchange false true).iso (d.F.exchange false true).coiso
    (fun x => (d.D true).codeAtom x) (fun y => (d.D false).codeAtom y) (d.atomConj true) (d.atomConj false)
    (d.codeAtom_transpose true) (d.codeAtom_transpose false) hR hL

end FineCut

end SymPlGH.Evaluation.Odd.Fine
