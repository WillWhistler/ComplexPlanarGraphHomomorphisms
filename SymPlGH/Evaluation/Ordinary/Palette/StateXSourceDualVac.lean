module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceDual

/-!
# The maps of the four source relations preserve the vacuum

Lemma 17.20 (the map `Φ a` lies in `N`), for the maps `Ψ` and `Φ` of the
source relations on both odd strands (`psiH_vacuum`, `phiUH_vacuum`).

* The crossing past `X̄` commutes with the edge as the crossing past `X` does (`crossClassX_false_source_comm`): its
  blocks are the adjoints, and the crossing past `X` commutes with `U* = Ū`.
* The source conjugate of the left action with the edge on the left is the conjugate of the source relation of the
  left action for the conjugate datum `S̄` (`conjTri`; for `U^*` the argument is the same with `conj(S)`), whose
  four-cycle blocks are the blocks with the strands exchanged (`fourBlock_conjTri`), so `Φ` preserves the vacuum by
  `phi_range_host` for `S̄`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

section Host

variable {n : ℕ} (D : TriangleData n)

/-- **The conjugate datum** `S̄`. -/
def conjTri : TriangleData n where
  H := D.H.map star
  scale := D.scale
  order_pos := D.order_pos
  scale_sq := D.scale_sq
  scale_real := D.scale_real
  symmetric a b := by simp only [map_apply, D.symmetric a b]
  diagonal_one a := by simp only [map_apply, D.diagonal_one a, star_one]
  row_hadamard := by
    ext a b
    have h := congrArg star (congrFun (congrFun D.row_hadamard a) b)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, star_sum, star_mul',
      star_star] at h
    simp only [Matrix.mul_apply, conjTranspose_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, star_star]
    rw [h]
    split_ifs <;> simp
  entry_unit a b := by
    simp only [map_apply, star_star]
    rw [mul_comm]
    exact D.entry_unit a b

/-- The source matrix of the conjugate triangle data is the adjoint source matrix. -/
theorem sourceMat_conjTri : sourceMat (conjTri D) = (sourceMat D)ᴴ := by
  ext a b
  simp only [sourceMat, conjTri, Matrix.smul_apply, smul_eq_mul, map_apply, conjTranspose_apply, star_mul',
    star_scale_inv, D.symmetric a b]

/-- The four-cycle blocks of the conjugate triangle data are the transposed blocks. -/
theorem fourBlock_conjTri (y x : Fin n) : fourBlock (conjTri D) y x = fourBlock D x y := by
  ext e a
  simp only [fourBlock, fourCycle, conjTri, map_apply, star_star]
  rw [D.symmetric y e, D.symmetric a x, D.symmetric y a, D.symmetric e x]
  ring

/-- **A map of the pair commutes with `V ⊗ 1` against `1 ⊗ V` when its blocks do.** -/
theorem comm_of_block (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ y x e' e, ∑ k, C (y, e') (e, k) * V k x = ∑ k, V y k * C (k, e') (e, x)) :
    C * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) = (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C := by
  ext ⟨y, e'⟩ ⟨e, x⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h y x e' e

end Host

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The crossing past `X̄` commutes with the edge.** -/
theorem crossClassX_false_source_comm :
    crossClassX P words false * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ sourceMat P.tri) =
      (sourceMat P.tri ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * crossClassX P words false := by
  have hH := comm_conjTranspose (crossClassX P words true) (sourceMat P.tri) (sourceMat_mul_conjTranspose P.tri)
    (sourceMat_conjTranspose_mul P.tri) (crossClassX_source_comm P words)
  refine comm_of_block _ _ fun y x e' e => ?_
  have h := congrArg star (block_comm (crossClassX P words true) (sourceMat P.tri)ᴴ hH y x e e')
  simp only [star_sum, star_mul', conjTranspose_apply, star_star] at h
  have hb : ∀ y' x' e₁ e₂, crossClassX P words false (y', e₁) (e₂, x') =
      star (crossClassX P words true (y', e₂) (e₁, x')) := fun y' x' e₁ e₂ => by
    have := congrFun (congrFun (crossClassX_false_eq P words y' x') e₁) e₂
    simpa [oddPassBlock, conjTranspose_apply] using this
  simp only [hb]
  have hs : ∀ i j, sourceMat P.tri i j = sourceMat P.tri j i := fun i j => by
    simp only [sourceMat, Matrix.smul_apply, P.tri.symmetric i j]
  calc ∑ k, star (crossClassX P words true (y, e) (e', k)) * sourceMat P.tri k x
      = ∑ k, star (crossClassX P words true (y, e) (e', k)) * sourceMat P.tri x k :=
        Finset.sum_congr rfl fun k _ => by rw [hs k x]
    _ = ∑ k, sourceMat P.tri k y * star (crossClassX P words true (k, e) (e', x)) := h
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [hs k y]

variable {words}

/-- The host matrix of `psiH` is the `psi` host of the odd crossing. -/
theorem hostA_psiH_eq (o : Bool) : hostA P words (psiH P words o) = psiHost P.tri (crossClassX P words o) :=
  hostA_psiH P words o

/-- The host matrix of `phiUH` is the `phi` host of the conjugate data. -/
theorem hostA_phiUH_eq (o : Bool) :
    hostA P words (phiUH P words o) = phiHost (conjTri P.tri) (crossClassX P words o) := by
  rw [hostA_phiUH]
  simp only [phiHost, sourceMat_conjTri, conjTranspose_conjTranspose]
  rfl

/-- The vacuum atom is invariant under the pass blocks of the odd crossing of orientation `false`. -/
theorem false_vac_cross_vac (y x : Fin L.order) :
    P.atoms.P P.atoms.vac * (oddPassBlock (crossClassX P words false) y x * P.atoms.P P.atoms.vac) =
      oddPassBlock (crossClassX P words false) y x * P.atoms.P P.atoms.vac := by
  have hc := congrArg conjTranspose (cross_vac_comm P words y x)
  rw [conjTranspose_mul, conjTranspose_mul, P.atoms.herm] at hc
  rw [crossClassX_false_eq, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, P.atoms.idem]

/-- The odd crossing commutes with the conjugate host. -/
theorem crossClassX_comm_conj (o : Bool) :
    crossClassX P words o * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ sourceMat (conjTri P.tri)) =
      (sourceMat (conjTri P.tri) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * crossClassX P words o := by
  rw [sourceMat_conjTri]
  refine comm_conjTranspose _ _ (sourceMat_mul_conjTranspose P.tri) (sourceMat_conjTranspose_mul P.tri) ?_
  cases o
  · exact crossClassX_false_source_comm P words
  · exact crossClassX_source_comm P words

/-- **`Ψ` maps the vacuum into itself on both odd strands** (Lemma 17.20). -/
theorem psiH_vacuum (o : Bool) (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words Q₀ (hcomp P words (psiH P words o) Q₀) = hcomp P words Q₀ (psiH P words o) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((Q₀.1 * (psiH P words o).1) * Q₀.1) = stateExp P words ((psiH P words o).1 * Q₀.1)
  rw [stateExp_mul, stateExp_mul, stateExp_mul]
  change hostA P words Q₀ * hostA P words (psiH P words o) * hostA P words Q₀ =
    hostA P words (psiH P words o) * hostA P words Q₀
  rw [hQ, hostA_psiH_eq, Matrix.mul_assoc]
  cases o
  · exact psi_range_host (fun y x => by have := hblockR_false_vac P Q₀ hQ y x; rwa [hQ] at this)
      (crossClassX_false_source_comm P words) (false_vac_cross_vac P)
  · exact psi_range_host (fun y x => by have := hblock_vacuum_atom P Q₀ hQ y x; rwa [hQ] at this)
      (crossClassX_source_comm P words) (vac_cross_vac P)

/-- **`Φ` maps the vacuum into itself on both odd strands** (Lemma 17.20). -/
theorem phiUH_vacuum (o : Bool) (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even))
      (Word.letter (some CompiledLetter.even))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words Q₀ (hcomp P words (phiUH P words o) Q₀) = hcomp P words Q₀ (phiUH P words o) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((Q₀.1 * (phiUH P words o).1) * Q₀.1) = stateExp P words ((phiUH P words o).1 * Q₀.1)
  rw [stateExp_mul, stateExp_mul, stateExp_mul]
  change hostA P words Q₀ * hostA P words (phiUH P words o) * hostA P words Q₀ =
    hostA P words (phiUH P words o) * hostA P words Q₀
  rw [hQ, hostA_phiUH_eq, Matrix.mul_assoc]
  cases o
  · refine phi_range_host (C := crossClassX P words true) (crossClassX_false_eq P words) (fun y x => ?_)
      (crossClassX_comm_conj P true) (vac_cross_vac P)
    have := hblockL_false_vac P Q₀ hQ y x
    rw [hQ, crossClassX_false_eq, conjTranspose_conjTranspose] at this
    rw [fourBlock_conjTri]
    exact this
  · refine phi_range_host (C := crossClassX P words false) (fun y x => ?_) (fun y x => ?_)
      (crossClassX_comm_conj P false) (false_vac_cross_vac P)
    · rw [crossClassX_false_eq, conjTranspose_conjTranspose]
    · have := hblockL_true_vac P Q₀ hQ y x
      rw [hQ] at this
      rw [fourBlock_conjTri, crossClassX_false_eq]
      exact this

end SymPlGH.Evaluation.Ordinary.Palette
