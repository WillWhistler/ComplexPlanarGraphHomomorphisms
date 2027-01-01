module

public import SymPlGH.Evaluation.Odd.Fine.CodeData
public import SymPlGH.Evaluation.Odd.Fine.AtomCopyCoord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The uniform atoms of the two maximal codes of a fine code datum (Section 15)

Lemma 15.16 (the code of a maximal anchored expectation is spanned by its atoms, orthogonal
idempotents of one rank when the multiplicities are one and the blocks have one size), Lemma 15.16 (the fine family with
its two maximal codes).

* `FineCodeData.B_eq_atomColMat`: the atom chart of a strand is the matrix of the atom columns of its code atoms;
* `FineCodeData.uniformAtoms`: **the code atoms of a strand are uniform atoms of its code projection**;
* `FineCodeData.starUniformAtoms`: **their conjugates are uniform atoms of the conjugate code projection**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

namespace FineCodeData

/-- **The atom chart of a strand is the matrix of the atom columns of its code atoms.** -/
theorem B_eq_atomColMat (i : Bool) : d.B i = atomColMat (d.D i).codeAtom ((d.D i).size (d.root i)) := by
  ext y g
  rfl

/-- **The code projection of a strand from its code atoms**: `Σ_a r⁻¹ vec P_a vec P_aᴴ`, `r` the common size. -/
theorem commutantChannel_eq_atoms (i : Bool) : (d.D i).commutantChannel =
    Matrix.of fun y z => ∑ g, (((d.D i).size (d.root i) : ℕ) : ℂ)⁻¹ *
      ((d.D i).codeAtom g y.1 y.2 * star ((d.D i).codeAtom g z.1 z.2)) := by
  rw [← d.B_projection i, B_eq_atomColMat]
  exact atomColMat_mul_conjTranspose

/-- The code atoms have trace the size of the root. -/
theorem codeAtom_trace_eq (i : Bool) (g : Fin (d.D i).blockCount) :
    ((d.D i).codeAtom g).trace = (((d.D i).size (d.root i) : ℕ) : ℂ) := by
  rw [(d.D i).codeAtom_trace, d.one i g, Nat.mul_one, d.sizes i g (d.root i)]

/-- **The code atoms of a strand are uniform atoms of its code projection** (Lemma 15.16). -/
def uniformAtoms (i : Bool) : UniformAtoms (FineProbeLabel S T i) (d.D i).commutantChannel where
  G := Fin (d.D i).blockCount
  P := (d.D i).codeAtom
  r := (d.D i).size (d.root i)
  herm := (d.D i).codeAtom_hermitian
  mul g h := ((d.D i).codeAtom_mul g h).trans (if_congr Iff.rfl rfl rfl)
  tr := d.codeAtom_trace_eq i
  pos := (d.D i).size_pos (d.root i)
  sum := (d.D i).codeAtom_sum
  proj := d.commutantChannel_eq_atoms i

/-- **The conjugates of the code atoms of a strand are uniform atoms of the conjugate code projection.** -/
def starUniformAtoms (i : Bool) : UniformAtoms (FineProbeLabel S T i) ((d.D i).commutantChannel.map star) where
  G := Fin (d.D i).blockCount
  P g := ((d.D i).codeAtom g).map star
  r := (d.D i).size (d.root i)
  herm g := ((d.D i).codeAtom_hermitian g).map star fun _ => rfl
  mul g h := by
    change ((d.D i).codeAtom g).map (starRingEnd ℂ) * ((d.D i).codeAtom h).map (starRingEnd ℂ) =
      if g = h then ((d.D i).codeAtom g).map (starRingEnd ℂ) else 0
    rw [← Matrix.map_mul, (d.D i).codeAtom_mul]
    split_ifs
    · rfl
    · exact Matrix.map_zero _ (map_zero _)
  tr g := by
    change (((d.D i).codeAtom g).map (starRingEnd ℂ)).trace = _
    calc (((d.D i).codeAtom g).map (starRingEnd ℂ)).trace = starRingEnd ℂ ((d.D i).codeAtom g).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
      _ = _ := by rw [d.codeAtom_trace_eq i g, map_natCast]
  pos := (d.D i).size_pos (d.root i)
  sum := by
    change ∑ g, ((d.D i).codeAtom g).map (starRingEnd ℂ) = 1
    have h := congrArg (fun A => A.map (starRingEnd ℂ)) (d.D i).codeAtom_sum
    simp only [Matrix.map_one _ (map_zero _) (map_one _)] at h
    rw [← h]
    ext y z
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
  proj := by
    rw [d.commutantChannel_eq_atoms i]
    ext y z
    simp only [Matrix.map_apply, Matrix.of_apply, star_sum, star_mul', star_inv₀, star_natCast, star_star]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
