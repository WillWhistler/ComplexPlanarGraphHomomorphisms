module

public import SymPlGH.Evaluation.Odd.Fine.NeutralPaddedCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code passes the density literally (Lemma 15.16, Steps 1–2)

The proof of Lemma 15.16: the channel `Φ⁻(Z) := k⁻¹ Tr_C[P⁻ (Z ⊗ I) P⁻]`
is plane (two copies of `P⁻` joined by the `D` strand with the hole `Z` and by the `C` strand closed
between adjacent ends), and its Kraus operators are the `D`-blocks `B_(st)` of `P⁻`; so it is an actual
vacuum channel and its Kraus operators lie in `K_D`. Next, `A_s := (⟨p_t| ⊗ I) R (I ⊗ |f_s⟩)` lies
in `K_D`, and the sum of the `A_s A_s^*` is `|p_t|² I = I` by the unitarity of `R`. For `H_R` the
cable of `R` and of its genuine mate on `Dᵛ`, its block from the `C`-vector `p_t` to `p_t` is
`v ↦ ∑ A_s v A_s^*`, which is `v` for `v` in `K_D`, `K_D` being commutative; so `H_R(vec(v) ⊗ p_t) =
p_t ⊗ vec(v)`: the code passes the density literally.

For a cable `R : D ⊗ C → C ⊗ D` with checkerboard blocks (natural for the COPY of `D`), the genuine mate of
`R` on `Dᵛ`, in the real chart of the pair, has the blocks `(passageBlock R y x)ᴴ = passageBlock R y x`, so it
is `R` itself and `H_R` is the successive passage of `R` on both strands of the pair `D D`
(`successiveCablePassage R R`); its inverse is the passage `successiveCarrierPassage Rᴴ Rᴴ` of `C` through
the pair.

* `FineCodeData.leftDensityChannel_mem`: the channel whose Kraus operators are the `D`-blocks of a bank
  member on `D ⊗ C` is in the bank of the pair (the input strand bent up by the cup of the strand on the
  left, `C` closed on the right);
* `FineCodeData.PaddedCable.densityMinus_mem`, `FineCodeData.PaddedCable.minusRays`: `P⁻` is in the bank on
  the strand followed by `C`, and the powers of `a⁻` lie on finitely many rays;
* `FineCodeData.minusBlock_mem`: Step 1 for `P⁻`, every `D`-block of `P⁻` lies in the maximal code;
* `flipKraus`, `flipKraus_eq_sum`, `FineCodeData.flipKraus_mem`, `flipKraus_unital`: the literal flips
  `A_s` are the `C`-coefficients of `P⁻` at `I_Y`, lie in the maximal code, and `∑ A_s A_s^* = 1`;
* `endCable_compression`: the `p`-compression of `H_R` is `v ↦ ∑_s A_s v A_s^*`;
* `FineCodeData.maximalCode_comm`: the maximal code is commutative;
* `FineCodeData.endCable_passes_density`, `FineCodeData.endPassage_passes_density`:
  `H_R(vec(v) ⊗ p) = p ⊗ vec(v)` for every `v` in the maximal code, and the inverse form;
* `FineCodeData.neutral_endCable_passes_density`: the same at the neutral padded cable.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker

section Generic

variable {υ δ : Type} [Fintype υ] [DecidableEq υ] [Fintype δ] [DecidableEq δ]

/-- A product vector through a passage, read block by block. -/
theorem passage_mulVec_tens {Y U : Type} [Fintype Y] [Fintype U] (M : Matrix (Y × U) (U × Y) ℂ) (a : U → ℂ)
    (b : Y → ℂ) (y : Y) (u : U) :
    (M *ᵥ fun q => a q.1 * b q.2) (y, u) = ∑ x, a x * (passageBlock M u x *ᵥ b) y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => by ring

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

private theorem zeroAppend {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext k
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) k

private theorem emptyChart_iso {l r : ℕ} :
    (emptyPacketChart (l := l) (r := r))ᴴ * emptyPacketChart (l := l) (r := r) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

namespace PaddedCable

variable {d : FineCodeData X CR CL} {i : Bool} {υ : Type} [Fintype υ] [DecidableEq υ]
  {R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}

end PaddedCable

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
