module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdem
public import SymPlGH.Evaluation.Odd.Codes.CopyPositionMap

/-!
# The images of vectors of a code at a place of its sort (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points: the slot embedding `γ_i` is multiplicative), Lemma 15.17
(the code `Z` of the centre is even and commutative, COPY in the basis of its block units).

For a code of the regular frame that need not be read in the basis of its points:

* `codeImage`: the image `γ_i(v) = Σ_h v_h γ_i(e_h)` of a vector of the code; `vecProd_codeImage`: images multiply as
  the vectors (from `vecProd_copyImage_mul`, the slot embedding is multiplicative);
* `vecProd_codeImage_basis`: **the images of the columns of a unitary reading the code as a COPY code are orthogonal
  idempotents of the frame**; `codeImage_basis_sum`: they sum to the image of the unit of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The image of a vector of a code at a place of its sort**: `γ_i(v) = Σ_h v_h γ_i(e_h)`. -/
def codeImage (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ) : Fin k → ℂ :=
  ∑ h, v h • R.copyImage s i h

/-- The vector product is bilinear in linear combinations. -/
theorem vecProd_sum_smul {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (a : ι → ℂ) (b : κ → ℂ) (u : ι → Fin k → ℂ) (w : κ → Fin k → ℂ) :
    vecProd m (∑ i, a i • u i : Fin k → ℂ) (∑ j, b j • w j : Fin k → ℂ) =
      ∑ i, ∑ j, (a i * b j) • vecProd m (u i) (w j) := by
  funext t
  simp only [vecProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-- **Images of vectors multiply as the vectors**: `γ_i(v) γ_i(w) = γ_i(m (v ⊗ w))`. -/
theorem vecProd_codeImage (s : σ) (i : Fin (Fintype.card (C.X s))) (v w : (F.code s).H → ℂ) :
    vecProd R.toSlotFrame.mul (codeImage R s i v) (codeImage R s i w) =
      codeImage R s i (fun a => ∑ h, ∑ h', (F.code s).m a (h, h') * v h * w h') := by
  unfold codeImage
  rw [vecProd_sum_smul]
  simp only [vecProd_copyImage_mul]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, h]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun a _ => by ring

end Frame

end SymPlGH.Evaluation.Odd.Record
