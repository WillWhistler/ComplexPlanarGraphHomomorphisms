module

public import SymPlGH.Paper.Section15PiecesNumberedComm
public import SymPlGH.Paper.Section15PiecesHomInput

/-!
# The dimension count for a numbered piece
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily ptrL ptrR)
open scoped Matrix Kronecker

variable {σ Y : Type} [Fintype σ] [DecidableEq σ] [Fintype Y] [DecidableEq Y]
    {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k) (V : F.Carrier Y)
    (G : Matrix (Fin k × Y) (Fin k × Y) ℂ) (e : Fin k → ℂ)

local notation "A₀" => frobRegAlg R
local notation "P₀" => frobRefPass R V
local notation "ρ₀" => numberedRightAct A₀ P₀
local notation "L₀" => (leftMulR A₀ e ⊗ₖ (1 : Matrix Y Y ℂ))
local notation "E₀" => (L₀ * G)

/-- **Step 9 (i) and the surjectivity in (ii)** for any numbered carrier.
The two partial trace identities in Step 6 and the chart in Step 8 imply a right
cut and identify the image with all endomorphisms of the cut right module. -/
theorem numbered_cut_and_onto
    (hG : G * G = G) (hg : Gᴴ = G) (hgc : ∀ z, G * ρ₀ z = ρ₀ z * G)
    (he2 : regAlgProd A₀ e e = e) (he : regAlgStar A₀ e = e) (hL : L₀ * G = G * L₀)
    (sp' sp : Fin k → ℂ) (hle : regAlgProd A₀ e sp' = e) (hs : G * ρ₀ sp = G)
    (d : ℂ) (hR : ptrR G = d • leftMulR A₀ sp')
    (hL' : ptrL (R.carrierPass V * G * (R.carrierPass V)ᴴ) = d • leftMulR A₀ sp)
    {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (ch : D →ₗ[ℂ] Matrix (Fin k × Y) (Fin k × Y) ℂ) (hinj : Function.Injective ch)
    (hc : ∀ x, E₀ * ch x = ch x ∧ ch x * E₀ = ch x ∧ ∀ z, ch x * ρ₀ z = ρ₀ z * ch x)
    (hd : (Module.finrank ℂ D : ℂ) = d ^ 2 * (leftMulR A₀ e).trace) :
    (∃ r, RegAlgCentral A₀ r ∧ regAlgProd A₀ r r = r ∧ regAlgStar A₀ r = r ∧ G * ρ₀ r = E₀) ∧
    (∀ T, T ∈ LinearMap.range ch ↔ E₀ * T = T ∧ T * E₀ = T ∧ ∀ z, T * ρ₀ z = ρ₀ z * T) := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hF : ∀ a b c d, ∑ t, star ((A₀).mul t (a, b)) * (A₀).mul t (c, d) =
      ∑ q, (A₀).mul a (c, q) * star ((A₀).mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul R.ι) R.frobenius.frobenius
  have hρ : ∀ z, ρ₀ z = SymPlGH.Evaluation.Odd.Record.passRightAct A₀ P₀ z :=
    fun z => (SymPlGH.Paper.passRightAct_eq_numbered _ hA hmu P₀
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R V)) (frobRefPass_unit R V) z).symm
  have hid : L₀ * L₀ = L₀ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd _ hA, he2]
  have hE : E₀ * E₀ = E₀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L₀ G L₀, ← hL, ← Matrix.mul_assoc, hid,
      Matrix.mul_assoc, hG]
  have hE' : E₀ᴴ = E₀ := by
    rw [Matrix.conjTranspose_mul, hg, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      frobRegAlg_leftMulR_adj, he, hL]
  have hec : ∀ z, E₀ * ρ₀ z = ρ₀ z * E₀ := by
    intro z
    rw [Matrix.mul_assoc, hgc z, ← Matrix.mul_assoc, numbered_left_right_comm _ hA, Matrix.mul_assoc]
  refine regular_cut_and_onto A₀ hA hmu (frobRegAlg_leftMulR_adj R)
    (fun x => ⟨_, rightMulR_conjTranspose_star _ hF hmu x⟩) P₀ rfl ρ₀ hρ G E₀
    hG hE hg hE' hgc hec (by rw [Matrix.mul_assoc, hG]) sp d ?_ hs (LinearMap.range ch) ?_ ?_
  · exact fun a b => congrFun (congrFun hL' a) b
  · rintro _ ⟨x, rfl⟩
    exact hc x
  · exact cut_dim_of_ptr G (leftMulR A₀ sp') d (fun a b => congrFun (congrFun hR a) b)
      (leftMulR A₀ e) (by rw [← leftMulR_regAlgProd _ hA, hle]) ch hinj hd

end SymPlGH.Paper.Section15Steps

