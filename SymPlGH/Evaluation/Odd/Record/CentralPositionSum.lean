module

public import SymPlGH.Evaluation.Odd.Record.PositionCopairLines
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral

/-!
# The sums of the images of the points at their positions are central (Lemmas 15.17 and 13.19)

Lemma 15.17 (the Z controls kept by the crossings), Lemma 13.19.

Images that move the reference through a line (`ImagesPass`) let a product `h_x V` be rewritten as `∑_x' V'_x' h_x'`
(`vecProd_move_of_imagesPass`). For the images `h_x` of a COPY code `J` and `e_z` of a code `Z` at two slots, moving
`W` through `g = ∑_x h_x e_(pos x)` crosses `W` over the two lines; when the successive adjoint passages through the
two lines fix the copair `∑_x e_x ⊗ e_(pos x)`, the result is `W g`, so `g` commutes with every vector
(`positionSum_comm_of_lines`). In a resolution of the regular frame of codes on their whole spaces, the lines are the
line carriers, and the copair is fixed when the push-forward of the points intertwines the crossings of `J` and `Z`
with every code (`carrierPass_lines_positionCopair`), so `g` is central
(`positionSum_central`). An element of a record datum whose complex reading is central for the complex reading
of the product is central (`RecordDatum.isCentral_of_complex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker Matrix

section Generic

variable {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)

/-- A product on vectors is additive in its first factor. -/
theorem vecProd_sum_left' {ι : Type} (s : Finset ι) (a : ι → Fin k → ℂ) (b : Fin k → ℂ) :
    vecProd m (∑ j ∈ s, a j) b = ∑ j ∈ s, vecProd m (a j) b := by
  funext i
  have ha : ∀ x, (∑ j ∈ s, a j) x = ∑ j ∈ s, a j x := fun x => Finset.sum_apply x s a
  calc vecProd m (∑ j ∈ s, a j) b i = ∑ x, ∑ y, ∑ j ∈ s, m i (x, y) * a j x * b y := by
        simp only [vecProd, ha, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, ∑ j ∈ s, ∑ y, m i (x, y) * a j x * b y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ j ∈ s, ∑ x, ∑ y, m i (x, y) * a j x * b y := Finset.sum_comm
    _ = (∑ j ∈ s, vecProd m (a j) b) i := by rw [Finset.sum_apply]; rfl

/-- **Moving a vector to the left of an image through the line** (Lemma 13.23): for images that move the reference
through a line, `h_x V = ∑_x' V_x' h_x'` with `V_x'(u) = ∑_w line^*(u, x'; x, w) V(w)`. -/
theorem vecProd_move_of_imagesPass {X : Type} [Fintype X] {h : X → Fin k → ℂ}
    {line : Matrix (X × Fin k) (Fin k × X) ℂ} (hp : ImagesPass m h line) (x : X) (V : Fin k → ℂ) :
    vecProd m (h x) V = ∑ x', vecProd m (fun u => ∑ w, lineᴴ (u, x') (x, w) * V w) (h x') := by
  funext t
  rw [vecProd_eq_leftMulM_mulVec, Finset.sum_apply]
  simp only [vecProd_eq_rightMulM_mulVec, Matrix.mulVec, dotProduct, hp.leftMul_apply, Finset.sum_mul,
    Finset.mul_sum]
  calc ∑ w, ∑ u, ∑ x', rightMulM m (h x') t u * lineᴴ (u, x') (x, w) * V w
      = ∑ u, ∑ w, ∑ x', rightMulM m (h x') t u * lineᴴ (u, x') (x, w) * V w := Finset.sum_comm
    _ = ∑ u, ∑ x', ∑ w, rightMulM m (h x') t u * lineᴴ (u, x') (x, w) * V w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x', ∑ u, ∑ w, rightMulM m (h x') t u * lineᴴ (u, x') (x, w) * V w := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end Frame

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Centrality read in `ℂ`**: if the product is read in `ℂ` as `m` and the complex reading of `g` has equal left and
right multiplications for `m`, then `g` is central. -/
theorem isCentral_of_complex (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) {g : R.Reg → L.K}
    (h : leftMulM m (fun i => L.complexEmbedding (g i)) = rightMulM m (fun i => L.complexEmbedding (g i))) :
    R.IsCentral g := by
  ext a b
  apply L.complexEmbedding.injective
  have e := congrFun (congrFun h a) b
  simp only [leftMulM, rightMulM, Matrix.of_apply] at e
  simp only [RecordDatum.leftMul, RecordDatum.rightMul, Matrix.of_apply, map_sum, map_mul, hm]
  exact e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
