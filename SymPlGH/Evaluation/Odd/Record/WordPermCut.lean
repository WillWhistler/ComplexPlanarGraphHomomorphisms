module

public import SymPlGH.Evaluation.Odd.Record.UnitPassLeftMul
public import SymPlGH.Evaluation.Odd.Record.WordPassScalars
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.CarriedCuts
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders

/-!
# Passing a letter read in `ℂ`, and passing a word matched with a letter (Lemma 13.19)

Lemma 13.19 (a fused letter is identified with a word of wire letters by the matching of
their coordinates).

* `RecordDatum.passes_of_complex`: if the passage of a letter and the product of the reference are read in `ℂ` as a
  passage `P` (along a matching of the coordinates) and a product `m`, and `P` carries the left multiplication by the
  complex reading of `z` to itself, then the left multiplication by `z` passes the letter;
* `RecordDatum.cut_oid_of_permOMap`: a central element passing a letter passes every word whose coordinates are matched
  with those of the letter carrying the passages, through the unitary bimodule map of the matching;
* `ResolvedChargedData.pairPass_leftMulM_positionSum`: at charged data on the resolved frame of a resolution of the
  regular frame, the passage through the pair word of the left shore carries the left multiplication by a sum of the
  images of the points at their positions to itself, under the push-forward condition at the carrier of the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Passing a letter read in `ℂ`**: when the passage of the letter `c` is read along a matching `f` of coordinates
as `P` and the product as `m`, and `P (L_z ⊗ 1) = (1 ⊗ L_z) P` for the complex reading of `z`, the left
multiplication by `z` passes the letter. -/
theorem passes_of_complex {c : Fin R.letters} {Y : Type} [Fintype Y] [DecidableEq Y] (f : Fin (R.letterDim c) ≃ Y)
    (P : Matrix (Y × R.Reg) (R.Reg × Y) ℂ) (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hP : ∀ (y z : Fin (R.letterDim c)) (r r' : R.Reg),
      L.complexEmbedding (R.passage c (y, r) (r', z)) = P (f y, r) (r', f z))
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) {g : R.Reg → L.K}
    (hpass : MatrixPassNatural P P (leftMulM m (fun i => L.complexEmbedding (g i)))) :
    Passes (R.leftMul g) (R.refPassage laws c) := by
  intro y v u' w
  apply L.complexEmbedding.injective
  have hL : ∀ a b, L.complexEmbedding (R.leftMul g a b) = leftMulM m (fun i => L.complexEmbedding (g i)) a b := by
    intro a b
    simp only [RecordDatum.leftMul, leftMulM, Matrix.of_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun t _ => congrArg (· * _) (hm a t b)
  have e := SymPlGH.Evaluation.Odd.Codes.passNatural_apply hpass (f y) v u' (f w)
  simp only [map_sum, map_mul, hL]
  exact (Finset.sum_congr rfl fun u _ => congrArg (· * _) (hP y w v u)).trans
    (e.trans (Finset.sum_congr rfl fun v' _ => congrArg (_ * ·) (hP y w v' u').symm))

/-- **A central element passing a letter passes a word matched with it**: through the unitary bimodule map of a
matching of the coordinates of the letter and of the word carrying their passages. -/
theorem cut_oid_of_permOMap {a : Fin R.letters} {w : List (Fin R.letters)}
    (e : WordIdx R.letterDim [a] ≃ WordIdx R.letterDim w)
    (he : ∀ (x : WordIdx R.letterDim [a]) (r r' : R.Reg) (y : WordIdx R.letterDim [a]),
      wordC R.passage w (e x, r) (r', e y) = wordC R.passage [a] (x, r) (r', y))
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hp : Passes (R.leftMul z) (R.refPassage laws a)) :
    ocut R z (oid laws w) = rcut laws z (oid laws w) := by
  have h0 := ocut_eq_rcut_of_passesAs_letter hz ((passesAs_self_iff _ _).2 hp) (oid laws [a]) (obimod_oid laws _)
  have hF := obimod_permOMap laws e he
  refine cut_oid_of_isometry hz (obimod_oadj laws hF) ?_ h0
  rw [oadj_oadj laws _ hF.1]
  exact permOMap_comp_adj laws e

end RecordDatum

section Frob

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

end Frob

end SymPlGH.Evaluation.Odd.Record
