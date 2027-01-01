module

public import SymPlGH.Evaluation.Odd.Fine.PairReadsMat
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedKron

/-!
# The bimodule matrix of a map read at the last two slots over one point (Lemma 15.17, Lemma 15.16)

Lemma 15.17 (in its proof, the base change: the realization at the last pair of slots),
Section 15 (the maps cut by `e` live over the copied points).

For a map `φ` read at the last two slots as `diag(1_{x₀}) ⊗ C` (`PairReads`):

* `mat_eq_of_pairReads_point`: **the bimodule matrix of `φ` is the compression of `1 ⊗ C`** by `((Π ι) ⊗ 1) W ι_w`,
  `Π` the opened indicator of `x₀` (`openInd`), `ι` the regular isometry, `W_w ι_w` the coordinate isometry of the
  word, `1` on the tuples of all slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

variable {R hV hp P pass}

/-- **The bimodule matrix of a map read over one point of the last two slots** is the compression through the coordinate
isometries `W ι` of `((Π ι) ⊗ 1)ᴴ (1 ⊗ C) ((Π ι) ⊗ 1)`, `Π` the opened indicator of the point and `1` on the tuples of
all slots. -/
theorem mat_eq_of_pairReads_point {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v} {x₀ : F.Tup (lastTwo sort)}
    {C : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ
      (Matrix.diagonal (fun x => if x = x₀ then (1 : ℂ) else 0) ⊗ₖ C)) :
    BimCat.mat φ.hom = (BimCat.mat (wordIso R hV hp P pass v).hom)ᴴ *
        (show Matrix (wordOpen R hV hp P pass v).bim.ι (wordOpen R hV hp P pass u).bim.ι ℂ from
          (wordData R hV hp P pass v).Wᴴ *
            (show Matrix (Fin k × (wordData R hV hp P pass v).Y) (Fin k × (wordData R hV hp P pass u).Y) ℂ from
              ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
                ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ C) *
                ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) *
            (wordData R hV hp P pass u).W) *
          BimCat.mat (wordIso R hV hp P pass u).hom := by
  obtain ⟨M, hpo, hmat⟩ := mat_eq_of_pairReads h
  have hM : M = openInd sort x₀ ⊗ₖ C := PairOpened.left_unique hpo (pairOpened_slotOpenMat C sort _)
  subst hM
  have hc : FrameBank.cmp (R := R) (openInd sort x₀ ⊗ₖ C) =
      ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ C) *
        ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) :=
    compress_proj_kron R.ι (openInd_idem sort x₀) (openInd_conjTranspose sort x₀) C
  rw [hmat]
  exact congrArg (fun m : Matrix (Fin k × (wordData R hV hp P pass v).Y) (Fin k × (wordData R hV hp P pass u).Y) ℂ =>
    (BimCat.mat (wordIso R hV hp P pass v).hom)ᴴ *
      (show Matrix (wordOpen R hV hp P pass v).bim.ι (wordOpen R hV hp P pass u).bim.ι ℂ from
        (wordData R hV hp P pass v).Wᴴ * m * (wordData R hV hp P pass u).W) *
      BimCat.mat (wordIso R hV hp P pass u).hom) hc

private theorem conj6_mul {a b c d a' b' c' d' : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [Fintype a'] [Fintype b'] [Fintype c'] [Fintype d']
    (Av : Matrix c d ℂ) (Wv : Matrix b c ℂ) (Lv : Matrix a b ℂ) (N : Matrix a a' ℂ)
    (Lu : Matrix a' b' ℂ) (Wu : Matrix b' c' ℂ) (Au : Matrix c' d' ℂ) :
    Avᴴ * (Wvᴴ * (Lvᴴ * N * Lu) * Wu) * Au = (Lv * Wv * Av)ᴴ * N * (Lu * Wu * Au) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable (R hV hp P pass) in
/-- **The coordinates of a word over a point of the last two slots**: `((Π ι) ⊗ 1) W_w ι_w`, `Π` the opened indicator
of the point. -/
def pointCoord (w : Word L) (x₀ : F.Tup (lastTwo sort)) :
    Matrix (F.Tup sort × wordTy Y w) (Words.real (letterRead R hV hp P pass) w).bim.ι ℂ :=
  (show Matrix (F.Tup sort × wordTy Y w) (Fin k × (wordData R hV hp P pass w).Y) ℂ from
      (openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)) *
    (show Matrix (Fin k × (wordData R hV hp P pass w).Y) (wordOpen R hV hp P pass w).bim.ι ℂ from
      (wordData R hV hp P pass w).W) *
    BimCat.mat (wordIso R hV hp P pass w).hom

/-- **The bimodule matrix of a map read over one point** is `K_vᴴ (1 ⊗ C) K_u`, `K = pointCoord`. -/
theorem mat_eq_pointCoord {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v} {x₀ : F.Tup (lastTwo sort)}
    {C : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ
      (Matrix.diagonal (fun x => if x = x₀ then (1 : ℂ) else 0) ⊗ₖ C)) :
    BimCat.mat φ.hom = (pointCoord R hV hp P pass v x₀)ᴴ *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ C) * pointCoord R hV hp P pass u x₀ := by
  rw [mat_eq_of_pairReads_point h]
  exact conj6_mul (BimCat.mat (wordIso R hV hp P pass v).hom) (wordData R hV hp P pass v).W
    ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ C)
    ((openInd sort x₀ * R.ι) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))
    (wordData R hV hp P pass u).W (BimCat.mat (wordIso R hV hp P pass u).hom)

end SymPlGH.Evaluation.Odd.Fine
