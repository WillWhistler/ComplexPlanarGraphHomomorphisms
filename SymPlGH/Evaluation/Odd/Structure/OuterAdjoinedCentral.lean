module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedDecomposition
public import SymPlGH.Core.Physical.PhysicalPairsPatternLaws
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The ranges of the merges as left multiplications of the frame with adjoined pairs (Section 13 and Lemma 15.17)

Section 13 (the multiplication of a pattern is a central orthogonal projection even in the original algebra; an
endomorphism `T` of `K` that commutes with the actions is multiplication by `T(1) ∈ Z(K)`, since
`T(x) = x T(1) = T(1) x`), Lemma 15.17 (the summand of the position pairs `c`).

* `compress_commute_of_conj`: if `L` commutes with the range of an isometry `ι` and `L ⊗ 1` commutes with `X`, then
  `ιᴴ L ι ⊗ 1` commutes with the compression `(ιᴴ ⊗ 1) X (ι ⊗ 1)`; `conj_commute_of_commute`: compressions of
  commuting operators that commute with the range commute; `compress_idempotent_of_commute`: the compression of a
  projection commuting with the range of an isometry is a projection;
* `sectorConj_eq_leftMulM`: an operator `P` of the fused frame commuting with the sort projection and central for the
  fused product, `M (P ⊗ 1) = P M`, is on the sector the left multiplication of the frame by its value at the unit.

For a code family `F` on two sorts with an outer opening `O`, in the fused frame with `p` adjoined pairs:

* `allPairsPattern O p c`: the pattern of all the pairs at the position pairs `c`, `Ō ε_c`, with `ε_c` the tests of
  every pair against the old slots of its position pair; it is self-adjoint and commutes with the sort projection of
  the frame and with `Ō`;
* `mergeCoordOn_mul_adjoint`: the range of the merge `m_c` is the pattern of all the pairs read in the coordinates,
  `m_c m_cᴴ = ι′ᴴ (Ō ε_c) ι′`;
* `allPairsValue O p c`: the value of the pattern at the unit of the frame;
* `mergeCoordOn_range_eq_leftMulM`, `mergeCoord_range_eq_leftMulM`: when the pattern of all the pairs is central for
  the fused product, `m_c m_cᴴ = ιᴴ L_c ι` with `L_c` the left multiplication of the frame by `allPairsValue`, and
  `L_c` commutes with the range of the coordinates (`leftMulM_allPairs_commute_range`,
  `leftMulM_allPairs_commute_adjoinedRange`);
* `mergeCoord_range_commute_compress`, `eq_sum_mergeCoord_compress`: a map `X` of the frame with the pairs `J`
  beside word factors `W`, `Y` that commutes with every left multiplication of the frame has a compression
  `J′ = (ιᴴ ⊗ 1 ⊗ 1) X (ι ⊗ 1 ⊗ 1)` commuting with every `m_c m_cᴴ ⊗ 1 ⊗ 1`, hence the sum over the position pairs
  of its compressions by the merges, merged back (Lemma 15.17: `F_R(X_)` is the direct sum over the position pairs `c`
  of
  the transported `X^c`);
* `adjoinedIotaOn_proj_merge`, `adjoinedIota_proj_merge`, `mergeCoord_compress`: the merges `Mg_c` carry the old
  regular coordinates into the coordinates of the frame, so the compression of `J′` by `m_c` is the compression to
  the old regular coordinates of the merged map `(Mg_c ⊗ 1 ⊗ 1)ᴴ X (Mg_c ⊗ 1 ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-! ### Compressions -/

/-- **The compression of a map commuting with `L` commutes with the compression of `L`**, when `L` commutes with the
range of the isometry `ι`: `(ιᴴ L ι ⊗ 1)(ιᴴ ⊗ 1) X (ι ⊗ 1) = (ιᴴ ⊗ 1) X (ι ⊗ 1)(ιᴴ L ι ⊗ 1)`. -/
theorem compress_commute_of_conj {V W Y : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] (ι : Matrix V W ℂ) (iso : ιᴴ * ι = 1) (L : Matrix V V ℂ)
    (range : L * (ι * ιᴴ) = ι * ιᴴ * L) (X : Matrix (V × Y) (V × Y) ℂ)
    (comm : (L ⊗ₖ (1 : Matrix Y Y ℂ)) * X = X * (L ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ((ιᴴ * L * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) * ((ιᴴ * L * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have left : ((ιᴴ * L * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (L ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_assoc (ιᴴ * L), Matrix.mul_assoc ιᴴ L, range, ← Matrix.mul_assoc ιᴴ (ι * ιᴴ),
      ← Matrix.mul_assoc ιᴴ ι, iso, Matrix.one_mul]
  have right : (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ * L * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (L ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    rw [← Matrix.mul_assoc ι (ιᴴ * L), ← Matrix.mul_assoc ι ιᴴ L, ← range, Matrix.mul_assoc L (ι * ιᴴ),
      Matrix.mul_assoc ι ιᴴ, iso, Matrix.mul_one]
  calc ((ιᴴ * L * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X * (ι ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((L ⊗ₖ (1 : Matrix Y Y ℂ)) * X) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left]
        simp only [Matrix.mul_assoc]
    _ = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X * ((L ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← right]
        simp only [Matrix.mul_assoc]

/-- **The compression of a projection commuting with the range of an isometry is a projection.** -/
theorem compress_idempotent_of_commute {V W Y : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] (s : Matrix V W ℂ) (iso : sᴴ * s = 1) (J : Matrix (V × Y) (V × Y) ℂ)
    (idem : J * J = J) (comm : ((s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * J = J * ((s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have proj : (s ⊗ₖ (1 : Matrix Y Y ℂ)) * (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have absorb : (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, iso, Matrix.one_mul]
  calc (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * J * (s ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (J * ((s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) * J * (s ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← proj]
        simp only [Matrix.mul_assoc]
    _ = (s ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((s * sᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (J * J) * (s ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [absorb, idem]

/-- **Compressions of commuting operators that commute with the range of an isometry commute.** -/
theorem conj_commute_of_commute {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (S : Matrix V W ℂ) (iso : Sᴴ * S = 1) (A B : Matrix V V ℂ) (hA : A * (S * Sᴴ) = S * Sᴴ * A)
    (hB : B * (S * Sᴴ) = S * Sᴴ * B) (hAB : A * B = B * A) :
    (Sᴴ * A * S) * (Sᴴ * B * S) = (Sᴴ * B * S) * (Sᴴ * A * S) := by
  have absorb (X : Matrix V W ℂ) : Sᴴ * (S * (Sᴴ * X)) = Sᴴ * X := by
    rw [← Matrix.mul_assoc Sᴴ S, iso, Matrix.one_mul]
  have passA (X : Matrix V W ℂ) : A * (S * (Sᴴ * X)) = S * (Sᴴ * (A * X)) := by
    rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc A, hA]
    simp only [Matrix.mul_assoc]
  have passB (X : Matrix V W ℂ) : B * (S * (Sᴴ * X)) = S * (Sᴴ * (B * X)) := by
    rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc B, hB]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [passA, absorb, passB, absorb, ← Matrix.mul_assoc A B, hAB, Matrix.mul_assoc]

/-! ### Central operators of the fused frame -/

section LeftMul

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **An operator of the fused frame central for the fused product is, on the sector, the left multiplication by its
value at the unit** (Lemma 13.19, central case: `T(x) = T(1) x`). -/
theorem sectorConj_eq_leftMulM (P : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)
    (sector : F.sortProjection sort * P = P * F.sortProjection sort)
    (central : F.fusedMul (n + 2) * (P ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      P * F.fusedMul (n + 2)) :
    (F.sectorMat sort)ᴴ * P * F.sectorMat sort =
      leftMulM (F.frameMul sort) (((F.sectorMat sort)ᴴ * P * F.sectorMat sort) *ᵥ F.frameUnit sort) := by
  have hSS : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have back (X : Matrix (Fin (n + 2) → F.Pt) ((F.Tup sort) × (F.Tup sort)) ℂ) :
      F.sectorMat sort * ((F.sectorMat sort)ᴴ * X) = F.sortProjection sort * X := by
    rw [← Matrix.mul_assoc, hSS]
  have absorb (X : Matrix (Fin (n + 2) → F.Pt) ((F.Tup sort) × (F.Tup sort)) ℂ) :
      (F.sectorMat sort)ᴴ * (F.sortProjection sort * X) = (F.sectorMat sort)ᴴ * X := by
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat sort)ᴴ, F.sectorMat_iso sort, Matrix.one_mul]
  have swap (X : Matrix (Fin (n + 2) → F.Pt) ((F.Tup sort) × (F.Tup sort)) ℂ) :
      P * (F.sortProjection sort * X) = F.sortProjection sort * (P * X) := by
    rw [← Matrix.mul_assoc, ← sector, Matrix.mul_assoc]
  have pass : F.sectorMat sort * ((F.sectorMat sort)ᴴ * (P * F.sectorMat sort)) = P * F.sectorMat sort := by
    rw [← Matrix.mul_assoc, hSS, ← Matrix.mul_assoc, sector, Matrix.mul_assoc, ← hSS, Matrix.mul_assoc,
      F.sectorMat_iso sort, Matrix.mul_one]
  have right : (F.sectorMat sort ⊗ₖ F.sectorMat sort) *
      (((F.sectorMat sort)ᴴ * (P * F.sectorMat sort)) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
      (P ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, pass]
  have central' (X : Matrix ((Fin (n + 2) → F.Pt) × (Fin (n + 2) → F.Pt)) ((F.Tup sort) × (F.Tup sort)) ℂ) :
      F.fusedMul (n + 2) * ((P ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) * X) =
        P * (F.fusedMul (n + 2) * X) := by
    rw [← Matrix.mul_assoc, central, Matrix.mul_assoc]
  have inter : IntertwinesRightProduct (F.frameMul sort) ((F.sectorMat sort)ᴴ * P * F.sectorMat sort) := by
    change (F.sectorMat sort)ᴴ * P * F.sectorMat sort * F.frameMul sort =
      F.frameMul sort * (((F.sectorMat sort)ᴴ * P * F.sectorMat sort) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))
    rw [F.frameMul_eq_sectorMat sort]
    simp only [Matrix.mul_assoc]
    rw [back, swap, absorb, right, central']
  have unit : F.frameMul sort * insertLeftUnit (Matrix.of fun (_ : F.Tup sort) (_ : Unit) => (1 : ℂ)) = 1 := by
    ext t b
    change frobeniusLeftAction (F.frameMul sort) (Matrix.of fun _ _ => 1) t b = _
    rw [frobeniusLeftAction_apply]
    simp only [Matrix.of_apply, mul_one, Matrix.one_apply]
    exact F.frame_unit_mul sort t b
  have key := IntertwinesRightProduct.eq_leftAction unit (Matrix.mul_one _) inter
  conv_lhs => rw [key]
  ext i j
  rw [frobeniusLeftAction_apply]
  simp only [leftMulM, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, CodeFamily.frameUnit]

end LeftMul

/-! ### The pattern of all the pairs -/

section Patterns

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "PM" => pairMerges (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
local notation "Q" => Subtype.val (physicalDistinctTupleProjection (n := O.n) F.fR F.fR_square F.fR_braid
  F.fR_adjoint F.fR_fix F.fR_natural)

/-- **The pattern of all the pairs at the position pairs `c`**: the regular projection of the old wires times the
tests of every pair against the old slots of its position pair. -/
def allPairsPattern (p : ℕ) (c : Fin p → PositionPair F O) :
    Matrix (Fin (O.n + 2 * p + 2) → F.Pt) (Fin (O.n + 2 * p + 2) → F.Pt) ℂ :=
  pairsPattern F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p (fun j => pairSlots F O (c j))

/-- **The pattern of all the pairs commutes with the sort projection of the frame.** -/
theorem allPairsPattern_commute_sortProjection (p : ℕ) (c : Fin p → PositionPair F O) :
    Commute (allPairsPattern F O p c) (F.sortProjection (adjoinedSort F O p)) := by
  have cT : Commute (pairsTests F.fR F.fR_square F.fR_braid p (fun j => pairSlots F O (c j)))
      (F.sortProjection (adjoinedSort F O p)) := by
    unfold pairsTests
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact Commute.mul_left (F.fTest_sortProjection (O.n + 2 * p) _ _ _)
      (F.fTest_sortProjection (O.n + 2 * p) _ _ _)
  unfold allPairsPattern pairsPattern
  exact Commute.mul_left (localizedRegular_sortProjection_adjoined F O p) cT

/-- **The pattern of all the pairs commutes with the regular projection of the old wires.** -/
theorem allPairsPattern_commute_base (p : ℕ) (c : Fin p → PositionPair F O) :
    Commute (allPairsPattern F O p c) (localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) Q) :=
  pairsPattern_commute_base F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p _

/-- **The range of the merge at the position pairs `c` is the pattern of all the pairs**, read in the coordinates. -/
theorem mergeCoordOn_mul_adjoint (p : ℕ) (c : Fin p → PositionPair F O) :
    mergeCoordOn F O p c * (mergeCoordOn F O p c)ᴴ =
      (fusedAdjoinedIota F O p)ᴴ * allPairsPattern F O p c * fusedAdjoinedIota F O p := by
  have full := F.card_pt_of_full O.sort O.full
  have range := fusedOldIota_range F O
  have r1 (X : Matrix (Fin (O.n + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ) :
      fusedOldIota F O * ((fusedOldIota F O)ᴴ * X) = F.sortProjection O.sort * (Q * X) := by
    rw [← Matrix.mul_assoc, range, Matrix.mul_assoc]
  have r2 (X : Matrix (Fin (O.n + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ) :
      PM p (fun j => pairSlots F O (c j)) * (F.sortProjection O.sort * X) =
        F.sortProjection (adjoinedSort F O p) * (PM p (fun j => pairSlots F O (c j)) * X) := by
    rw [← Matrix.mul_assoc, pairMerges_sortProjection_adjoined, Matrix.mul_assoc]
  have r3 (X : Matrix (Fin (O.n + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ) :
      PM p (fun j => pairSlots F O (c j)) * (Q * X) = PM p (fun j => pairSlots F O (c j)) * X := by
    rw [← Matrix.mul_assoc,
      pairMerges_mul_base F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p _]
  have r4 (X : Matrix (Fin (O.n + 2 * p + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ) :
      (fusedAdjoinedIota F O p)ᴴ * (F.sortProjection (adjoinedSort F O p) * X) = (fusedAdjoinedIota F O p)ᴴ * X := by
    rw [← Matrix.mul_assoc, fusedAdjoinedIota_adjoint_sortProjection]
  have r5 (X : Matrix (Fin (O.n + 2 * p + 2) → F.Pt) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ) :
      PM p (fun j => pairSlots F O (c j)) * ((PM p (fun j => pairSlots F O (c j)))ᴴ * X) =
        allPairsPattern F O p c * X := by
    rw [← Matrix.mul_assoc,
      pairMerges_mul_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural full p _]
    rfl
  rw [mergeCoordOn_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [r1, r2, r4, r3, r5]

/-- **The value of the pattern of all the pairs at the unit of the frame.** -/
def allPairsValue (p : ℕ) (c : Fin p → PositionPair F O) : F.Tup (adjoinedSort F O p) → ℂ :=
  ((F.sectorMat (adjoinedSort F O p))ᴴ * allPairsPattern F O p c * F.sectorMat (adjoinedSort F O p)) *ᵥ
    F.frameUnit (adjoinedSort F O p)

/-- The centrality of the pattern of all the pairs for the fused product. -/
abbrev AllPairsCentral (p : ℕ) (c : Fin p → PositionPair F O) : Prop :=
  F.fusedMul (O.n + 2 * p + 2) *
      (allPairsPattern F O p c ⊗ₖ (1 : Matrix (Fin (O.n + 2 * p + 2) → F.Pt) (Fin (O.n + 2 * p + 2) → F.Pt) ℂ)) =
    allPairsPattern F O p c * F.fusedMul (O.n + 2 * p + 2)

/-- **A central pattern of all the pairs is, on the sector, the left multiplication by its value at the unit.** -/
theorem sectorConj_allPairs (p : ℕ) (c : Fin p → PositionPair F O) (central : AllPairsCentral F O p c) :
    (F.sectorMat (adjoinedSort F O p))ᴴ * allPairsPattern F O p c * F.sectorMat (adjoinedSort F O p) =
      leftMulM (F.frameMul (adjoinedSort F O p)) (allPairsValue F O p c) :=
  sectorConj_eq_leftMulM F (adjoinedSort F O p) (allPairsPattern F O p c)
    (allPairsPattern_commute_sortProjection F O p c).eq.symm central

/-- **The range of the merge at `c` is the compression of the left multiplication by the pattern of all the pairs**
(when the pattern is central for the fused product). -/
theorem mergeCoordOn_range_eq_leftMulM (p : ℕ) (c : Fin p → PositionPair F O) (central : AllPairsCentral F O p c) :
    mergeCoordOn F O p c * (mergeCoordOn F O p c)ᴴ =
      (adjoinedIotaOn F O p)ᴴ * leftMulM (F.frameMul (adjoinedSort F O p)) (allPairsValue F O p c) *
        adjoinedIotaOn F O p := by
  rw [mergeCoordOn_mul_adjoint, ← sectorConj_allPairs F O p c central]
  unfold fusedAdjoinedIota
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **The left multiplication by a central pattern of all the pairs commutes with the range of the coordinates.** -/
theorem leftMulM_allPairs_commute_range (p : ℕ) (c : Fin p → PositionPair F O) (central : AllPairsCentral F O p c) :
    leftMulM (F.frameMul (adjoinedSort F O p)) (allPairsValue F O p c) *
        (adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ) =
      adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ *
        leftMulM (F.frameMul (adjoinedSort F O p)) (allPairsValue F O p c) := by
  have iso := F.sectorMat_iso (adjoinedSort F O p)
  have hSS := F.sectorMat_range (adjoinedSort F O p)
  have range := fusedAdjoinedIota_range F O p
  rw [F.fQ_eq_physical] at range
  have hR : adjoinedIotaOn F O p * (adjoinedIotaOn F O p)ᴴ =
      (F.sectorMat (adjoinedSort F O p))ᴴ * (fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ) *
        F.sectorMat (adjoinedSort F O p) := by
    unfold fusedAdjoinedIota
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F.sectorMat (adjoinedSort F O p))ᴴ (F.sectorMat (adjoinedSort F O p)), iso,
      Matrix.one_mul, Matrix.mul_one]
  have cS := allPairsPattern_commute_sortProjection F O p c
  have cO := allPairsPattern_commute_base F O p c
  have cΛO : Commute (localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) Q)
      (F.sortProjection (adjoinedSort F O p)) := localizedRegular_sortProjection_adjoined F O p
  have hA : allPairsPattern F O p c *
      (F.sectorMat (adjoinedSort F O p) * (F.sectorMat (adjoinedSort F O p))ᴴ) =
      F.sectorMat (adjoinedSort F O p) * (F.sectorMat (adjoinedSort F O p))ᴴ * allPairsPattern F O p c := by
    rw [hSS]
    exact cS.eq
  have hB : fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ *
      (F.sectorMat (adjoinedSort F O p) * (F.sectorMat (adjoinedSort F O p))ᴴ) =
      F.sectorMat (adjoinedSort F O p) * (F.sectorMat (adjoinedSort F O p))ᴴ *
        (fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ) := by
    rw [hSS, range]
    exact (Commute.refl _).mul_left cΛO
  have hAB : allPairsPattern F O p c * (fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ) =
      fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ * allPairsPattern F O p c := by
    rw [range]
    exact (cS.mul_right cO).eq
  rw [← sectorConj_allPairs F O p c central, hR]
  exact conj_commute_of_commute _ iso _ _ hA hB hAB

/-- **The range of the merge of a finite type of pairs is the compression of the left multiplication by the pattern
of all the pairs** (when the pattern is central for the fused product). -/
theorem mergeCoord_range_eq_leftMulM (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))
    (c : J → PositionPair F O)
    (central : AllPairsCentral F O (Fintype.card J) (c ∘ e.symm)) :
    mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ =
      (adjoinedIota F O J e)ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) * adjoinedIota F O J e := by
  have lhs : mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ =
      (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm) *
        (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm))ᴴ).submatrix
        ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _)))
        ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))) := by
    rw [mergeCoord_eq, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  have rhs (L : Matrix (F.Tup (adjoinedSort F O (Fintype.card J))) (F.Tup (adjoinedSort F O (Fintype.card J))) ℂ) :
      (adjoinedIota F O J e)ᴴ * L * adjoinedIota F O J e =
        ((adjoinedIotaOn F O (Fintype.card J))ᴴ * L * adjoinedIotaOn F O (Fintype.card J)).submatrix
          ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _)))
          ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))) := by
    rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_id_id L,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  rw [lhs, rhs, mergeCoordOn_range_eq_leftMulM F O _ _ central]

/-- **The left multiplication by a central pattern of all the pairs commutes with the range of the coordinates of a
finite type of pairs.** -/
theorem leftMulM_allPairs_commute_adjoinedRange (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J)) (c : J → PositionPair F O)
    (central : AllPairsCentral F O (Fintype.card J) (c ∘ e.symm)) :
    leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) *
        (adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) =
      adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ *
        leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
          (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) := by
  have same : adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ =
      adjoinedIotaOn F O (Fintype.card J) * (adjoinedIotaOn F O (Fintype.card J))ᴴ := by
    rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [same]
  exact leftMulM_allPairs_commute_range F O _ _ central

end Patterns

/-! ### The merge decomposition of a compression -/

section Decompose

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))
  {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **The ranges of the merges pass the compression of a map passing the left multiplications of the frame**: if `X`
commutes with every left multiplication `L(y) ⊗ 1 ⊗ 1` of the frame with the pairs `J` and the pattern of all the
pairs at `c` is central, then `m_c m_cᴴ ⊗ 1 ⊗ 1` commutes with the compression `(ιᴴ ⊗ 1 ⊗ 1) X (ι ⊗ 1 ⊗ 1)`. -/
theorem mergeCoord_range_commute_compress
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (c : J → PositionPair F O) (central : AllPairsCentral F O (Fintype.card J) (c ∘ e.symm)) :
    (((mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
          ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
          ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have conj : (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
      (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) ⊗ₖ (1 : Matrix W W ℂ)) *
      (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) =
      (mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [mergeCoord_range_eq_leftMulM F O J e c central]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have iso : (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      adjoinedIota_iso, Matrix.one_kronecker_one]
  have range : (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) ⊗ₖ (1 : Matrix W W ℂ)) *
      ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) * (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ) =
      (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) * (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
          (allPairsValue F O (Fintype.card J) (c ∘ e.symm)) ⊗ₖ (1 : Matrix W W ℂ)) := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [leftMulM_allPairs_commute_adjoinedRange F O J e c central]
  have h := compress_commute_of_conj (Y := Y) _ iso _ range X (hX _)
  rwa [conj] at h

/-- **The merge decomposition of a compression** (Lemma 15.17): if `X` commutes with every left multiplication of the
frame with the pairs `J` and the patterns of all the pairs are central, its compression `J′` to the coordinates is the
sum over the position pairs `c` of its compressions by the merges `m_c ⊗ 1`, merged back. -/
theorem eq_sum_mergeCoord_compress
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (central : ∀ c : Fin (Fintype.card J) → PositionPair F O, AllPairsCentral F O (Fintype.card J) c) :
    ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
        ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ c : J → PositionPair F O, ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
          (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
            ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  refine eq_sum_compress_of_commute (fun c => mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ?_ ?_ _ ?_
  · intro c
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      mergeCoord_adjoint_mul, ite_true, Matrix.one_kronecker_one]
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [← Fine.sum_kronecker_one, mergeCoord_sum, Matrix.one_kronecker_one]
  · intro c
    have h := mergeCoord_range_commute_compress F O J e X hX c (central _)
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one] using h

omit [DecidableEq J] in
/-- **The merges carry the old regular coordinates into the coordinates of the frame with `p` pairs**:
`ι′ ι′ᴴ Mg_c ι = Mg_c ι`. -/
theorem adjoinedIotaOn_proj_merge (p : ℕ) (c : Fin p → PositionPair F O) :
    adjoinedIotaOn F O p * ((adjoinedIotaOn F O p)ᴴ * (adjoinedMergeOn F O p c * O.res.ι)) =
      adjoinedMergeOn F O p c * O.res.ι := by
  have h := congrArg (fun M => (F.sectorMat (adjoinedSort F O p))ᴴ * M) (fusedAdjoinedIota_proj_pairMerges F O p c)
  unfold fusedAdjoinedIota fusedOldIota at h
  unfold adjoinedMergeOn
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] at h ⊢
  rwa [← Matrix.mul_assoc (F.sectorMat (adjoinedSort F O p))ᴴ (F.sectorMat (adjoinedSort F O p)),
    F.sectorMat_iso, Matrix.one_mul] at h

/-- **The merges of a finite type of pairs carry the old regular coordinates into the coordinates of the frame.** -/
theorem adjoinedIota_proj_merge (c : J → PositionPair F O) :
    adjoinedIota F O J e * ((adjoinedIota F O J e)ᴴ * (adjoinedMerge F O J e c * O.res.ι)) =
      adjoinedMerge F O J e c * O.res.ι := by
  have same : adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ =
      adjoinedIotaOn F O (Fintype.card J) * (adjoinedIotaOn F O (Fintype.card J))ᴴ := by
    rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [← Matrix.mul_assoc, same, Matrix.mul_assoc]
  exact adjoinedIotaOn_proj_merge F O _ _

/-- **The compression of `J′` by the merge `m_c` is the compression to the old regular coordinates of the map merged
by `Mg_c`**: `(m_c ⊗ 1 ⊗ 1)ᴴ J′ (m_c ⊗ 1 ⊗ 1) = (ιᴴ ⊗ 1 ⊗ 1)((Mg_c ⊗ 1 ⊗ 1)ᴴ X (Mg_c ⊗ 1 ⊗ 1))(ι ⊗ 1 ⊗ 1)` for
`J′ = (ι′ᴴ ⊗ 1 ⊗ 1) X (ι′ ⊗ 1 ⊗ 1)`. -/
theorem mergeCoord_compress (c : J → PositionPair F O)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
          ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((adjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X *
          ((adjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have key : ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((adjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e : adjoinedIota F O J e * mergeCoord F O J e c = adjoinedMerge F O J e c * O.res.ι := by
      unfold mergeCoord
      simp only [Matrix.mul_assoc]
      exact adjoinedIota_proj_merge F O J e c
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, e]
  have hA : (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker (adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) (1 : Matrix Y Y ℂ),
      Matrix.conjTranspose_one]
  have hI : (O.res.ι ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker (O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) (1 : Matrix Y Y ℂ), Matrix.conjTranspose_one]
  rw [hA, hI]
  calc ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X *
          ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))
      = (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ * X *
        (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [key, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

end Decompose

end SymPlGH.Evaluation.Odd
