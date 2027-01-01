module

public import SymPlGH.Core.RawMergesPassage
public import SymPlGH.Evaluation.Frames.CompressedPassUnitary
public import SymPlGH.Core.OrderedCablePassageUnitarity
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMerges
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# The passage of the frame with adjoined pairs through a carrier, natural for the merges (Lemmas 13.19 and 15.17)

Lemma 13.19 (the passage of the reference through a carrier is the cable of the code passages, restricted to the
regular range; the passage through a word is the successive passage through its letters; the merges
`β_i = m(I ⊗ γ_i)`), Section 13 (the passages are natural for the COPY and the exchanges), Lemma 15.17 (independent
pairs adjoined to the old slots; the merges of each pair with the old slots at a position pair).

For a code family `F` on two sorts with an outer opening `O` and a carrier `P` of `F`:

* `compress_reindexMatrixPassage`, `successiveCablePassage_compress`: compressions commute with relabelling the cable
  and take the successive passage of two cables to the successive passage of their compressions;
* `compPass_eq_fused`: the passage of the old regular frame through `P` (`compPass`) is the fused cable compressed by
  the old coordinates;
* `adjoinedPass O P p`: the passage of the frame with `p` adjoined pairs through `P`, the fused cable compressed by the
  coordinates `ι′ = ι ⊗ 1` of that frame; it is the old frame passing `P` followed by the pairs passing `P`
  (`adjoinedPass_eq_successive`, with the passage `slotPairsPass` of the pairs), and it is unitary
  (`adjoinedPass_unitary`);
* `adjoinedPass_merge`: **the passage is natural for the merges** `m_c` of the pairs with the old slots at the position
  pairs `c`: `adjoinedPass (m_c ⊗ 1) = (1 ⊗ m_c) compPass`. The merges are made of the COPY of the last wire, the
  exchanges and spectators (`pairMerges_eq_raw`), for each of which the cable is natural (Section 13), and the regular
  projection, which the cable preserves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition CodeFamilyTuples
open scoped Kronecker

/-! ### Compressed passages -/

section Compress

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Compressions commute with relabelling the cable**: compressing a relabelled passage by the relabelled
coordinates is the relabelled compression. -/
theorem compress_reindexMatrixPassage {U U' K K' : Type*} [Fintype U] [Fintype U'] [Fintype K] [Fintype K']
    (e : U' ≃ U) (f : K' ≃ K) (A : Matrix U K ℂ) (P : Matrix (Y × U) (U × Y) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (A.submatrix e f)ᴴ) * reindexMatrixPassage e P *
        ((A.submatrix e f) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      reindexMatrixPassage f (((1 : Matrix Y Y ℂ) ⊗ₖ Aᴴ) * P * (A ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ (A.submatrix e f)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Aᴴ).submatrix ((Equiv.refl Y).prodCongr f) ((Equiv.refl Y).prodCongr e) := by
    ext ⟨y, k⟩ ⟨y', u⟩
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have h2 : (A.submatrix e f) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (A ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (e.prodCongr (Equiv.refl Y)) (f.prodCongr (Equiv.refl Y)) := by
    ext ⟨u, y⟩ ⟨k, y'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
  rw [h1, h2]
  unfold reindexMatrixPassage
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The successive passage of two cables, compressed by a product of coordinates**, is the successive passage of
their compressions. -/
theorem successiveCablePassage_compress {U S K L : Type*} [Fintype U] [Fintype S] [Fintype K] [Fintype L]
    (A : Matrix U K ℂ) (B : Matrix S L ℂ) (Lp : Matrix (Y × U) (U × Y) ℂ) (Rp : Matrix (Y × S) (S × Y) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ B)ᴴ) * successiveCablePassage Lp Rp * ((A ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      successiveCablePassage (((1 : Matrix Y Y ℂ) ⊗ₖ Aᴴ) * Lp * (A ⊗ₖ (1 : Matrix Y Y ℂ)))
        (((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ) * Rp * (B ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have key (f : U → S → U → S → Y → ℂ) :
      ∑ u, ∑ s, ∑ u', ∑ s', ∑ z, f u s u' s' z = ∑ z, ∑ s, ∑ s', ∑ u, ∑ u', f u s u' s' z := by
    have h1 : ∑ u, ∑ s, ∑ u', ∑ s', ∑ z, f u s u' s' z =
        ∑ q : U × S × U × S × Y, f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    have h2 : ∑ z, ∑ s, ∑ s', ∑ u, ∑ u', f u s u' s' z =
        ∑ q : Y × S × S × U × U, f q.2.2.2.1 q.2.1 q.2.2.2.2 q.2.2.1 q.1 := by
      simp only [Fintype.sum_prod_type]
    rw [h1, h2]
    exact Fintype.sum_equiv
      ⟨fun q => (q.2.2.2.2, q.2.1, q.2.2.2.1, q.1, q.2.2.1), fun r => (r.2.2.2.1, r.2.1, r.2.2.2.2, r.2.2.1, r.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  ext ⟨y', k', l'⟩ ⟨⟨k, l⟩, y⟩
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [key]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  ring

end Compress

/-! ### The passage of the points of one sort and of the pairs -/

section Pairs

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The points of one sort among the points of the fused code.** -/
def fusedSortPoint (s : Bool) : Matrix F.Pt (F.X s) ℂ := Matrix.of fun v a => if v = ⟨s, a⟩ then 1 else 0

/-- **The fused passage on the points of one sort is the passage of the code of that sort.** -/
theorem fusedPass_compress_sort (s : Bool) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (fusedSortPoint F s)ᴴ) * F.fusedPass P * (fusedSortPoint F s ⊗ₖ (1 : Matrix Y Y ℂ)) =
      P.pass s := by
  ext ⟨y', a'⟩ ⟨a, y⟩
  simp only [fusedSortPoint, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change F.carrierBlock P ⟨s, a'⟩ ⟨s, a⟩ y' y = _
  rw [CodeFamily.carrierBlock_mk]
  rfl

/-- **The points of the pairs on their wires**: the indicator of the cable of the points of `p` pairs, wire `2 j`
the point of sort `false` of pair `j`, wire `2 j + 1` its point of sort `true`. -/
def adjPairsMat (p : ℕ) : Matrix (Fin (2 * p) → F.Pt) (Fin p → F.X false × F.X true) ℂ :=
  Matrix.of fun v f => if v = pairCable F p f then 1 else 0

/-- **The points of one pair on two wires.** -/
def adjOnePairMat : Matrix (Fin 2 → F.Pt) (F.X false × F.X true) ℂ :=
  (fusedSortPoint F false ⊗ₖ fusedSortPoint F true).submatrix (twoCodeIndex F.Pt) (Equiv.refl _)

/-- The cable of `p + 1` pairs splits into the first pair and the cable of the others. -/
theorem splitCable_pairCable_succ (p : ℕ) (f : Fin (p + 1) → F.X false × F.X true) :
    splitCable 2 (2 * p) (2 * (p + 1)) (by omega) (pairCable F (p + 1) f) =
      ((twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩), pairCable F p (Fin.tail f)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i
    · show pairCable F (p + 1) f ⟨0, by omega⟩ = ⟨false, (f 0).1⟩
      simp [pairCable]
    · show pairCable F (p + 1) f ⟨1, by omega⟩ = ⟨true, (f 0).2⟩
      simp [pairCable]
  · have e1 : (2 + j.val) % 2 = j.val % 2 := by omega
    have e2 : (⟨(2 + j.val) / 2, by omega⟩ : Fin (p + 1)) = (⟨j.val / 2, by omega⟩ : Fin p).succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    change pairCable F (p + 1) f ⟨2 + j.val, by omega⟩ = pairCable F p (Fin.tail f) j
    simp only [pairCable, e1, e2, Fin.tail]

/-- **The points of `p + 1` pairs** are the points of the first pair beside the points of the others. -/
theorem adjPairsMat_succ (p : ℕ) :
    adjPairsMat F (p + 1) =
      (adjOnePairMat F ⊗ₖ adjPairsMat F p).submatrix (splitCable 2 (2 * p) (2 * (p + 1)) (by omega))
      (Fin.consEquiv fun _ : Fin (p + 1) => F.X false × F.X true).symm := by
  ext v f
  have key : v = pairCable F (p + 1) f ↔
      (splitCable 2 (2 * p) (2 * (p + 1)) (by omega) v).1 =
          (twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩) ∧
        (splitCable 2 (2 * p) (2 * (p + 1)) (by omega) v).2 = pairCable F p (Fin.tail f) := by
    rw [← Prod.mk.injEq, ← splitCable_pairCable_succ, Equiv.apply_eq_iff_eq]
  have one : ∀ u : Fin 2 → F.Pt, adjOnePairMat F u (f 0) =
      if u = (twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩) then 1 else 0 := by
    intro u
    simp only [adjOnePairMat, fusedSortPoint, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Equiv.refl_apply]
    have e : u = (twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩) ↔
        (twoCodeIndex F.Pt u).1 = ⟨false, (f 0).1⟩ ∧ (twoCodeIndex F.Pt u).2 = ⟨true, (f 0).2⟩ := by
      rw [Equiv.eq_symm_apply, Prod.ext_iff]
    by_cases h : u = (twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩)
    · rw [ite_eq_left h, ite_eq_left (e.mp h).1, ite_eq_left (e.mp h).2, one_mul]
    · rw [ite_eq_right h]
      by_cases h1 : (twoCodeIndex F.Pt u).1 = ⟨false, (f 0).1⟩
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => h (e.mpr ⟨h1, h2⟩)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  simp only [adjPairsMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fin.consEquiv_symm_apply]
  rw [one]
  by_cases h : v = pairCable F (p + 1) f
  · rw [ite_eq_left h, ite_eq_left (key.mp h).1, ite_eq_left (key.mp h).2, one_mul]
  · rw [ite_eq_right h]
    by_cases h1 : (splitCable 2 (2 * p) (2 * (p + 1)) (by omega) v).1 =
        (twoCodeIndex F.Pt).symm (⟨false, (f 0).1⟩, ⟨true, (f 0).2⟩)
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => h (key.mpr ⟨h1, h2⟩)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **The passage of the pairs through `P` in the fused code**: the fused cable of their `2 p` wires compressed to the
points of the pairs. -/
def adjPairsPass (p : ℕ) : Matrix (Y × (Fin p → F.X false × F.X true)) ((Fin p → F.X false × F.X true) × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ (adjPairsMat F p)ᴴ) * orderedCablePassage (F.fusedPass P) (2 * p) *
    (adjPairsMat F p ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The fused passage of one pair is the passage of its two points, sort `false` first. -/
theorem adjOnePair_compress :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (adjOnePairMat F)ᴴ) * orderedCablePassage (F.fusedPass P) 2 *
        (adjOnePairMat F ⊗ₖ (1 : Matrix Y Y ℂ)) = Codes.slotPairPass P := by
  rw [orderedCablePassage_two, adjOnePairMat, compress_reindexMatrixPassage, reindexMatrixPassage_refl,
    successiveCablePassage_compress, fusedPass_compress_sort, fusedPass_compress_sort]

/-- **The passage of the pairs is the fused cable of their wires compressed to their points.** -/
theorem slotPairsPass_eq_adjPairsPass : ∀ p : ℕ, Codes.slotPairsPass P p = adjPairsPass F P p
  | 0 => by
    ext ⟨y', f'⟩ ⟨f, y⟩
    have hv : ∀ v : Fin (2 * 0) → F.Pt, v = pairCable F 0 f := fun v => funext fun i => absurd i.isLt (by omega)
    simp only [Codes.slotPairsPass, adjPairsPass, adjPairsMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, star_one, hv, ite_true, one_mul,
      mul_one, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ]
    change _ = ∑ _v : Fin 0 → F.Pt, ∑ _u : Fin 0 → F.Pt,
      orderedCablePassage (F.fusedPass P) 0 (y', pairCable F 0 f) (pairCable F 0 f, y)
    simp [orderedCablePassage, Matrix.one_apply]
  | p + 1 => by
    have e : Codes.slotPairsPass P (p + 1) = reindexMatrixPassage
        (Fin.consEquiv fun _ : Fin (p + 1) => F.X false × F.X true).symm
        (successiveCablePassage (Codes.slotPairPass P) (Codes.slotPairsPass P p)) := rfl
    rw [e, adjPairsPass, adjPairsMat_succ,
      orderedCablePassage_splitCable (F.fusedPass P) 2 (2 * p) (2 * (p + 1)) (by omega),
      compress_reindexMatrixPassage, successiveCablePassage_compress, adjOnePair_compress,
      slotPairsPass_eq_adjPairsPass p, adjPairsPass]

end Pairs

/-! ### The passage of the frame with adjoined pairs -/

section Adjoined

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The passage of the old regular frame through a carrier is the fused cable compressed by the old coordinates.** -/
theorem compPass_eq_fused :
    F.compPass P O.sort O.res.ι = ((1 : Matrix Y Y ℂ) ⊗ₖ (fusedOldIota F O)ᴴ) * F.fusedCable P O.n *
      (fusedOldIota F O ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  calc F.compPass P O.sort O.res.ι
      = ((1 : Matrix Y Y ℂ) ⊗ₖ O.res.ιᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat O.sort)ᴴ) * F.fusedCable P O.n *
          (F.sectorMat O.sort ⊗ₖ (1 : Matrix Y Y ℂ))) * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [CodeFamily.compPass, F.framePassage_eq_fused P O.sort]
    _ = (((1 : Matrix Y Y ℂ) ⊗ₖ O.res.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat O.sort)ᴴ)) * F.fusedCable P O.n *
          ((F.sectorMat O.sort ⊗ₖ (1 : Matrix Y Y ℂ)) * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, fusedOldIota,
          Matrix.conjTranspose_mul]

/-- The fused cable preserves the range of the old coordinates: the sort projection and the regular projection. -/
theorem fusedCable_oldRange :
    F.fusedCable P O.n * ((fusedOldIota F O * (fusedOldIota F O)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (fusedOldIota F O * (fusedOldIota F O)ᴴ)) * F.fusedCable P O.n := by
  rw [fusedOldIota_range]
  exact MatrixPassNatural.mul (show MatrixPassNatural _ _ _ from F.fusedCable_sector P O.sort)
    (show MatrixPassNatural _ _ _ from F.fusedCable_regular P)

/-- **The passage of the frame with `p` adjoined pairs through a carrier**: the fused cable compressed by the
coordinates `ι′ = ι ⊗ 1` of that frame (`fusedAdjoinedIota`). -/
def adjoinedPass (p : ℕ) :
    Matrix (Y × (Fin O.k × (Fin p → F.X false × F.X true))) ((Fin O.k × (Fin p → F.X false × F.X true)) × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ (fusedAdjoinedIota F O p)ᴴ) * F.fusedCable P (O.n + 2 * p) *
    (fusedAdjoinedIota F O p ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The fused cable preserves the range of the coordinates of the frame with `p` pairs. -/
theorem fusedCable_adjoinedRange (p : ℕ) :
    F.fusedCable P (O.n + 2 * p) * ((fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ) ⊗ₖ
        (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ)) *
        F.fusedCable P (O.n + 2 * p) := by
  rw [fusedAdjoinedIota_range, localizeMatrix_castLE_eq (2 * p) (by omega : O.n + 2 + 2 * p = O.n + 2 * p + 2)]
  exact MatrixPassNatural.mul (show MatrixPassNatural _ _ _ from F.fusedCable_sector P (adjoinedSort F O p))
    (MatrixPassNatural.withSpectators (F.fusedPass P) (2 * p) _ _
      (show MatrixPassNatural _ _ _ from F.fusedCable_regular P))

/-- **The passage of the frame with adjoined pairs is unitary.** -/
theorem adjoinedPass_unitary (p : ℕ) :
    (adjoinedPass F O P p)ᴴ * adjoinedPass F O P p = 1 ∧ adjoinedPass F O P p * (adjoinedPass F O P p)ᴴ = 1 :=
  CodeFamily.compressedPass_unitary _ _ (fusedAdjoinedIota_iso F O p)
    (orderedCablePassage_unitary _ (F.fusedPass_magic P).unitary.1 (F.fusedPass_magic P).unitary.2 _)
    (fusedCable_adjoinedRange F O P p)

/-- **The merges are natural for the fused cable**: the raw merges (exchanges, COPY of the last wire, spectators)
after the regular projection. -/
theorem fusedCable_pairMerges (p : ℕ) (c : Fin p → PositionPair F O) :
    MatrixPassNatural (F.fusedCable P O.n) (F.fusedCable P (O.n + 2 * p))
      (pairMerges (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p
        (fun j => pairSlots F O (c j))) := by
  rw [pairMerges_eq_raw F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural]
  exact (MatrixPassNatural.rawPairMerges F.fR F.fR_square F.fR_braid F.fR_adjoint (F.fusedPass P)
    (F.fusedPass_magic P) (fun _ π => F.fusedCable_exchange P π) p _).mul
    (show MatrixPassNatural _ _ _ from F.fusedCable_regular P)

/-- **The passage of the frame through a carrier is natural for the merges** (Lemma 15.17, Section 13): the passage of
the frame with `p` pairs after the merge `m_c` of the pairs with the old slots at the position pairs `c` is the
merge after the passage of the old frame, `adjoinedPass (m_c ⊗ 1) = (1 ⊗ m_c) compPass`. -/
theorem adjoinedPass_merge (p : ℕ) (c : Fin p → PositionPair F O) :
    adjoinedPass F O P p * (mergeCoordOn F O p c ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ mergeCoordOn F O p c) * F.compPass P O.sort O.res.ι := by
  have hM := fusedCable_pairMerges F O P p c
  unfold MatrixPassNatural at hM
  have hr := fusedAdjoinedIota_proj_pairMerges F O p c
  have hc := fusedCable_oldRange F O P
  have hiso := fusedOldIota_iso F O
  have ko : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B C ℂ),
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intros; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have ok : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B C ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
    intros; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [mergeCoordOn_eq, compPass_eq_fused]
  unfold adjoinedPass
  set J := fusedOldIota F O
  set J' := fusedAdjoinedIota F O p
  set M := pairMerges (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p
    (fun j => pairSlots F O (c j))
  have lhs : ((1 : Matrix Y Y ℂ) ⊗ₖ J'ᴴ) * F.fusedCable P (O.n + 2 * p) * (J' ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((J'ᴴ * M * J) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M)) * F.fusedCable P O.n * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.mul_assoc _ (J' ⊗ₖ _), ko, Matrix.mul_assoc J'ᴴ, hr, ← ko, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (F.fusedCable P (O.n + 2 * p)), hM, ← Matrix.mul_assoc, ok]
  have rhs : ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M * J)) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * F.fusedCable P O.n * (J ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M)) * F.fusedCable P O.n * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ok, Matrix.mul_assoc (J'ᴴ * M), ← ok, Matrix.mul_assoc _ _
      (F.fusedCable P O.n), ← hc, Matrix.mul_assoc, Matrix.mul_assoc, ko, Matrix.mul_assoc J, hiso,
      Matrix.mul_one, ← Matrix.mul_assoc]
  rw [lhs, rhs]

/-- The coordinates of the frame with `p` pairs are the old coordinates beside the points of the pairs, on the cable
split at the old wires. -/
theorem fusedAdjoinedIota_eq_split (p : ℕ) :
    fusedAdjoinedIota F O p = (fusedOldIota F O ⊗ₖ adjPairsMat F p).submatrix
      (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega)) (Equiv.refl _) := by
  have key : ∀ (v : Fin (O.n + 2 * p + 2) → F.Pt) (y : F.Tup O.sort) (f : Fin p → F.X false × F.X true),
      v = F.sectorEmb (adjoinedSort F O p) ((adjoinedTupEquiv F O p).symm (y, f)) ↔
        (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) v).1 = F.sectorEmb O.sort y ∧
          (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) v).2 = pairCable F p f := by
    intro v y f
    rw [← (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega)).apply_eq_iff_eq,
      splitCable_sectorEmb_adjoined, Equiv.apply_symm_apply, Prod.ext_iff]
  ext v ⟨t, f⟩
  simp only [fusedAdjoinedIota, fusedOldIota, adjoinedIotaOn, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, CodeFamily.sectorMat, Matrix.of_apply, Matrix.one_apply, adjPairsMat, Equiv.refl_apply,
    id]
  rw [← (adjoinedTupEquiv F O p).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, key, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hB : (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) v).2 = pairCable F p f
  · simp only [hB, ite_true]
  · simp only [hB, ite_false, ite_self, Finset.sum_const_zero]

/-- **The passage of the frame with adjoined pairs is the old frame passing, then the pairs passing** (Lemma 13.19:
the passage through a word is the successive passage through its letters), with the passage `slotPairsPass` of the
pairs, the first pair first. -/
theorem adjoinedPass_eq_successive (p : ℕ) :
    adjoinedPass F O P p = successiveCablePassage (F.compPass P O.sort O.res.ι) (Codes.slotPairsPass P p) := by
  unfold adjoinedPass
  rw [fusedAdjoinedIota_eq_split]
  simp only [CodeFamily.fusedCable]
  rw [orderedCablePassage_splitCable (F.fusedPass P) (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega),
    compress_reindexMatrixPassage, reindexMatrixPassage_refl, successiveCablePassage_compress, compPass_eq_fused,
    slotPairsPass_eq_adjPairsPass]
  rfl

/-- The passage of the old regular frame through a carrier is unitary. -/
theorem compPass_old_unitary :
    (F.compPass P O.sort O.res.ι)ᴴ * F.compPass P O.sort O.res.ι = 1 ∧
      F.compPass P O.sort O.res.ι * (F.compPass P O.sort O.res.ι)ᴴ = 1 :=
  F.compPass_unitary P O.sort O.res.ι O.res.iso (by rw [O.res.range]; exact F.framePassage_regular P O.sort)

/-- **The passage of a carrier through the frame is natural for the merges**, in the direction of the carrier
passing the frames: `adjoinedPassᴴ (1 ⊗ m_c) = (m_c ⊗ 1) compPassᴴ`. -/
theorem adjoinedPass_adjoint_merge (p : ℕ) (c : Fin p → PositionPair F O) :
    (adjoinedPass F O P p)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mergeCoordOn F O p c) =
      (mergeCoordOn F O p c ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.compPass P O.sort O.res.ι)ᴴ := by
  calc (adjoinedPass F O P p)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mergeCoordOn F O p c)
      = (adjoinedPass F O P p)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ mergeCoordOn F O p c) * F.compPass P O.sort O.res.ι) *
          (F.compPass P O.sort O.res.ι)ᴴ := by
        simp only [Matrix.mul_assoc, (compPass_old_unitary F O P).2, Matrix.mul_one]
    _ = ((adjoinedPass F O P p)ᴴ * adjoinedPass F O P p) * (mergeCoordOn F O p c ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (F.compPass P O.sort O.res.ι)ᴴ := by
        rw [← adjoinedPass_merge]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [(adjoinedPass_unitary F O P p).1, Matrix.one_mul]

end Adjoined

end SymPlGH.Evaluation.Odd
