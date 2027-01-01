module

public import SymPlGH.Even.Direct.CapDiagCore
public import SymPlGH.Even.Direct.CupDiagDatum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal law of the genuine caps of the even record datum of the route

See Section 14.

Over the even record datum of the route, the genuine cap of `b` kills the transported readers of `bᵛ b` at two
different positions (`EvenDatumCore.capDiag_ne`), so `cap · Sel(i, j) = [i = j] cap · Sel(i, i)`
(`EvenDatumCore.capDiag`). The proof is that of `cupDiag` with the cap on the left: the two factors of the
selection commute (`selAt_pair_comm`), and the cup law of the letter `bᵛ` is used through its conjugate
transpose.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

/-- The genuine cap of a letter of a record datum as a matrix of its word `bᵛ b`. -/
def letterCapMat {L : ExactFieldPresentation} (R : RecordDatum L) (b : Fin R.letters) :
    Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [R.dual b, b]) L.K :=
  Matrix.of fun p q => R.cap b p q

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- A principal submatrix of a Hermitian matrix is Hermitian. -/
theorem submatrix_hermitian {Y Y' : Type} (M : Matrix Y' Y' ℂ) (hM : M.IsHermitian) (g : Y ≃ Y') :
    (M.submatrix g g).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun hM.eq (g a)) (g b)

/-- Right multiplication by a slot idempotent of a different index annihilates the slot, after a
cast between equal slots. -/
theorem slotIdem_mul_cast' {s s' : C.sorts} (h : s = s') (i : Fin (C.family.slotCount C.sort s))
    (j : Fin (C.family.slotCount C.sort s')) (hij : i.val ≠ j.val) (x : C.family.X s) :
    rightMulM (C.family.compMulOf C.sort C.resolution.ι)
        (slotIdem C.resolution s' j (cast (congrArg C.family.X h) x)) *
      rightMulM (C.family.compMulOf C.sort C.resolution.ι) (slotIdem C.resolution s i x) = 0 := by
  subst h
  simp only [cast_eq]
  rw [slotIdem_mul C.resolution C.full]
  have : j ≠ i := fun e => hij (congrArg Fin.val e).symm
  simp [this]

/-- The conjugate transpose of the transpose of a Hermitian matrix is its transpose. -/
theorem transpose_conjTranspose_of_herm {Y : Type} (N : Matrix Y Y ℂ) (h : N.IsHermitian) : Nᵀᴴ = Nᵀ := by
  ext a c
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact congrFun (congrFun h.eq c) a

/-- The conjugate transpose of the cup law: from `A B Nᵀ = 0` with `A`, `B`, `N` Hermitian, `Nᵀ (B A) = 0`. -/
theorem law_conj {Y : Type} [Fintype Y] (A B N : Matrix Y Y ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hN : N.IsHermitian) (h : A * B * Nᵀ = 0) : Nᵀ * (B * A) = 0 := by
  have hl := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    transpose_conjTranspose_of_herm N hN] at hl
  exact hl

variable (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The genuine cap kills the transported readers at two different positions** (Section 14). -/
theorem capDiag_ne (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (i j : ℕ) (hij : i ≠ j) :
    ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) b) *
      (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] (fun k => if k = 0 then i else j) = 0 := by
  have hpair : (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] (fun k => if k = 0 then i else j) =
      firstOn ((C.datum f conj).readerAt ((C.datum f conj).dual b) i) (WordIdx (C.datum f conj).letterDim [b]) *
        passOn ((C.datum f conj).refPassage laws ((C.datum f conj).dual b))
          (firstOn ((C.datum f conj).readerAt b j) Unit) :=
    selAt_pair laws _ _ _
  have hcomm := selAt_pair_comm laws ((C.datum f conj).dual b) b i j
  rw [hpair]
  apply Matrix.map_injective L.complexEmbedding.injective
  show Matrix.map _ _ = Matrix.map _ _
  have hcm' := congrArg (Matrix.map · L.complexEmbedding) hcomm
  simp only [Matrix.map_mul, firstOn_map, passOn_map] at hcm'
  rw [Matrix.map_mul, Matrix.map_mul, one_kron_map, firstOn_map, passOn_map, firstOn_map,
    Matrix.map_zero _ (map_zero _)]
  have hcap : (letterCapMat (C.datum f conj) b).map L.complexEmbedding = capOf (finCongr (C.dim_dual b)) := by
    ext p q
    rw [Matrix.map_apply]
    change L.complexEmbedding (f (C.complexData.cap b p q)) = _
    rw [hf _ (C.complexData.cap_mem b p q)]
    rfl
  rw [hcap]
  by_cases hi : i < C.family.slotCount C.sort (C.inputs.letterSort (dualAt b))
  · by_cases hj : j < C.family.slotCount C.sort (C.inputs.letterSort b)
    · have h1 : ((C.datum f conj).readerAt ((C.datum f conj).dual b) i).map L.complexEmbedding =
          openedSum (C.family.compMulOf C.sort C.resolution.ι)
            (C.slotGamma (C.inputs.letterSort (dualAt b)) ⟨i, hi⟩) (C.letterReader (dualAt b)).proj :=
        readerAt_map_pos (conj := conj) hf (dualAt b) i hi
      rw [h1, readerAt_map_pos (conj := conj) hf b j hj] at hcm' ⊢
      have hcm := C.complexData_laws.to_reference_laws.hcm (dualAt b)
      rw [← refPassage_map_cinv hf hc laws (dualAt b)] at hcm
      have passes := passage_slotGamma (dualAt b) (C.inputs.letterSort b) ⟨j, hj⟩
      rw [← (refPassage_map_c hf laws (dualAt b)).trans (congrFun C.complexData_passage (dualAt b))] at passes
      have hs : C.inputs.letterSort (dualAt b) = C.inputs.letterSort b := (C.letterSort_dual b).symm
      refine capPair_sel_eq_zero _ _ _ _ _ _ _ hcm ((C.letterCarrier (dualAt b)).unitary _).2 passes
        (fun a c => ((C.letterCarrier (dualAt b)).magic _).hermitian a c) (finCongr (C.dim_dual b))
        (cast (congrArg C.family.X hs)) ?_ ?_ hcm'
      · intro x y y' hxy
        have hd : dimOf names[nameOf b] = dimOf names[nameOf (dualAt b)] := (C.dim_dual b).symm
        have law := C.cupLaw_general (nameOf (dualAt b)) (nameOf b) (nameOf_dualAt b).symm (orientOf (dualAt b))
          (orientOf b) (by simp [dualAt]) hd hs x y y' hxy
        exact law_conj _ _ _ ((C.reader _ _).herm x)
          (((C.carrier (nameOf (dualAt b)) (orientOf (dualAt b))).magic _).hermitian y y')
          (submatrix_hermitian _ ((C.reader _ _).herm y) _) law
      · intro x
        exact C.slotIdem_mul_cast' hs ⟨i, hi⟩ ⟨j, hj⟩ hij x
    · have h2 : ((C.datum f conj).readerAt b j).map L.complexEmbedding = 0 := readerAt_map_neg (conj := conj) b j hj
      rw [h2, firstOn_zero, passOn_zero, Matrix.mul_zero, Matrix.mul_zero]
  · have h1 : ((C.datum f conj).readerAt ((C.datum f conj).dual b) i).map L.complexEmbedding = 0 :=
      readerAt_map_neg (conj := conj) (dualAt b) i hi
    rw [h1, firstOn_zero, Matrix.zero_mul, Matrix.mul_zero]

end EvenDatumCore

end SymPlGH.Record.Direct
