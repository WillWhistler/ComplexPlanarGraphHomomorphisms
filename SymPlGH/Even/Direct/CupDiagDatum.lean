module

public import SymPlGH.Even.Direct.CupDiagCore
public import SymPlGH.Even.Direct.Even.EvenTransportSel
public import SymPlGH.Even.Direct.RailPassSel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal law of the genuine cups of the even record datum of the route

Lemma 14.34 (a genuine cup intertwines `Θ_i` with its mate, Lemma 13.23),
Lemma 13.23.

Over the even record datum of the route `C.datum f conj`, the transported readers of a cup word
`b bᵛ` at two different positions `i ≠ j` kill the genuine cup of `b` (`EvenDatumCore.cupDiag_ne`), so
`Sel(i, j) · cup = [i = j] Sel(i, i) · cup` (`EvenDatumCore.cupDiag`). The proof reads the statement in
`ℂ` and applies `selPair_cup_eq_zero` with the cup law of the name of `b` (`EvenDatumCore.cupLaw`) and the
orthogonality of the coordinate idempotents of one point at two slots (`slotIdem_mul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

/-- The genuine cup of a letter of a record datum as a matrix of its word `b bᵛ`. -/
def letterCupMat {L : ExactFieldPresentation} (R : RecordDatum L) (b : Fin R.letters) :
    Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim []) L.K :=
  Matrix.of fun p q => R.cup b p q

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The passage block is unchanged by casting along an equality of slots. -/
theorem passageBlock_cast {Y : Type} [Fintype Y] [DecidableEq Y] (P : C.family.Carrier Y) {s s' : C.sorts}
    (h : s = s') (y y' : C.family.X s) :
    passageBlock (P.pass s') (cast (congrArg C.family.X h) y) (cast (congrArg C.family.X h) y') =
      passageBlock (P.pass s) y y' := by
  subst h
  rfl

/-- Right multiplication by slot idempotents of different indices, after a cast, gives zero. -/
theorem slotIdem_mul_cast {s s' : C.sorts} (h : s = s') (i : Fin (C.family.slotCount C.sort s))
    (j : Fin (C.family.slotCount C.sort s')) (hij : i.val ≠ j.val) (x : C.family.X s) :
    rightMulM (C.family.compMulOf C.sort C.resolution.ι) (slotIdem C.resolution s i x) *
      rightMulM (C.family.compMulOf C.sort C.resolution.ι)
        (slotIdem C.resolution s' j (cast (congrArg C.family.X h) x)) = 0 := by
  subst h
  simp only [cast_eq]
  rw [slotIdem_mul C.resolution C.full]
  have : i ≠ j := fun e => hij (congrArg Fin.val e)
  simp [this]

/-- **The cup law at the letters of a name** (Lemma 13.23): the field `cupLaw` read at the reader of the other
orientation as indexed by any name equal to it. -/
theorem cupLaw_general (i i' : Fin names.length) (hi : i' = i) (o o' : Bool) (ho : o' = !o)
    (hd : dimOf names[i'] = dimOf names[i]) (hs : C.letterSort i o = C.letterSort i' o')
    (x : C.family.X (C.letterSort i o)) (y y' : C.family.X (C.letterSort i' o'))
    (hx : cast (congrArg C.family.X hs) x ≠ y') :
    (C.reader i o).proj x * passageBlock ((C.carrier i o).pass (C.letterSort i' o')) y y' *
      (((C.reader i' o').proj y).submatrix (finCongr hd).symm (finCongr hd).symm)ᵀ = 0 := by
  subst hi ho
  obtain ⟨y₀, rfl⟩ : ∃ y₀, y = cast (congrArg C.family.X hs) y₀ :=
    ⟨cast (congrArg C.family.X hs).symm y, by simp⟩
  obtain ⟨y₀', rfl⟩ : ∃ y₀', y' = cast (congrArg C.family.X hs) y₀' :=
    ⟨cast (congrArg C.family.X hs).symm y', by simp⟩
  rw [passageBlock_cast C (C.carrier _ o) hs]
  have hne : x ≠ y₀' := fun h => hx (by rw [h])
  have law := C.cupLaw _ o x y₀ y₀' hne
  have hsub : ((C.reader _ (!o)).proj (cast (congrArg C.family.X hs) y₀)).submatrix (finCongr hd).symm
      (finCongr hd).symm = (C.reader _ (!o)).proj (cast (congrArg C.family.X hs) y₀) := by
    ext u v
    rfl
  rw [hsub]
  exact law

/-- A letter and its dual have the same sort. -/
theorem letterSort_dual (b : Fin (2 * names.length)) :
    C.inputs.letterSort b = C.inputs.letterSort (dualAt b) := by
  change C.letterSort (nameOf b) (orientOf b) = C.letterSort (nameOf (dualAt b)) (orientOf (dualAt b))
  have h1 : nameOf (dualAt b) = nameOf b := nameOf_dualAt b
  have h2 : orientOf (dualAt b) = !orientOf b := by simp [dualAt]
  rw [h1, h2]
  exact sortFlip_eq (C.letterSort (nameOf b)) (C.sortMate (nameOf b)) (orientOf b)

variable (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The transported readers at two different positions kill a genuine cup** (Lemmas 13.23 and 14.34). -/
theorem cupDiag_ne (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (i j : ℕ) (hij : i ≠ j) :
    (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then i else j) *
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) b) = 0 := by
  have hpair : (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then i else j) =
      firstOn ((C.datum f conj).readerAt b i) (WordIdx (C.datum f conj).letterDim [(C.datum f conj).dual b]) *
        passOn ((C.datum f conj).refPassage laws b)
          (firstOn ((C.datum f conj).readerAt ((C.datum f conj).dual b) j) Unit) :=
    selAt_pair laws b _ _
  rw [hpair]
  apply Matrix.map_injective L.complexEmbedding.injective
  show Matrix.map _ _ = Matrix.map _ _
  rw [Matrix.map_mul, Matrix.map_mul, one_kron_map, firstOn_map, passOn_map, firstOn_map,
    Matrix.map_zero _ (map_zero _)]
  have hcup : (letterCupMat (C.datum f conj) b).map L.complexEmbedding = cupOf (finCongr (C.dim_dual b)) := by
    ext p q
    rw [Matrix.map_apply]
    change L.complexEmbedding (f (C.complexData.cup b p q)) = _
    rw [hf _ (C.complexData.cup_mem b p q)]
    rfl
  rw [hcup]
  by_cases hi : i < C.family.slotCount C.sort (C.inputs.letterSort b)
  · by_cases hj : j < C.family.slotCount C.sort (C.inputs.letterSort (dualAt b))
    · have h2 : ((C.datum f conj).readerAt ((C.datum f conj).dual b) j).map L.complexEmbedding =
          openedSum (C.family.compMulOf C.sort C.resolution.ι)
            (C.slotGamma (C.inputs.letterSort (dualAt b)) ⟨j, hj⟩) (C.letterReader (dualAt b)).proj :=
        readerAt_map_pos (conj := conj) hf (dualAt b) j hj
      rw [readerAt_map_pos (conj := conj) hf b i hi, h2]
      have hcm := C.complexData_laws.to_reference_laws.hcm b
      rw [← refPassage_map_cinv hf hc laws b] at hcm
      have passes := passage_slotGamma b (C.inputs.letterSort (dualAt b)) ⟨j, hj⟩
      rw [← (refPassage_map_c hf laws b).trans (congrFun C.complexData_passage b)] at passes
      have hs := C.letterSort_dual b
      refine selPair_cup_eq_zero _ _ _ _ _ _ _ hcm ((C.letterCarrier b).unitary _).2 passes
        (fun a c => ((C.letterCarrier b).magic _).hermitian a c) (finCongr (C.dim_dual b))
        (cast (congrArg C.family.X hs)) ?_ ?_
      · intro x y y' hxy
        exact C.cupLaw_general (nameOf b) (nameOf (dualAt b)) (nameOf_dualAt b) (orientOf b)
          (orientOf (dualAt b)) (by simp [dualAt]) (C.dim_dual b) hs x y y' hxy
      · intro x
        exact C.slotIdem_mul_cast hs ⟨i, hi⟩ ⟨j, hj⟩ hij x
    · have h2 : ((C.datum f conj).readerAt ((C.datum f conj).dual b) j).map L.complexEmbedding = 0 :=
        readerAt_map_neg (conj := conj) (dualAt b) j hj
      rw [h2, firstOn_zero, passOn_zero, Matrix.mul_zero,
        Matrix.zero_mul]
  · rw [readerAt_map_neg (conj := conj) b i hi, firstOn_zero, Matrix.zero_mul, Matrix.zero_mul]

include hf hc in
/-- **The diagonal law of a genuine cup** (Lemmas 13.23 and 14.34): `Sel(i, j) · cup = [i = j] Sel(i, i) · cup`
on the transported readers of `b bᵛ`. -/
theorem cupDiag (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (i j : ℕ) :
    (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then i else j) *
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) b) =
    if i = j then (C.datum f conj).selAt laws [b, (C.datum f conj).dual b] (fun k => if k = 0 then i else i) *
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C.datum f conj) b) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    exact C.cupDiag_ne hf hc laws b i j hij

end EvenDatumCore

end SymPlGH.Record.Direct
