module

public import SymPlGH.Paper.Section15PairsOfLoopsConjCutPairs
public import SymPlGH.Paper.Section15PairsOfLoopsShoreComm

/-!
# Lemma 15.66: the products of `J′` and of `J` on the carriers of a fine cut

On the carriers of a fine cut, `𝖢 𝖢` has the coordinates of two host letters, the product of pairs is the raw
product of the comparison code (`pairsMul_eq_cPairMulRaw`), `E_J` is its range (`pairLoopsProj_eq_hJ`) and `𝖡` is
the vacuum projection of the host (`gradeZeroProj_eq_cVacE`). So the agreement of the products of `J′` and of `J`
after `(𝖡 ⊗ 𝖡) E_J ⊗ E_J` is an identity of carrier matrices (`hPairMul_conj_agree`), and of carrier maps for any
carrier map with the conjugate matrix of the raw product (`cPairMulRaw_conj_agree`).

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker
open SymPlGH.Decision.Spaces.Pair

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

theorem kron_submatrix_equiv {A B A' B' A₂ B₂ A₂' B₂' : Type} (M : Matrix A B ℂ) (N : Matrix A₂ B₂ ℂ)
    (e : A' → A) (f : B' → B) (g : A₂' → A₂) (h : B₂' → B₂) :
    M.submatrix e f ⊗ₖ N.submatrix g h = (M ⊗ₖ N).submatrix (Prod.map e g) (Prod.map f h) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- **`𝖡 ⊗ 𝖡` is the vacuum projection of two host letters** on the carriers. -/
theorem gradeZeroPairProj_eq_cVacE :
    gradeZeroPairProj d = (hVac c ⊗ₖ hVac c).submatrix (pairCoords d) (pairCoords d) := by
  rw [gradeZeroPairProj, gradeZeroProj_eq_cVacE c, kron_submatrix_equiv]
  rfl

/-- **The products of `J′` and of `J` agree after `(𝖡 ⊗ 𝖡) E_J ⊗ E_J`**, on the carriers. -/
theorem hPairMul_conj_agree :
    entryConj (hPairMul c) * (((hVac c ⊗ₖ hVac c) * hJ c) ⊗ₖ hJ c) =
      hPairMul c * (((hVac c ⊗ₖ hVac c) * hJ c) ⊗ₖ hJ c) := by
  have key := conjPairsMul_gradeZeroPairs_pairLoops d
  rw [conjPairsMul, pairsMul_eq_cPairMulRaw c, gradeZeroPairProj_eq_cVacE c, pairLoopsProj_eq_hJ c,
    entryConj_submatrix, Matrix.submatrix_mul_equiv, kron_submatrix_equiv, prodMap_eq_prodCongr,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at key
  have k2 := congrArg (fun M => M.submatrix (pairCoords d).symm ((pairCoords d).prodCongr (pairCoords d)).symm) key
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using k2

/-- **The products of `J′` and of `J` agree after `(𝖡 ⊗ 𝖡) E_J ⊗ E_J`**, as carrier maps: for a carrier map `g`
with the conjugate matrix of the raw product of pairs. -/
theorem cPairMulRaw_conj_agree (g : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hg : PassedCarrier.mat g = entryConj (PassedCarrier.mat c.cPairMulRaw)) :
    ((c.cJRange ≫ (c.cVacE ⊗ₘ c.cVacE)) ⊗ₘ c.cJRange) ≫ g =
      ((c.cJRange ≫ (c.cVacE ⊗ₘ c.cVacE)) ⊗ₘ c.cJRange) ≫ c.cPairMulRaw := by
  apply PassedCarrier.Hom.ext
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, hg]
  exact hPairMul_conj_agree c

/-- **An opening determines the map**: two maps of words that open to the same carrier map are equal. -/
theorem fineCut_opens_left_unique {A B : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)}
    {f f' : A ⟶ B} {g : c.cw A.word ⟶ c.cw B.word} (h : c.Op f g) (h' : c.Op f' g) : f = f' := by
  have e := h.trans h'.symm
  have e2 : BalObj.hom f = BalObj.hom f' := (cancel_mono _).mp e
  exact e2

/-- **The conjugated raw product of pairs agrees with the raw product after `(𝖡 ⊗ 𝖡) J ⊗ J`**, as maps of the
fine cut: for a map `mC` opening to a carrier map with the conjugate matrix of the raw product. -/
theorem pairMulRaw_conj_agree
    (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj)
    (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hgC : PassedCarrier.mat gC = entryConj (PassedCarrier.mat c.cPairMulRaw)) (hopen : c.Op mC gC) :
    ((c.vacuum.jUncutRange ≫ (c.vacuum.V.e ⊗ₘ c.vacuum.V.e)) ⊗ₘ c.vacuum.jUncutRange) ≫ mC =
      ((c.vacuum.jUncutRange ≫ (c.vacuum.V.e ⊗ₘ c.vacuum.V.e)) ⊗ₘ c.vacuum.jUncutRange) ≫
        c.crossings.toCutCrossingsCore.pairMulRaw := by
  have hE := ((c.opens_jUncutRange.comp (c.opens_vacE.tensor c.opens_vacE)).tensor c.opens_jUncutRange)
  have hL := hE.comp hopen
  have hR := hE.comp c.opens_pairMulRaw
  have e := cPairMulRaw_conj_agree c gC hgC
  have hR' := hR
  erw [← e] at hR'
  exact fineCut_opens_left_unique c hL hR'

end SymPlGH.Paper.Section15Steps
