module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRangeIso
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

/-!
# The copy of the range of a cut reader is nonzero at a live piece (Lemma 15.17)

Lemma 15.17 (the piece is live: its reader cut by `c₀` is nonzero), Lemma 15.17 (the source is unitary).

The copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` of the range of the cut reader `Θ` of a piece is `(1 ⊗ (A ⊗ B))` applied to the cut
reader `(L_(c₀) ⊗ 1) Θ`. When `A` and `B` are isometries it is nonzero as soon as the cut reader is
(`kron_copy_mul_ne_zero`). The factors of the reading of a fused letter on the wire word are isometries for a unitary
source (`ResolvedChargedData.wirePieceA_conjTranspose_mul`, `ResolvedChargedData.wirePieceB_conjTranspose_mul`), and
the cut reader of a live piece is nonzero since the reading of opened bimodule maps is injective
(`RecordDatum.unitValC_ocut_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Copy

variable {G Y₁ Y₂ W₁ W₂ : Type} [Fintype G] [DecidableEq G] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype W₁] [Fintype W₂]

/-- **The copy of the range of a cut reader by isometries is nonzero when the cut reader is.** -/
theorem kron_copy_mul_ne_zero (Lz : Matrix G G ℂ) (A : Matrix W₁ Y₁ ℂ) (B : Matrix W₂ Y₂ ℂ) (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (Θ : Matrix (G × (Y₁ × Y₂)) (G × (Y₁ × Y₂)) ℂ)
    (h : (Lz ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ ≠ 0) : (Lz ⊗ₖ (A ⊗ₖ B)) * Θ ≠ 0 := by
  intro h0
  apply h
  have e : (Lz ⊗ₖ (A ⊗ₖ B)) = ((1 : Matrix G G ℂ) ⊗ₖ (A ⊗ₖ B)) * (Lz ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hI : ((1 : Matrix G G ℂ) ⊗ₖ (A ⊗ₖ B))ᴴ * ((1 : Matrix G G ℂ) ⊗ₖ (A ⊗ₖ B)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hA, hB, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one]
  rw [e, Matrix.mul_assoc] at h0
  have h1 := congrArg (((1 : Matrix G G ℂ) ⊗ₖ (A ⊗ₖ B))ᴴ * ·) h0
  simp only [Matrix.mul_zero] at h1
  rwa [← Matrix.mul_assoc, hI, Matrix.one_mul] at h1

/-- **Reindexing the second factor keeps a cut reader nonzero**: `L ⊗ 1` commutes with a renumbering of the second
coordinate. -/
theorem kron_one_mul_submatrix_ne_zero {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (Lz : Matrix G G ℂ) (g : Y ≃ Y') (M : Matrix (G × Y) (G × Y) ℂ)
    (h : (Lz ⊗ₖ (1 : Matrix Y Y ℂ)) * M ≠ 0) :
    (Lz ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      M.submatrix (Equiv.prodCongr (Equiv.refl G) g).symm (Equiv.prodCongr (Equiv.refl G) g).symm ≠ 0 := by
  have hK : (Lz ⊗ₖ (1 : Matrix Y' Y' ℂ)) = (Lz ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
      (Equiv.prodCongr (Equiv.refl G) g).symm (Equiv.prodCongr (Equiv.refl G) g).symm := by
    ext ⟨i, y⟩ ⟨j, y'⟩
    simp [Matrix.one_apply]
  rw [hK, Matrix.submatrix_mul_equiv]
  intro h0
  apply h
  have h1 := congrArg (fun N => N.submatrix (Equiv.prodCongr (Equiv.refl G) g) (Equiv.prodCongr (Equiv.refl G) g)) h0
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id,
    Matrix.submatrix_zero] at h1
  exact h1

end Copy

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A nonzero cut of an opened bimodule map reads as a nonzero matrix** (the reading of opened bimodule maps is
injective). -/
theorem unitValC_ocut_ne_zero {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    {f : R.OMap u v} (hf : R.OBimod laws f) (h : ocut R z f ≠ 0) : R.unitValC laws (ocut R z f) ≠ 0 := by
  intro h0
  apply h
  have h0' : R.unitValC laws (ocut R z f) = R.unitValC laws (0 : R.OMap u v) := by
    rw [h0]
    ext p q
    simp [unitValC, atUnit]
  exact R.openedHom_injective laws (RecordDatum.obimod_ocut (laws := laws) hz hf) (obimod_zero (laws := laws))
    (Chains.BimHom.ext h0')

end RecordDatum

namespace ResolvedChargedData

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The factor on the wire letter is an isometry** for a unitary source: `Bᴴ B = 1`. -/
theorem wirePieceB_conjTranspose_mul {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : Uᴴ * U = 1)
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) (c : Fin 2) :
    (X.wirePieceB R E UL c)ᴴ * X.wirePieceB R E UL c = 1 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) c
  · exact (congrArg (· * (1 : Matrix _ _ ℂ)) Matrix.conjTranspose_one).trans (Matrix.one_mul 1)
  · ext ⟨b, ⟨⟩⟩ ⟨b', ⟨⟩⟩
    have hb : ∑ a, star (U a b) * U a b' = (1 : Matrix (Fin qP) (Fin qP) ℂ) b b' := by
      rw [← hU]
      rfl
    change ∑ a : Fin qP × Unit, star (X.L.complexEmbedding (UL a.1 b)) * X.L.complexEmbedding (UL a.1 b') =
      (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (b, ()) (b', ())
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine (Finset.sum_congr rfl fun x _ => by rw [hUL x b, hUL x b']).trans (hb.trans ?_)
    by_cases h : b = b'
    · subst h
      have e1 : (1 : Matrix (Fin qP) (Fin qP) ℂ) b b = 1 := Matrix.one_apply_eq b
      have e2 : (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (b, ()) (b, ()) = 1 := Matrix.one_apply_eq _
      exact e1.trans e2.symm
    · have h' : ((b, ()) : Fin qP × Unit) ≠ (b', ()) := fun e => h (congrArg Prod.fst e)
      have e1 : (1 : Matrix (Fin qP) (Fin qP) ℂ) b b' = 0 := Matrix.one_apply_ne h
      have e2 : (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (b, ()) (b', ()) = 0 := Matrix.one_apply_ne h'
      exact e1.trans e2.symm

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
