module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceRange

/-!
# The factor of a fused letter on the dual wire letter is an isometry (Lemma 15.17)

For a unitary source `U`, the factor `A` of the reading of a fused letter on the dual wire letter (`wirePieceA`: `1` on
the fused letter of the left shore, `U̅` on the fused letter of the right shore) satisfies `Aᴴ A = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The factor on the dual wire letter is an isometry** for a unitary source: `Aᴴ A = 1`. -/
theorem wirePieceA_conjTranspose_mul (laws : (X.adjoinWireDatum E false).Laws) {U : Matrix (Fin qP) (Fin qP) ℂ}
    (hU : Uᴴ * U = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) (c : Fin 2) :
    (X.wirePieceA R E UL c)ᴴ * X.wirePieceA R E UL c = 1 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) c
  · exact (congrArg (· * (1 : Matrix _ _ ℂ)) Matrix.conjTranspose_one).trans (Matrix.one_mul 1)
  · have he : ∀ i j, X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) i j) = star (U i j) :=
      fun i j => (laws.conj_embedding (UL i j)).trans (congrArg (starRingEnd ℂ) (hUL i j))
    have hb0 : ∀ b₀ b₀' : Fin qP, ∑ a, star (U a b₀) * U a b₀' = (1 : Matrix (Fin qP) (Fin qP) ℂ) b₀ b₀' :=
      fun b₀ b₀' => by
        rw [← hU, Matrix.mul_apply]
        rfl
    have h20 : ∀ b₀ b₀' : Fin qP, ∑ a, U a b₀ * star (U a b₀') = star (∑ a, star (U a b₀) * U a b₀') :=
      fun b₀ b₀' => by simp [star_sum, mul_comm]
    ext ⟨b, ⟨⟩⟩ ⟨b', ⟨⟩⟩
    have hb := hb0 b b'
    have h2 := h20 b b'
    change ∑ a : Fin qP × Unit, star (X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) a.1 b)) *
        X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) a.1 b') = (1 : Matrix (Fin qP × Unit)
          (Fin qP × Unit) ℂ) (b, ()) (b', ())
    have hs : ∑ x : Fin qP, star (X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) x b)) *
        X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) x b') =
          star ((1 : Matrix (Fin qP) (Fin qP) ℂ) b b') := by
      rw [← hb, ← h2]
      exact Finset.sum_congr rfl fun x _ => by rw [he x b, he x b', star_star]
    rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine hs.trans ?_
    by_cases h : b = b'
    · subst h
      have e1 : (1 : Matrix (Fin qP) (Fin qP) ℂ) b b = 1 := Matrix.one_apply_eq b
      have e2 : (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (b, ()) (b, ()) = 1 := Matrix.one_apply_eq _
      exact ((congrArg star e1).trans (star_one ℂ)).trans e2.symm
    · have h' : ((b, ()) : Fin qP × Unit) ≠ (b', ()) := fun e => h (congrArg Prod.fst e)
      have e1 : (1 : Matrix (Fin qP) (Fin qP) ℂ) b b' = 0 := Matrix.one_apply_ne h
      have e2 : (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (b, ()) (b', ()) = 0 := Matrix.one_apply_ne h'
      exact ((congrArg star e1).trans (star_zero ℂ)).trans e2.symm

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
