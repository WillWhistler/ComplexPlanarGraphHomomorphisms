module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableTransferLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MultResolution

/-!
# Resolutions of the multiplicity on transferred tables

Equations are imposed on those entries over the real algebraic numbers, at the blocks of type Q
(Lemma 17.27). A resolution of the multiplicity of a letter (`MultResolution`) has algebraic
entries, so it is a constant
of the transfer: when the tags and the units of the letter are transferred, the same projections resolve the
multiplicity on the transferred tables (`MultResolution.transfer`). The rank of the product of a tag and a projection,
an idempotent since the two commute and the tags are idempotent (`hidemT`), is its trace, a polynomial in the entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

section Transfer

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {R₀ : RegularFibre F Lab} {B : FiniteGens F} {σ : Type} {za : σ → ℂ}
  {t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ} {wa : σ → ℂ} {ht : SameGram (R₀.gauge R₀.wordGauge) B t}
  {y : L} {G : Type} {Blk : Type} {Bn μ : ℕ}

private theorem rank_cast_eq_trace {n : Type} [Fintype n] [DecidableEq n] {z : Matrix n n ℂ} (idem : z * z = z) :
    (z.rank : ℂ) = Matrix.trace z := by
  rw [← Matrix.finrank_range_mulVecLin]
  exact Odd.Positions.finrank_range_eq_trace idem

/-- **A resolution of the multiplicity stays a resolution on the transferred tables** (Lemma 17.26): the same
projections, with the transferred tags and units. -/
theorem MultResolution.transfer (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    {Tf₁ : G → ∀ a b : Lab, Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b)
      ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b) ℂ}
    {Tf₂ : G → ∀ a b : Lab, Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b)
      ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b) ℂ}
    {ML₁ MR₁ : Blk → Fin Bn → Fin Bn → ∀ a b : Lab, Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b)
      ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b) ℂ}
    {ML₂ MR₂ : Blk → Fin Bn → Fin Bn → ∀ a b : Lab,
      Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b)
        ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b) ℂ}
    {Pm : Fin μ → ∀ a b : Lab, Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b)
      ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b) ℂ}
    (hT : ∀ g a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (Tf₁ g a b)
      (Tf₂ g a b))
    (hL : ∀ i p q a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (ML₁ i p q a b)
      (ML₂ i p q a b))
    (hR : ∀ i p q a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (MR₁ i p q a b)
      (MR₂ i p q a b))
    {Pm₂ : Fin μ → ∀ a b : Lab, Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b)
      ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b) ℂ}
    (hPm : ∀ k a b i j, Pm₂ k a b i j = Pm k a b i j)
    (hidemT : ∀ g a b, Tf₁ g a b * Tf₁ g a b = Tf₁ g a b)
    (h : MultResolution (R := R₀.gauge R₀.wordGauge) Tf₁ ML₁ MR₁ Pm) :
    MultResolution (R := tableFibre (R₀.gauge R₀.wordGauge) B t ht) Tf₂ ML₂ MR₂ Pm₂ := by
  have hP : ∀ k a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (Pm k a b)
      (Pm₂ k a b) := fun k a b => JMat.of fun i j => by
    rw [hPm k a b i j]
    exact JNum.const (mem_algNum.mp (h.alg k a b i j))
  have commT : ∀ g k a b, Tf₂ g a b * Pm₂ k a b = Pm₂ k a b * Tf₂ g a b := fun g k a b =>
    JMat.eq_of htr ((hT g a b).mul (hP k a b)) ((hP k a b).mul (hT g a b)) (h.commT g k a b)
  exact {
    herm := fun k a b => JMat.eq_of htr (hP k a b).conjTranspose (hP k a b) (h.herm k a b)
    idem := fun k a b => JMat.eq_of htr ((hP k a b).mul (hP k a b)) (hP k a b) (h.idem k a b)
    orth := fun k k' a b hk => JMat.eq_of htr ((hP k a b).mul (hP k' a b)) JMat.zero (h.orth k k' a b hk)
    sum := fun a b => JMat.eq_of htr (JMat.sum _ fun k _ => hP k a b) JMat.one (h.sum a b)
    commT := commT
    commL := fun k i p q a b => JMat.eq_of htr ((hP k a b).mul (hL i p q a b)) ((hL i p q a b).mul (hP k a b))
      (h.commL k i p q a b)
    commR := fun k i p q a b => JMat.eq_of htr ((hP k a b).mul (hR i p q a b)) ((hR i p q a b).mul (hP k a b))
      (h.commR k i p q a b)
    rank := fun g k a b => by
      have hid₁ : Tf₁ g a b * Pm k a b * (Tf₁ g a b * Pm k a b) = Tf₁ g a b * Pm k a b := by
        calc Tf₁ g a b * Pm k a b * (Tf₁ g a b * Pm k a b) = Tf₁ g a b * (Pm k a b * Tf₁ g a b) * Pm k a b := by
              simp only [Matrix.mul_assoc]
          _ = Tf₁ g a b * (Tf₁ g a b * Pm k a b) * Pm k a b := by rw [h.commT g k a b]
          _ = Tf₁ g a b * Tf₁ g a b * (Pm k a b * Pm k a b) := by simp only [Matrix.mul_assoc]
          _ = Tf₁ g a b * Pm k a b := by rw [hidemT g a b, h.idem k a b]
      have hJ := (hT g a b).mul (hP k a b)
      have hid₂ := JMat.eq_of htr (hJ.mul hJ) hJ hid₁
      have htrace := JNum.eq_of htr (JNum.trace hJ) (JNum.const (isAlgebraic_natCast (Tf₁ g a b * Pm k a b).rank))
        (rank_cast_eq_trace hid₁).symm
      have e : (Tf₂ g a b * Pm₂ k a b).rank = (Tf₁ g a b * Pm k a b).rank := by
        exact_mod_cast (rank_cast_eq_trace hid₂).trans htrace
      rw [e]
      exact h.rank g k a b
    alg := fun k a b i j => by rw [hPm k a b i j]; exact h.alg k a b i j }

end Transfer

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
