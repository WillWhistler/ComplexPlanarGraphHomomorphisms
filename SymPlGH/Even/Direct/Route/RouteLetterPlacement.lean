module

public import SymPlGH.Even.Direct.EntrancePacketLetter
public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs
public import SymPlGH.Even.Direct.Even.EvenRouteBankTransfer

/-!
# The placement of an actual letter on the local palette with extended coefficients

Theorem 14.1, Section 14 (the Gram multiplier), Section 15.

An entrance letter over an exact field `E` receiving the field of the datum is placed on the ports of its
physical word, with its currents read modulo the loosened orders, on the local palette with coefficients
extended to `E` (`EntranceLetter.localPlacement`). Its chart is its coordinate isometry read in `ℂ`
(`EntranceLetter.chartC`, an isometry by `chartC_iso`), and its placed identity is the range projection of
the letter, an actual gadget up to the nonzero Gram multiplier, which lies in `E` and not in general in the
field of the datum (`chartC_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {E : ExactFieldPresentation} [StarRing E.K]
  {ι : P.field.K →+* E.K} (L : EntranceLetter R ι)

namespace EntranceLetter

/-- **The coordinate chart of an entrance letter**, read in `ℂ`. -/
def chartC : Matrix (Fin L.fine.length → Fin q ⊕ Fin q) (Fin L.dim) ℂ :=
  fun z a => E.complexEmbedding (L.embed a (List.ofFn z))

/-- **The chart of an entrance letter is an isometry** (Theorem 14.1). -/
theorem chartC_iso (starMap : ∀ z : E.K, E.complexEmbedding (star z) = star (E.complexEmbedding z)) :
    L.chartCᴴ * L.chartC = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, chartC, Matrix.one_apply]
  have h := congrArg E.complexEmbedding (L.isometry a.val b.val a.isLt b.isLt)
  rw [map_sum] at h
  simp only [map_mul, starMap] at h
  rw [h]
  by_cases hab : a = b
  · simp [hab]
  · have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    simp [hab, this]

/-- **The placed identity of an entrance letter** (Section 14): the range projection of the letter is an
actual gadget up to its Gram multiplier, so the identity is a bank member of the local palette with extended
coefficients at the chart of the letter. -/
theorem chartC_wire (period : ℕ) (keep : ∀ z, E.complexEmbedding (ι z) = P.field.complexEmbedding z)
    (starMap : ∀ z : E.K, E.complexEmbedding (star z) = star (E.complexEmbedding z)) :
    (1 : Matrix (Fin L.dim) (Fin L.dim) ℂ) ∈ (localExt R period ι).currentCodeMapBank L.fine.get L.fine.get
      (R.loosenCurrent period ∘ currentAt R L.current) (R.loosenCurrent period ∘ currentAt R L.current)
      L.chartC L.chartC := by
  obtain ⟨c, hc, G, read⟩ := L.projection
  refine currentCodeMapBank_coefficientExtend_read ι keep (G.loosen period) c hc ?_
  ext y z
  rw [table_loosen, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_one, Matrix.mul_apply, ← keep, read y z]
  simp only [map_mul, map_sum, starMap, smul_eq_mul, chartC, Matrix.conjTranspose_apply]

/-- **The placement of an entrance letter** on the local palette with extended coefficients (Theorem 14.1). -/
def localPlacement (period : ℕ) (keep : ∀ z, E.complexEmbedding (ι z) = P.field.complexEmbedding z)
    (starMap : ∀ z : E.K, E.complexEmbedding (star z) = star (E.complexEmbedding z)) :
    PortPlacement (localExt R period ι) (Fin L.dim) :=
  PortPlacement.ofWire L.fine.length L.fine.get (R.loosenCurrent period ∘ currentAt R L.current) L.chartC
    (L.chartC_iso starMap) (L.chartC_wire period keep starMap)

end EntranceLetter

end SymPlGH.Record.Direct
