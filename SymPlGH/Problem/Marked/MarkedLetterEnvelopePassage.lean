module

public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# A matrix-host passage on the original marked letter

The letter enters its neutral matrix envelope and returns to the
same occupied chart. Only the intermediate host is neutral. The
two original letter cuts retain their current labels and order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool} {word : Fin c → Bool}
  {current : Fin c → R.PortCurrent}
  {I D Y : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r

private theorem zeroAppend (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

/-- The two independent envelope factors and both copies of the
probe identity contribute to the full marked letter read. -/
theorem exists_placedLetterEnvelopePassage
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (H : Matrix (Fin c → Colour) Y ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (V : Matrix I Y ℂ) (T : Matrix (I × D) (D × I) ℂ)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (enter : MarkedRectangularOperator R word host current 0)
    (exit : MarkedRectangularOperator R host word 0 current)
    (embed : P.field.K →+* ℂ) (e g v u : P.field.K)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readG : G.table.map embed = embed g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (readIn : enter.table.map embed = embed v • (K * V * Hᴴ))
    (readOut : exit.table.map embed = embed u • (H * Vᴴ * Kᴴ)) :
    ∃ S : MarkedRectangularOperator R (Fin.append probe word) (Fin.append word probe)
        (Fin.append 0 current) (Fin.append current 0),
      S.table.map embed = embed ((u * e) * (g * (e * v))) •
        (orderedProductChart H J * restrictProbePassage V T * (orderedProductChart J H)ᴴ) := by
  let first := (E.parallel enter).castWordsAndCurrents rfl rfl rfl (zeroAppend b a)
  let last := (exit.parallel E).castWordsAndCurrents rfl rfl (zeroAppend a b) rfl
  have firstRead : first.table.map embed = embed (e * v) •
      (orderedProductChart J K * ((1 : Matrix D D ℂ) ⊗ₖ V) * (orderedProductChart J H)ᴴ) := by
    dsimp only [first]
    rw [table_castWordsAndCurrents]
    apply table_map_parallel_supported E enter embed J J H K _ _ e v _ readIn
    simpa only [Matrix.mul_one] using readE
  have lastRead : last.table.map embed = embed (u * e) •
      (orderedProductChart H J * (Vᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (orderedProductChart K J)ᴴ) := by
    dsimp only [last]
    rw [table_castWordsAndCurrents]
    apply table_map_parallel_supported exit E embed K H J J _ _ u e readOut
    simpa only [Matrix.mul_one] using readE
  have middle := table_map_series_supported first G embed
    (orderedProductChart J H) (orderedProductChart J K) (orderedProductChart K J)
    ((1 : Matrix D D ℂ) ⊗ₖ V) T (e * v) g (orderedProductChart_isometry J K jIso kIso) firstRead readG
  have whole := table_map_series_supported (first.series G) last embed
    (orderedProductChart J H) (orderedProductChart K J) (orderedProductChart H J)
    (T * ((1 : Matrix D D ℂ) ⊗ₖ V)) (Vᴴ ⊗ₖ (1 : Matrix D D ℂ)) (g * (e * v)) (u * e)
    (orderedProductChart_isometry K J kIso jIso) middle lastRead
  refine ⟨(first.series G).series last, ?_⟩
  rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc (Vᴴ ⊗ₖ (1 : Matrix D D ℂ))]
  exact whole

end SymPlGH.TwoSorted.MarkedRectangularOperator
