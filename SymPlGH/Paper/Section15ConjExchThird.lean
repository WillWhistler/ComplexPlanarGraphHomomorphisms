module

public import SymPlGH.Paper.Section15ConjExch

/-!
# The conjugate exchange in the third slot of the half-braid

Lemma 13.9 (five wires) for the exchanges of the fine strands `p′`, `p` through `l`, with the conjugate `ū` of the
exchange of `p` through `l`: the exchange of `p′` through `p` and of `p′` through `l` are realisable passages of
Step 1, the conjugate exchange is realisable by the conjugation rule with real charts, and the vector `𝟙` of `l`
is transparent for both passages through `l`.

* **`FineCodeData.exchConj_braid_third`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open SymPlGH.Paper.Section15Steps

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  (d : FineCodeData X CR CL)

/-- **Lemma 13.9 with the conjugate exchange in the third slot**: the exchange of `p′` through `p`, the exchange
of `p′` through `l` and the conjugate `ū` of the exchange of `p` through `l` satisfy the half-braid relation. -/
theorem exchConj_braid_third (p' p l : Bool) :
    ProbeHalfBraid (d.exch p' p) (d.exch p' l) ((d.exch p l).map χ) := by
  have := d.nonempty p'
  have := d.nonempty p
  have := d.nonempty l
  have pointU : ∀ a : FineProbeLabel S T p', passageBlock (d.exch p' l) a a *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 :=
    fun a => by
      have hu := (d.F.exchange p' l).units.second
      funext y
      have e := hu y a a
      simp only [ite_true] at e
      simpa [Matrix.mulVec, dotProduct, passageBlock] using e
  have pointV : ∀ a : FineProbeLabel S T p, passageBlock ((d.exch p l).map χ) a a *ᵥ (fun _ => (1 : ℂ)) =
      fun _ => 1 := fun a => by
    have hu := (probeExchangeUnits_map_conj (d.F.exchange p l).units).second
    funext y
    have e := hu y a a
    simp only [ite_true] at e
    simpa [Matrix.mulVec, dotProduct, passageBlock] using e
  have nativeV : (d.exch p l).map χ ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore p) (fun _ : Fin 1 => d.F.shore l))
      (Fin.append (fun _ : Fin 1 => d.F.shore l) (fun _ : Fin 1 => d.F.shore p))
      (Fin.append 0 0) (Fin.append 0 0) (orderedProductChart (d.F.chart p) (d.F.chart l))
      (orderedProductChart (d.F.chart l) (d.F.chart p)) := by
    have h0 := (d.F.exchange p l).mem_currentCodeMapBank
    rw [SymPlGH.finAppend_zero_zero] at h0
    have hc := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right h0
    simp only [neg_zero] at hc
    rw [map_conj_orderedProductChart, map_conj_orderedProductChart, chart_map_conj, chart_map_conj] at hc
    rw [SymPlGH.finAppend_zero_zero]
    exact hc
  have cV : MatrixPassNatural (successiveCablePassage ((d.exch p l).map χ) ((d.exch p l).map χ))
      ((d.exch p l).map χ) (coordinateCopy (C := FineProbeLabel S T p))ᴴ := by
    have k := matrixPassNatural_map_conj (d.F.exchange p l).copyLeft coordinateCopy_adj_map_conj
    rwa [successiveCablePassage_map_conj] at k
  exact X.palette.probeHalfBraid_of_currentHost (pCur := 0) (qCur := 0) (xCur := 0)
    (d.F.isometry p') (d.F.isometry p) (d.F.isometry l) (d.exch p' p) (d.exch p' l) ((d.exch p l).map χ)
    (d.F.exchange p' p).iso (d.F.exchange p' p).coiso (d.F.exchange p' l).coiso
    (counitary_map_conj (d.F.exchange p l).coiso) (d.F.exchange p' p).copyLeft (d.F.exchange p' p).copyRight
    (d.F.exchange p' l).copyLeft cV (d.F.exchange p' p).units (fun _ => 1)
    (fun h => by have := congrFun h (Classical.arbitrary _); simp at this)
    pointU pointV (d.F.exchange p' p).mem_currentCodeMapBank (d.F.exchange p' l).mem_currentCodeMapBank nativeV
    (d.F.copy p') (d.F.copy p) (d.F.wire p') (d.F.wire p) (d.F.wire l)
    X.mirror X.edge X.left X.right X.conj X.keep (X.finite _)

end SymPlGH.Evaluation.Odd.Fine.FineCodeData
