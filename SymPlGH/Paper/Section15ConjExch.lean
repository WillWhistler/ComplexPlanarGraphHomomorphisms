module

public import SymPlGH.Paper.Section15ConjPassNatural
public import SymPlGH.Evaluation.Odd.Fine.FineExchange

/-!
# The conjugate exchange of two fine strands is a natural map of carriers

The conjugate `ū` of the exchange of two fine strands satisfies the Yang–Baxter relation with the exchanges of
the two strands through a third (Lemma 13.9, five wires: the three exchanges are realisable, the conjugate ones
by the conjugation rule with real charts, and the vector `𝟙` of the third strand is transparent); cabled over the
pair of the third strand and compressed to its code it commutes with the passages of the strands through the
codes, so it is a natural map of the tensor carriers of the fine code family ("how large `𝔉′` may be taken":
the application of Lemma 13.9 covers this wire).

* `probeHalfBraid_map_conj`: the half-braid relation is stable under conjugation;
* `FineCodeData.exchConj_braid`, `FineCodeData.exchConj_codeBraid`, **`FineCodeData.exchConj_hom`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace SymPlGH.Paper.Section15Steps

local notation "χ" => starRingEnd ℂ

/-- **The half-braid relation is stable under conjugation.** -/
theorem probeHalfBraid_map_conj {P Q X : Type} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq X]
    {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ} {S : Matrix (X × Q) (Q × X) ℂ}
    (h : ProbeHalfBraid C R S) : ProbeHalfBraid (C.map χ) (R.map χ) (S.map χ) := by
  intro p u q v
  have k := congrArg (fun A => A.map χ) (h p u q v)
  simp only [← SymPlGH.Evaluation.Odd.Fine.FineCodeData.sum_map_conj, smul_map_conj, Matrix.map_mul] at k
  exact k

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Fine.FineCodeData

open SymPlGH.Paper.Section15Steps

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  (d : FineCodeData X CR CL)

/-- **Lemma 13.9 for the conjugate exchange**: `ū_{t,u}` with the exchanges of `t` and `u` through `s`. -/
theorem exchConj_braid (t u s : Bool) :
    ProbeHalfBraid ((d.exch t u).map χ) (d.exch t s) (d.exch u s) := by
  have := d.nonempty t
  have := d.nonempty u
  have := d.nonempty s
  have units := probeExchangeUnits_map_conj (d.F.exchange t s).units
  have unitsV := probeExchangeUnits_map_conj (d.F.exchange u s).units
  have point : ∀ (c : Bool) (a : FineProbeLabel S T c), passageBlock ((d.exch c s).map χ) a a *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => 1 := fun c a => by
    have hu := (probeExchangeUnits_map_conj (d.F.exchange c s).units).second
    funext y
    have e := hu y a a
    simp only [ite_true] at e
    simpa [Matrix.mulVec, dotProduct, passageBlock] using e
  have native : ∀ c, (d.exch c s).map χ ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore c) (fun _ : Fin 1 => d.F.shore s))
      (Fin.append (fun _ : Fin 1 => d.F.shore s) (fun _ : Fin 1 => d.F.shore c))
      (Fin.append 0 0) (Fin.append 0 0) (orderedProductChart (d.F.chart c) (d.F.chart s))
      (orderedProductChart (d.F.chart s) (d.F.chart c)) := fun c => by
    have h0 := (d.F.exchange c s).mem_currentCodeMapBank
    rw [SymPlGH.finAppend_zero_zero] at h0
    have hc := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right h0
    simp only [neg_zero] at hc
    rw [map_conj_orderedProductChart, map_conj_orderedProductChart, chart_map_conj, chart_map_conj] at hc
    rw [SymPlGH.finAppend_zero_zero]
    exact hc
  have cU : ∀ c, MatrixPassNatural (successiveCablePassage ((d.exch c s).map χ) ((d.exch c s).map χ))
      ((d.exch c s).map χ) (coordinateCopy (C := FineProbeLabel S T c))ᴴ := fun c => by
    have k := matrixPassNatural_map_conj (d.F.exchange c s).copyLeft coordinateCopy_adj_map_conj
    rwa [successiveCablePassage_map_conj] at k
  have braid := X.palette.probeHalfBraid_of_currentHost (pCur := 0) (qCur := 0) (xCur := 0)
    (d.F.isometry t) (d.F.isometry u) (d.F.isometry s) (d.exch t u) ((d.exch t s).map χ) ((d.exch u s).map χ)
    (d.F.exchange t u).iso (d.F.exchange t u).coiso (counitary_map_conj (d.F.exchange t s).coiso)
    (counitary_map_conj (d.F.exchange u s).coiso) (d.F.exchange t u).copyLeft (d.F.exchange t u).copyRight
    (cU t) (cU u) (d.F.exchange t u).units (fun _ => 1)
    (fun h => by have := congrFun h (Classical.arbitrary _); simp at this)
    (point t) (point u) (d.F.exchange t u).mem_currentCodeMapBank (native t) (native u)
    (d.F.copy t) (d.F.copy u) (d.F.wire t) (d.F.wire u) (d.F.wire s)
    X.mirror X.edge X.left X.right X.conj X.keep (X.finite _)
  have k := probeHalfBraid_map_conj braid
  have e : ∀ c, ((d.exch c s).map χ).map χ = d.exch c s := fun c => by
    ext a b; simp
  rwa [e, e] at k

/-- **The conjugate exchange of two strands with a code**: the half-braid of `ū_{t,u}` with the passages of the
strands through the code of `s`. -/
theorem exchConj_codeBraid (t u s : Bool) :
    ProbeHalfBraid ((d.exch t u).map χ) (d.strandPass t s) (d.strandPass u s) :=
  ProbeHalfBraid.restrict (ProbeHalfBraid.successiveCarrier (d.exchConj_braid t u s) (d.exchConj_braid t u s))
    (d.B s) (d.B_isometry s) (d.strandPass_slide t s) (d.strandPass_slide u s)

/-- **The conjugate exchange of two fine strands is a natural map of carriers.** -/
theorem exchConj_hom (t u : Bool) :
    CodeFamily.Carrier.Hom ((d.strandCarrier t).tensor (d.strandCarrier u))
      ((d.strandCarrier u).tensor (d.strandCarrier t)) ((d.exch t u).map χ) := by
  intro s
  have nat := (probeHalfBraid_iff_cableNatural _ _ _).mp (d.exchConj_codeBraid t u s)
  unfold MatrixPassNatural at nat
  have adj := congrArg Matrix.conjTranspose nat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at adj
  have iso := unitary_map_conj (d.F.exchange t u).iso
  have coiso := counitary_map_conj (d.F.exchange t u).coiso
  set C := (d.exch t u).map χ
  have hA : ((d.strandCarrier u).tensor (d.strandCarrier t)).pass s =
      (successiveCablePassage (d.strandPass u s) (d.strandPass t s))ᴴ := by
    change successiveCarrierPassage (d.pass s u) (d.pass s t) = _
    rw [successiveCarrierPassage, pass, pass, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have hB : ((d.strandCarrier t).tensor (d.strandCarrier u)).pass s =
      (successiveCablePassage (d.strandPass t s) (d.strandPass u s))ᴴ := by
    change successiveCarrierPassage (d.pass s t) (d.pass s u) = _
    rw [successiveCarrierPassage, pass, pass, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  refine (matrixCarrierNaturality_iff_block _ _ C).mp ?_
  rw [hA, hB]
  set A := (successiveCablePassage (d.strandPass u s) (d.strandPass t s))ᴴ
  set B := (successiveCablePassage (d.strandPass t s) (d.strandPass u s))ᴴ
  have e1 : (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, coiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have e2 : ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  calc A * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C)
      = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * ((Cᴴ ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * A) *
          ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) := by
        rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
    _ = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * (B * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ Cᴴ)) *
          ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) := by
        rw [adj]
    _ = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * B := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Fine.FineCodeData
