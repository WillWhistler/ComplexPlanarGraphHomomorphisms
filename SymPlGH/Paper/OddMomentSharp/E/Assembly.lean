module

public import SymPlGH.Paper.OddMomentSharp.E.NormalForm
public import SymPlGH.Paper.OddMomentSharp.E.Ints
public import SymPlGH.Paper.OddMomentSharp.E.Remainders
public import SymPlGH.Paper.OddMomentSharp.A.PowerRealization

/-!
# Theorem 43.9 at the computed period: the assembly

At the period `T = ordL c` computed from the code and the order `m = qOf c` of the power at it, the branch of a
nonzero moment at an odd degree is complete at the size of the shapes of the counted pair theorem
(`pairShapeDataPaper_paperIdx`) at the integers of Theorem 43.9 (`paperPrm`): one generator, the colour wire, of
dimension `m`, no numbering, the prescribed length `l_pre`, and the budgets of the representatives.

* **The normal form over the cyclotomic field** (`exists_cyclotomicNormalForm`): a normal lift of the sheet, read in
  the field of the `T`-th roots of unity, of degree `φ(T)`.
* **The order of the mixed replica is `qOf c`** (`replica_order_eq_qOf`).
* **The detector data** (`ordinaryOdd_detectorSupply_paperPrm`) and **the completeness**
  (`ordinaryOdd_branchCompleteB_paperPrm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum SymPlGH.Assembly
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Paper.OddMomentBounds
open SymPlGH.GHStatement

/-- **The order of the mixed replica of a normal lift is `qOf c`**: `nCls c ^ ordDeg c`, for a lift of a nonzero
multiple of the sheet. -/
theorem replica_order_eq_qOfAt {c : SheetCode} {q : ℕ} {P : Presentation q} (hd : Denotes c (.ordinary P))
    {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} {μ : ℂ} (hμ : μ ≠ 0)
    (hM : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
    (Lf : OrdinaryLift fun x y => ι (M x y)) (R : Lf.ReplicaDigits) (hR : R.d = ordDegAt pf c) :
    (Lf.replicaMat R).order = qOfAt pf c := by
  obtain ⟨-, hr, hc, L', hL, he⟩ := hd
  let Lf' := ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ)
    (D' := fun x y => P.field.complexEmbedding (P.interaction.table x y)) (fun x y => by
      rw [hM, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul])
  have hn : nCls c = Lf'.order := nCls_eq_order Lf' hL hr hc he
  calc (Lf.replicaMat R).order = Lf.order ^ R.d := rfl
    _ = nCls c ^ ordDegAt pf c := by rw [hn, hR]; rfl
    _ = qOfAt pf c := rfl

/-- `replica_order_eq_qOfAt` at the period of the procedure. -/
theorem replica_order_eq_qOf {c : SheetCode} {q : ℕ} {P : Presentation q} (hd : Denotes c (.ordinary P))
    {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} {μ : ℂ} (hμ : μ ≠ 0)
    (hM : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
    (Lf : OrdinaryLift fun x y => ι (M x y)) (R : Lf.ReplicaDigits) (hR : R.d = ordDeg c) :
    (Lf.replicaMat R).order = qOf c :=
  replica_order_eq_qOfAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (q := q) (P := P) (hd := hd) (K := K) (ι := ι) (M := M) (μ := μ) (hμ := hμ) (hM := hM) (Lf := Lf) (R := R) (hR := hR)

/-- The degree of the field of the `T`-th roots of unity is `φ(T)`. -/
theorem finrank_cyclotomicField {T : ℕ} (hT : 0 < T) :
    Module.finrank ℚ (CyclotomicField T ℚ) = Nat.totient T := by
  have : NeZero T := ⟨hT.ne'⟩
  have : NeZero ((T : ℕ) : ℚ) := ⟨by exact_mod_cast hT.ne'⟩
  let _ : Algebra ℚ (CyclotomicField T ℚ) := CyclotomicField.algebra T ℚ
  have h := IsCyclotomicExtension.finrank (CyclotomicField T ℚ) (Polynomial.cyclotomic.irreducible_rat hT)
  convert h
  exact Subsingleton.elim _ _

/-- **The detector data of the ordinary branch at the integers of Theorem 43.9**, at the computed period: at every
code of the branch denoting a sheet at FRT, `DetectorSupplyC` at `paperPrm c` with the index bound of the counted pair
theorem. The sheet has a normal lift whose entries are `T`-th roots of unity, `T = ordL c`; read over the cyclotomic
field `ℚ(ζ_T)`, of degree `φ(T)`, its mixed replica of order `qOf c` has the listed data at the one-dimensional frame
(`point_skelSupply_of`), within the integers of the theorem. -/
theorem ordinaryOdd_detectorSupply_paperPrmAt {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd (pairBndAtIdx paperIdx) (paperPrmAt pf c) c L := by
  cases S with
  | sorted F B => exact absurd (hd.1.symm.trans (ordinary_of_branchOf hb)) (by simp [EdgeProblem.isOrdinary])
  | ordinary P =>
    obtain ⟨s, hs, Lf, hdiag, scale, hroot⟩ := exists_codeNormalLiftAt pf P hS hd
    have frt : OrdinaryFRT (s • Matrix.of P.interaction.table) := ordinaryFRT_smul _ hs hF
    have hT : 0 < ordLAt pf c := lt_trans Nat.zero_lt_one (ordL_one_ltAt pf c)
    obtain ⟨ι, M, hM⟩ := exists_cyclotomicPresentation hT _ hroot
    have hμ : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr hs
    have hMs : ∀ x y, ι (M x y) =
        P.field.complexEmbedding s * P.field.complexEmbedding (P.interaction.table x y) :=
      fun x y => by rw [hM, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul]
    have hmap : M.map ι = (s • Matrix.of P.interaction.table).map P.field.complexEmbedding :=
      Matrix.ext fun x y => hM x y
    have frt' : OrdinaryFRT M :=
      (ordinaryFRT_map_iff M ι).mp (hmap ▸ (ordinaryFRT_map_iff _ P.field.complexEmbedding).mpr frt)
    have hroot' : ∀ x y, ι (M x y) ^ ordLAt pf c = 1 := fun x y => by rw [hM]; exact hroot x y
    let Lf' : OrdinaryLift fun x y => ι (M x y) := ordinaryLiftCongr Lf hM
    have hNL : 3 ^ (Module.finrank ℚ (CyclotomicField (ordLAt pf c) ℚ) * (qOfAt pf c ^ 2) ^ 2) ≤ paperDAt pf c := by
      rw [finrank_cyclotomicField hT, paperD_eqAt]
    obtain ⟨x₀, Dr, hlin, r₀, c₀, hsk⟩ := point_skelSupply_ofAt pf hb hd hS hF hL.1 hL.2 ι M _ hμ hMs Lf' hdiag scale
      frt' hroot' hsps (prm := paperPrmAt pf c) (bnd := pairBndAtIdx paperIdx) hNL (leafLitLT_le_paperLeafLTAt pf c)
      (fun T hT' => fun {κ} iA X Y h => gen_le_preLen_ofAt pf (κ := κ) (iA := iA) (fun b hb => (hT' b hb).trans_eq (repLen_eq_powAt pf c)) h)
      (fun J _ hnl => paperDecl_gens_le_cntAt pf c L J hnl) (fun hJ => paperDecl_withinAt pf c L hJ)
      (fun n hn => leaf_le_preLenAt pf c (hn.trans_eq (repLen_eq_powAt pf c))) (two_le_paperDGAt pf c) (paperExtBound_leAt pf c)
    have hord : (Lf'.replicaMat (ordDigitsAt pf c Lf' hdiag scale hroot')).order = qOfAt pf c :=
      replica_order_eq_qOfAt pf hd hμ hMs Lf' (ordDigitsAt pf c Lf' hdiag scale hroot') rfl
    have hq : 1 ≤ qOfAt pf c := hord ▸ Nat.one_le_iff_ne_zero.2 (Lf'.replicaMat _).order_pos.ne'
    obtain ⟨h1, hp, hk, -⟩ := paperPrm_fieldsAt pf c
    exact pointInput_supply Lf' hdiag scale frt' _ Dr hlin r₀ c₀ (paperPrmAt pf c) h1.ge hk.ge (hk.trans_le (hq.trans hp.ge))
      (hord.trans hp.symm).le hsk

/-- `ordinaryOdd_detectorSupply_paperPrmAt` at the period of the procedure. -/
theorem ordinaryOdd_detectorSupply_paperPrm {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable))
    (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd (pairBndAtIdx paperIdx) (paperPrm c) c L :=
  ordinaryOdd_detectorSupply_paperPrmAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (sps := sps) (hsps := hsps) (c := c) (S := S) (L := L) (hb := hb) (hd := hd) (hS := hS) (hF := hF) (hL := hL)

/-- **Bounded completeness of the branch of a nonzero moment at an odd degree at the integers of Theorem 43.9**, at
the computed period `T = ordL c` and the order `m = qOf c`: some valid shape of size at most
`pairNormAtIdx paperIdx (paperPrm c)` has, completed, a true sentence. -/
theorem ordinaryOdd_branchCompleteB_paperPrmAt {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (fun c => pairNormAtIdx paperIdx (paperPrmAt pf c))
      (pairNormAtIdx_paperPrm_computableAt pf)) :
    BranchCompleteB spec .ordinaryOdd :=
  detector_branchCompleteC .ordinaryOdd (pairNormAtIdx paperIdx) (pairBndAtIdx paperIdx) (paperPrmAt pf)
    (pairNormAtIdx_paperPrm_computableAt pf) he pairShapeDataPaper_paperIdx.toC
    (ordinaryOdd_detectorSupply_paperPrmAt pf hsps)

/-- `ordinaryOdd_branchCompleteB_paperPrmAt` at the period of the procedure. -/
theorem ordinaryOdd_branchCompleteB_paperPrm {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable))
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (fun c => pairNormAtIdx paperIdx (paperPrm c))
      pairNormAtIdx_paperPrm_computable) :
    BranchCompleteB spec .ordinaryOdd :=
  ordinaryOdd_branchCompleteB_paperPrmAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (sps := sps) (spec := spec) (hsps := hsps) (he := he)

end SymPlGH.Paper.OddMomentSharp
