module

public import SymPlGH.Paper.OddMomentShapesSupply
public import SymPlGH.Paper.OddMomentSharp.E.NormalForm
public import SymPlGH.Paper.OddMomentSharp.E.Assembly

/-!
# The listed data at a normal form and the detector data, with the representatives

`point_skelSupply_of` and `ordinaryOdd_detectorSupply_paperPrm` with the bound of the representatives: the literal
table has at most `NL` leaves, each on a string of at most `2^NL · 5` letters, and at the integers of Theorem 43.9
`NL = n_rep` (`paperD c`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Replica
open SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Assembly SymPlGH.Decision.Branch
open SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open PlanarHom SymPlGH SymPlGH.GHStatement
open SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Arithmetic (mixedExp)
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section NormalForm

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.GHStatement
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

set_option hygiene false in
/-- The digits of the mixed replica at the code. -/
local notation "Rd" => ordDigitsAt pf c Lf hdiag scale hroot

set_option hygiene false in
/-- The mixed replica lift. -/
local notation "Lr" => Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)

set_option hygiene false in
/-- The lift of the sheet. -/
local notation "Lf₀" => ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀

set_option hygiene false in
/-- The tuple classes of the mixed replica. -/
local notation "Ec" => tupleClassEquiv (d := ordDegAt pf c) (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hL₁ hr hc' hL₂
  (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) (Lf.replicaMatDigits (ordDigitsAt pf c Lf hdiag scale hroot))

set_option hygiene false in
/-- The encoding of `X` in `A A`. -/
local notation "Jc" => oddEncJ (triangleDataOfLift (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot))
    (Lf.replicaMat_core_diag (ordDigitsAt pf c Lf hdiag scale hroot) hdiag))
  (probeRefPhi (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) r₀)
  (tupleClassEquiv (d := ordDegAt pf c) (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hL₁ hr hc' hL₂
    (Lf.replicaMat (ordDigitsAt pf c Lf hdiag scale hroot)) (Lf.replicaMatDigits (ordDigitsAt pf c Lf hdiag scale hroot)))
  (repGauge (ordinaryLiftSmul Lf μ⁻¹ (inv_ne_zero hμ) hD₀) hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)

/-- **The listed data of the ordinary branch at a normal form, at the one-dimensional frame** (Theorem 43.9,
Steps 1 to 3): at a code of the branch denoting a sheet at FRT, described by the numbers `L`, and a normal form of the
sheet presented over a number field `K` (a matrix `M` whose entries are `μ ≠ 0` times the entries of the sheet, with a
lift `Lf` of scale one and core diagonal one, `M` at FRT, its entries `l`-th roots of unity), the mixed replica with the
digits `ordDigits c Lf _ _ _` has, for some linear physical rule and the reference odd residue of nonzero moment, the
listed data of the ordinary rows at the frame with no frame letters, within integers `prm` that bound the generators
on the representatives (at most `NL ≥ 3 ^ (dim K (q²)²)`, of length at most `2 ^ NL · 5`), the declared slots, the
leaves and the extension (`pointSkelSupply_of_table`, with the table `exists_ordLitTable_sharp`). -/
theorem point_skelSupply_ofQAt {q : ℕ} {P : Presentation q} {c : SheetCode} {L : List ℝ}
    (hb : branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hF : (EdgeProblem.ordinary P).FRT) (hL₁ : List.Forall₂ Describes c.vars L)
    (hL₂ : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L) (c.entry x y))
    {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (M : Matrix (Fin q) (Fin q) K) (μ : ℂ) (hμ : μ ≠ 0)
    (hM : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
    (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : OrdinaryFRT M) (hroot : ∀ x y, ι (M x y) ^ ordLAt pf c = 1) {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ}
    (hNL : 3 ^ (Module.finrank ℚ K * (qOfAt pf c ^ 2) ^ 2) ≤ NL)
    (hLT : ∀ r₀, leafLitLTAt pf c (tyNorm (.list (.list Prog.numT)) (ordJLitAt pf c r₀)) NL 5 ≤ LT)
    (hgen : ∀ {Lv : List ℝ} (T : OrdLitTableAt pf c Lv), (∀ b < T.nl, T.len b ≤ 2 ^ NL * 5) → ∀ {κ : Type} (iA : κ)
      (X Y : Word (Bool ⊕ κ)), (∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
        (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
          (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : ∀ (J : FM) {nl : ℕ}, nl ≤ NL → (ordDeclAt pf c L J).length + ((oRowsAt pf c nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ {J : FM}, Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J → ∀ h ∈ ordDeclAt pf c L J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ n ≤ 2 ^ NL * 5, n ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2) :
    ∃ (x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt Rd)).k)
      (Dr : PhysicalRule (replicaKin Lf hdiag scale frt Rd) _ x₀)
      (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ),
      PointSkelSupplyQ Lf hdiag scale frt Rd Dr hlin r₀ c₀ sps bnd prm c L (LeafBound NL (2 ^ NL * 5)) := by
  obtain ⟨x₀, Dr, hlin⟩ := (copyCoordinates (replicaKin Lf hdiag scale frt Rd)).exists_linearPhysicalRule
  have hD₀ : ∀ x y, P.field.complexEmbedding (P.interaction.table x y) = μ⁻¹ * ι (M x y) := fun x y => by
    rw [hM, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  obtain ⟨a₀, n₀, hn₀, ha₀⟩ := ordinaryOdd_exists_oddMoment hd hb Lf₀
  have hph : ∀ x, Lf.rowPhase x ^ (Rd).N = 1 := rowPhase_pow_two_mul Lf hdiag scale hroot
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := replica_exists_refResidue Lf Rd hph ⟨a₀, n₀, hn₀, ha₀⟩
  have hr : c.rows = q := hd.2.1
  have hc' : c.cols = q := hd.2.2.1
  have hdiag₀ : ∀ a, (Lf₀).core a a = 1 := hdiag
  have hn : nCls c = Lf.order := nCls_eq_order Lf₀ hL₁ hr hc' hL₂
  have : NeZero (nCls c) := ⟨by rw [hn]; exact Lf.order_pos.ne'⟩
  have hk : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by rw [card_rep]; rfl
  have hLro : (Lr).order = qOfAt pf c := by
    show Lf.order ^ ordDegAt pf c = nCls c ^ ordDegAt pf c
    rw [hn]
  obtain ⟨e, hE, hE'⟩ : ∃ e : Fin ((scalarAlphabet (Lr).order).dim ()) ≃ Fin (qOfAt pf c),
      (∀ y, (e (Ec y) : ℕ) = ColNum.num y) ∧
      ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => ((Ec).symm x t : ℕ)) :=
    exists_classNum hk Ec hcard
  obtain ⟨pv, cup, hpvl, hcupl, hpvm, hcupm, hpv, hcup⟩ := ordLine_frame_paletteAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr
    (Lf.replicaMat_core_diag Rd hdiag) (Lf.replicaMat_scale Rd scale) (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd) hr₀ hrh₀
    hW₀ e hE ((Rd).frt frt)
  have hpal := good_ordPalAt pf Lf₀ hL₁ hr hc' hL₂
  obtain ⟨s, hs, hJs, hJg⟩ := oddEncJ_ordJLitAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd)
    (Lf.replicaMat_core_diag Rd hdiag) hr₀ hW₀
  have hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jc := hcard ▸ boxed_oddEncJ _ _ _ _
  have hJi : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) Jc) Jc = fid (qOfAt pf c) :=
    hcard ▸ oddEncJ_iso _ _ _ _ (probeRefPhi_norm Lr hW₀) fun y =>
      (congrArg (· * repGauge Lf₀ hr (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) y) (repGauge_star Lf₀ hr _ y)).trans
        (inv_mul_cancel₀ (repGauge_ne_zero Lf₀ hr _ y))
  obtain ⟨T, hTJ, hTnl, hTlen, hTlit, hTleaf, hTrow⟩ := OrdLine.exists_ordLitTable_sharpAt pf Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) c L Jc (palLeafWordAt pf c) pv cup e hJb hJi hs hJs hJg hpal hpv hcup
    hpvl hcupl (fun k hk => wlen_palLeafWordAt pf c hk) (w := 5) (by norm_num)
    (fun k hk => OrdLine.wlen_palLeafWord_le_fiveAt pf c hk) (D := NL) (by rw [hLro]; exact hNL)
  have hrowE := fun ρ (hρ : ρ ∈ oRowsAt pf c T.nl) => exists_rowMatAt pf Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) e r₀ (probeRefNorm Lr r₀) hpv hcup hpvl hcupl hpvm hcupm
    (fun k hk => wlen_palLeafWordAt pf c hk) T hTJ hTleaf hTrow hρ
  have hcupE := exists_cupMatAt pf Lf₀ hL₁ hr hc' hL₂ hdiag₀ Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) (msDigits q (ordDegAt pf c)) (Lf.replicaMatDigits Rd)
    (Lf.replicaMat_rowClass Rd) (Lf.replicaMat_rowPhase Rd) (Lf.replicaMat_core Rd) (r₀ := r₀) e hE
  obtain ⟨Mp, hMpn, hMpm, hMpe⟩ := exists_projMatAt pf Lf₀ hL₁ hr hc' hL₂ Lr (Lf.replicaMat_core_diag Rd hdiag)
    (Lf.replicaMat_scale Rd scale) ((Rd).frt frt) (Lf.replicaMatDigits Rd) hr₀ hrh₀ hW₀ e hE
  have hMpe' : matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
      fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J) := by
    rw [hMpe, hTJ]
  have hroot' : ∀ x y, (μ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1 := fun x y =>
    hM x y ▸ hroot x y
  have hMr : ∀ X Y, ι (replicaMatrix (Rd).d (Rd).lam M X Y) =
      ∏ t, (μ * P.field.complexEmbedding (P.interaction.table (msDigits q (ordDegAt pf c) X t)
        (msDigits q (ordDegAt pf c) Y t))) ^ ordExpAt pf c t := fun X Y => by
    rw [map_replicaMatrix]
    exact Finset.prod_congr rfl fun t _ => by rw [hM]; rfl
  have hπr := tupleClassEquiv_symm_rowClass (d := ordDegAt pf c) Lf₀ hL₁ hr hc' hL₂ Lr (msDigits q (ordDegAt pf c))
    (Lf.replicaMatDigits Rd) (Lf.replicaMat_rowClass Rd)
  have hnl : T.nl ≤ NL := hTnl.trans (by rw [hLro]; exact hNL)
  exact ⟨x₀, Dr, hlin, r₀, probeRefNorm Lr r₀, pointSkelSupply_of_tableQAt pf Lf hdiag scale frt Rd Dr hlin r₀
    (probeRefNorm Lr r₀) hsps T e hpvm hcupm hpv hcup hTleaf hrowE hcupE ⟨Mp, hMpn, hMpm, hMpe'⟩ hnl
    (fun b hb => (hTlit b hb).trans (hLT r₀)) (fun iA => hgen T hTlen iA) (hcnt T.J hnl) (hW T.J_boxed)
    (fun b hb => hlen _ (hTlen b hb)) h2 hext hpal P hS hF hd hr₀ hrh₀
    (probeRefNorm_ne_zero Lr hW₀) hW₀ hμ hroot' (msDigits q (ordDegAt pf c)) (Ec).symm hMr
    (π₀ := fun x => ⟨clsN c x, (clsN_spec (Lf₀).toPeriodicLift hL₁ hr hc' hL₂ x).1⟩) (fun _ => rfl)
    (clsN_surjective Lf₀ hL₁ hr hc' hL₂) hπr hE' hTlen⟩

end NormalForm

section DetectorQ

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum SymPlGH.Assembly
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Paper.OddMomentBounds
open SymPlGH.GHStatement

/-- **The detector data of the ordinary branch at the integers of Theorem 43.9**, at the computed period: at every
code of the branch denoting a sheet at FRT, `DetectorSupplyC` at `paperPrm c` with the index bound of the counted pair
theorem. The sheet has a normal lift whose entries are `T`-th roots of unity, `T = ordL c`; read over the cyclotomic
field `ℚ(ζ_T)`, of degree `φ(T)`, its mixed replica of order `qOf c` has the listed data at the one-dimensional frame
(`point_skelSupply_of`), within the integers of the theorem. -/
theorem ordinaryOdd_detectorSupply_paperPrmQAt {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    DetectorSupplyCQ.{1, 0} sps .ordinaryOdd (pairBndAtIdx paperIdx) (paperPrmAt pf c) c L
      (LeafBound (paperDAt pf c) (2 ^ paperDAt pf c * 5)) := by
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
    obtain ⟨x₀, Dr, hlin, r₀, c₀, hsk⟩ := point_skelSupply_ofQAt pf hb hd hS hF hL.1 hL.2 ι M _ hμ hMs Lf' hdiag scale
      frt' hroot' hsps (prm := paperPrmAt pf c) (bnd := pairBndAtIdx paperIdx) hNL (leafLitLT_le_paperLeafLTAt pf c)
      (fun T hT' => fun {κ} iA X Y h => gen_le_preLen_ofAt pf (κ := κ) (iA := iA) (fun b hb => (hT' b hb).trans_eq (repLen_eq_powAt pf c)) h)
      (fun J _ hnl => paperDecl_gens_le_cntAt pf c L J hnl) (fun hJ => paperDecl_withinAt pf c L hJ)
      (fun n hn => leaf_le_preLenAt pf c (hn.trans_eq (repLen_eq_powAt pf c))) (two_le_paperDGAt pf c) (paperExtBound_leAt pf c)
    have hord : (Lf'.replicaMat (ordDigitsAt pf c Lf' hdiag scale hroot')).order = qOfAt pf c :=
      replica_order_eq_qOfAt pf hd hμ hMs Lf' (ordDigitsAt pf c Lf' hdiag scale hroot') rfl
    have hq : 1 ≤ qOfAt pf c := hord ▸ Nat.one_le_iff_ne_zero.2 (Lf'.replicaMat _).order_pos.ne'
    obtain ⟨h1, hp, hk, -⟩ := paperPrm_fieldsAt pf c
    exact pointInput_supplyQ Lf' hdiag scale frt' _ Dr hlin r₀ c₀ (paperPrmAt pf c) h1.ge hk.ge (hk.trans_le (hq.trans hp.ge))
      (hord.trans hp.symm).le hsk

end DetectorQ

end SymPlGH.Paper.OddMomentSharp
