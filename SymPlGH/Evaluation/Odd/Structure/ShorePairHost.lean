module

public import SymPlGH.Evaluation.Odd.Structure.ShoreHostDef
public import SymPlGH.Evaluation.Odd.Structure.SHostBraid
public import SymPlGH.Evaluation.Odd.Fine.PairCableProjection
public import SymPlGH.Evaluation.Odd.Chains.CornerCutComm
public import SymPlGH.Evaluation.Odd.Fine.LiftCodeCable
public import SymPlGH.Evaluation.Odd.Fine.JointCableProjection
public import SymPlGH.Evaluation.Odd.Structure.OuterFine

@[expose] public section

attribute [local simp] Function.swap

/-!
# `P_DD` passes the S-host of the left shore (Lemma 15.16)

Lemma 15.16 (`P_B` passes the S-host and the seed cables (it fixes the tensor of the units, which the host and
the old passages pass literally, and Lemma 13.3 applies)), with the S-host `c^S = (I ⊗ S)(R_L ⊗ I)` of `D_L` through
`Z_R = D_L ⊗ A_R`.

At the matrices `M : ShoreMatrices` of the left shore and a `FineCodeData` `d` at the fine palette of `M`
with the right chart of `M`:

* `Fine.pairCable_fourCycle_comm_of_core`: Lemma 13.3 for the cable of the four-cycle `S` over the pair, `S`
  placed by `exists_fourCycleExchange`; `SupportFinePalette.pairCable_fourCycle_comm`: the same at a fine palette
  (the mirror shore reads it at the transposed palette);
* `ShoreSide.shoreProbe_hostComm₂`: over any side, a carrier map of `D ⊗ D` commuting with the cables of the
  self-passage `r` through `D` and of the passage `sm` through `A` passes the S-host of the descended probe
  (`HostComm₂` of its cut); `ShoreMatrices.shoreProbe_hostComm₂`: the left shore, with `R_L` and `S`;
* `ShoreMatrices.totalZeroPair_cableRL`, `totalZeroPair_cableS`: `P_DD` commutes with both cables (Lemma 13.3);
* `ShoreMatrices.shoreProbe_hostComm₂_totalZeroPair`: so the cut of `P_DD` passes the S-host, for every
  proof that `P_DD` is a carrier map of `D_L ⊗ D_L`;
* `ShoreMatrices.totalZeroPair_outerHom`: `P_DD` is a carrier map of `D_L ⊗ D_L` for the outer code family
  (the right outer code passes literally; the left one by Lemma 13.3, `Fine.jointCable_comm`);
  `shoreProbe_hostComm₂_totalZeroPair'`: `P_DD` is natural at the left shore.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

section FourCycleCable

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "Hm" => (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)

/-- **The cable of the four-cycle `S` over the pair `D_L D_L`** (Lemma 13.3), for the class chart of a
matrix equal to the core: an actual orthogonal projection of the pair fixing the tensor of the units
commutes with the cable of `S` through `A_R`. -/
theorem pairCable_fourCycle_comm_of_core {H : Matrix (Fin q) (Fin q) ℂ} (hcore : Hm = H)
    {C : MaskedHadamardClassNumbering H S} [Nonempty S] (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard)
    (mk : ∀ C' : MaskedHadamardClassNumbering Hm S, MaskedDoubleHadamardForm C' →
      Nonempty (PlacedFineClassProjection R C'))
    (M : MarkedMirrorPlacement R) (positive : 0 < q)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    (Q : Matrix (S × S) (S × S) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Q ∈ R.currentCodeMapBank (Fin.append ls ls) (Fin.append ls ls) 0 0
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))))
    (wireA : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls 0 0
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append ls ls) (Fin.append ls ls))).Finite) :
    pairCableMat (fourCycleS C F hadamard) * (Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q) * pairCableMat (fourCycleS C F hadamard) := by
  subst hcore
  obtain ⟨QL⟩ := mk C F
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have wire := R.paid_neutralRightBankIdentity M positive power hadamard
  obtain ⟨Fs, hFs⟩ := exists_fourCycleExchange QL F hadamard M power edge wire
  have jIso : (L * C.fineInclusion)ᴴ * (L * C.fineInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, C.fineInclusion_isometry]
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  rw [← hFs]
  exact pairCableMat_comm_of_projection Fs jIso kIso wireA wire Q herm idem fix actual M cj keep edge left right
    finite

/-- **The cable of the four-cycle `S` over the pair `D_L D_L`** (Lemma 13.3) at the fine palette of a support pair: an
actual orthogonal projection of the pair fixing the tensor of the units commutes with the cable of `S` through
`A_R`. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.pairCable_fourCycle_comm {H : Matrix (Fin q) (Fin q) ℂ}
    {T : Finset (Fin q)} (X : SupportFinePalette H S T) (C : MaskedHadamardClassNumbering H S) [Nonempty S]
    (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (Q : Matrix (S × S) (S × S) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ (fun _ => 1) = fun _ => 1)
    (actual : Q ∈ X.palette.currentCodeMapBank (Fin.append ls ls) (Fin.append ls ls) 0 0
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))))
    (wireA : (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank ls ls 0 0
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))) :
    pairCableMat (fourCycleS C F hadamard) * (Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q) * pairCableMat (fourCycleS C F hadamard) := by
  obtain ⟨Gr⟩ := nonempty_placedMaskedReturn (R := X.palette) X.common X.periodic X.maskR X.placedMaskR S
    X.readMaskR
  exact pairCable_fourCycle_comm_of_core X.core F hadamard
    (fun C' F' => Gr.nonempty_fineClassProjection C' F' X.hadamard X.mirror X.edge X.left X.right)
    X.mirror (Classical.arbitrary S).1.pos X.power X.edge X.left X.right X.conj X.keep Q herm idem fix actual wireA
    (X.finite _)

end FourCycleCable

end SymPlGH.Evaluation.Odd.Fine


namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q)
  (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- **A carrier map of the pair `D D` of a side commuting with the cables of its self-passage `r` through `D` and of
its passage `sm` through the host factor `A` passes the S-host of the descended probe** (Lemma 15.16): its cut on the
two letters of `p calA` commutes with the corner passage cabled over the pair. -/
theorem shoreProbe_hostComm₂ (hi : O.sort i = e σ.s) {A : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ}
    (hA : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) A)
    (hmatR : pairCableMat σ.r * (A ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) = ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ A) * pairCableMat σ.r)
    (hmatS : pairCableMat σ.sm * (A ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) * pairCableMat σ.sm) :
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).HostComm₂
      (pairCut O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
        (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
          (σ.pos_idem O hV i) (σ.pos_star O hV i)) hA) := by
  have hc := mateCable_comm_of_passCable (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA))
    (pairMap_shostCable₂ (hV := hV) (hp := hp) σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA) hA hmatR hmatS)
  have hπ := tensor_unitLeft_comm (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA
    (pairMap O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD) hA)
  rw [← (σ.shoreHost O hV hp i pD pA pW pWv hi).krange] at hπ
  exact (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.hostComm₂_cut (σ.shoreEnd_laws O hV hp i pW hi)
    (σ.shoreEnd_snake O hV hp i pW) _ _ _ _ hc hπ

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

/-- **A carrier map of the pair `D_L D_L` commuting with the cables of `R_L` through `D_L` and of the
four-cycle `S` through `A_R` passes the S-host of the descended probe**: the left shore. -/
theorem shoreProbe_hostComm₂ (hi : O.sort i = true)
    {A : Matrix (pair.rightSupport × pair.rightSupport) (pair.rightSupport × pair.rightSupport) ℂ}
    (hA : Carrier.Hom (M.DL.tensor M.DL) (M.DL.tensor M.DL) A)
    (hmatR : pairCableMat (M.family.exchange false false).exchange *
        (A ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ A) *
        pairCableMat (M.family.exchange false false).exchange)
    (hmatS : pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard) *
        (A ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) * pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard)) :
    (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).HostComm₂
      (pairCut O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
        (BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.DL hV hp pDL).letter
          (M.pos_idem O hV i) (M.pos_star O hV i)) hA) :=
  M.leftSide.shoreProbe_hostComm₂ O hV hp i pDL pAR pL1 pLv hi hA hmatR hmatS

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)

/-- **`P_DD` passes the cable of `R_L` over the pair** (Lemma 13.3): the pair `D_L D_L` passing `D_L` by the
self-passage of the fine family of the S-host. -/
theorem totalZeroPair_cableRL :
    pairCableMat (M.family.exchange false false).exchange *
        (d.totalZeroPair false ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ d.totalZeroPair false) *
        pairCableMat (M.family.exchange false false).exchange := by
  have act := d.totalZeroPair_actual false
  have hshore : d.F.shore false = M.family.shore false := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart false = M.family.chart false := by
    rw [d.chartL, M.family_chart]
  rw [hshore, hchart] at act
  exact pairCableMat_comm_of_projection (M.family.exchange false false) (M.family.isometry false)
    (M.family.isometry false) (M.family.wire false) (M.family.wire false) (d.totalZeroPair false)
    (d.totalZeroPair_hermitian false) (d.totalZeroPair_idem false) (d.totalZeroPair_fix false) act
    M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right (M.X.finite _)

/-- **`P_DD` passes the cable of the four-cycle `S` over the pair** (Lemma 13.3): the pair `D_L D_L` passing
`A_R`. -/
theorem totalZeroPair_cableS :
    pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard) *
        (d.totalZeroPair false ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ d.totalZeroPair false) *
        pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard) := by
  have act := d.totalZeroPair_actual false
  have wireA := d.F.wire false
  have hshore : d.F.shore false = false := congrFun d.shore false
  rw [hshore, d.chartL] at act
  rw [hshore, d.chartL] at wireA
  exact M.X.pairCable_fourCycle_comm charts.right charts.rightForm M.hadamard (d.totalZeroPair false)
    (d.totalZeroPair_hermitian false) (d.totalZeroPair_idem false) (d.totalZeroPair_fix false) act wireA

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)

/-- **`P_DD` is a carrier map of `D_L ⊗ D_L` for the outer code family** (Lemma 15.16, by Lemma 13.3): the right outer
code passes `D_L`
literally, and `P_DD` commutes with the left outer code cabled over the pair by Lemma 13.3 (Lemma 15.16). -/
theorem totalZeroPair_outerHom :
    Carrier.Hom (M.DL.tensor M.DL) (M.DL.tensor M.DL) (d.totalZeroPair false) := by
  intro s a b
  cases s
  · have hU : M.DL.pass false = restrictProbePassage ((hadamardClassIncidence : Matrix
        (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport) pair.rightSupport ℂ).submatrix
        charts.right.row (Equiv.refl _)) charts.left.neutralPassage := by
      rw [M.DL_false, mul_zero]
      exact congrArg (fun N => restrictProbePassage _ N) (charts.left.carrierPowerPassage_zero_eq_neutral')
    have hostFix := block_fix_of_rowUnit _ (M.DL.unitary false).2 (M.DL_rowUnit false)
    rw [hU] at hostFix
    have act := d.totalZeroPair_actual false
    have wire := d.F.wire false
    have hshore : d.F.shore false = false := congrFun d.shore false
    rw [hshore, d.chartL] at act
    rw [hshore, d.chartL] at wire
    have h := jointCable_comm M.X charts.right charts.rightForm charts.left charts.leftForm (d.totalZeroPair false)
      (d.totalZeroPair_hermitian false) (d.totalZeroPair_idem false) (d.totalZeroPair_fix false) act wire hostFix
    have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
    have hb := cable_blocks_of_joint _ _ h a b
    change passageBlock (successiveCarrierPassage (M.DL.pass false) (M.DL.pass false)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DL.pass false) (M.DL.pass false)) a b
    rw [hU]
    exact hb
  · have e : passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b =
        if a = b then 1 else 0 := by
      rw [M.DL_true]
      exact literalCable_block a b
    change passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b
    rw [e]
    split_ifs <;> simp

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
