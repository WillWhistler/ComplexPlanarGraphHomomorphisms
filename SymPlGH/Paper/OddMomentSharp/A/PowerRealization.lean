module

public import SymPlGH.Paper.OddMomentSharp.A.Realization
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder

/-!
# The ordinary branch at the synchronised power of period `T`, with a one-dimensional frame

Theorem 43.9, Step 1, at the code. At a sheet of the branch of a nonzero moment at an odd degree, some choice
with unit diagonal has the period `T = powPeriod c` (`exists_lift_powPeriod`). Dividing the sheet by the scale
of that choice gives a matrix of `T`-th roots of unity, presented over the cyclotomic field `ℚ(ζ_T)`
(`exists_cyclotomicPresentation`), with a lift of scale one and core diagonal one whose core entries are
`T`-th roots of unity. The synchronised power of Section 41 at `T` is the mixed replica at the digit
exponents `mixedExp T`, `mixedPrefix T + 1` digits (`powDigits`); its order is `powOrder c`
(`powDigits_order`, `powOrder_eq`).

The listed data of the branch are asked at the one-dimensional frame of this power (`PowerSkelSupply`). With
them the detector data of the bounded pair criterion hold at every code of the branch, at any integers
`prm c` with one generator, a reference dimension at least one and a bimodule dimension at least
`powOrder c` (`power_detectorSupply`), and the branch is complete at the size `pnorm ∘ prm` for every bounded
pair theorem `PairShapeDataC pnorm bnd` (`ordinaryOdd_completeC_power`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Assembly
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.GHStatement

/-- **The digits of the synchronised power of period `T`**: the mixed replica at the `mixedPrefix T + 1`
exponents `mixedExp T`, coprime to `T`, at a lift whose matrix and core have `T`-th roots of unity as
entries. -/
def powDigits (T : ℕ) (hT : 1 < T) {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
    (Lf : OrdinaryLift fun x y => ι (M x y)) (hroot : ∀ x y, ι (M x y) ^ T = 1)
    (hcore : ∀ a b, Lf.core a b ^ T = 1) : Lf.ReplicaDigits where
  d := mixedPrefix T + 1
  lam := mixedExp T
  N := T
  N_pos := by omega
  d_pos := Nat.succ_pos _
  coprime := mixedExp_coprime hT
  root := hroot
  core_root := hcore

/-- The order of the power is the order of the lift to the power of the number of digits. -/
theorem powDigits_order (T : ℕ) (hT : 1 < T) {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
    {M : Matrix (Fin q) (Fin q) K} (Lf : OrdinaryLift fun x y => ι (M x y)) (hroot : ∀ x y, ι (M x y) ^ T = 1)
    (hcore : ∀ a b, Lf.core a b ^ T = 1) :
    (Lf.replicaMat (powDigits T hT Lf hroot hcore)).order = Lf.order ^ (mixedPrefix T + 1) :=
  rfl

/-- **Roots of unity of order `T` are presented over `ℚ(ζ_T)`**: a matrix of `T`-th roots of unity is the
image of a matrix over the cyclotomic field under a field embedding. -/
theorem exists_cyclotomicPresentation {T : ℕ} (hT : 0 < T) {q : ℕ} (z : Fin q → Fin q → ℂ)
    (hz : ∀ x y, z x y ^ T = 1) :
    ∃ (ι : CyclotomicField T ℚ →+* ℂ) (M : Matrix (Fin q) (Fin q) (CyclotomicField T ℚ)),
      ∀ x y, ι (M x y) = z x y := by
  have : NeZero T := ⟨hT.ne'⟩
  let _ : Algebra ℚ (CyclotomicField T ℚ) := CyclotomicField.algebra T ℚ
  let ι : CyclotomicField T ℚ →+* ℂ := Classical.arbitrary _
  have hζ : IsPrimitiveRoot (ι (IsCyclotomicExtension.zeta T ℚ (CyclotomicField T ℚ))) T :=
    (IsCyclotomicExtension.zeta_spec T ℚ (CyclotomicField T ℚ)).map_of_injective ι.injective
  choose k _ hk using fun x y => hζ.eq_pow_of_pow_eq_one (hz x y)
  exact ⟨ι, fun x y => IsCyclotomicExtension.zeta T ℚ (CyclotomicField T ℚ) ^ k x y, fun x y => by
    rw [map_pow, hk]⟩

/-- **The listed data of the ordinary branch at the synchronised power of period `T`**: at every code of the
branch denoting a sheet at FRT, and every presentation of the sheet divided by a scale `μ ≠ 0` over `ℚ(ζ_T)`,
`T = powPeriod c`, with a lift of scale one and core diagonal one whose matrix and core have `T`-th roots of
unity as entries, the listed data of the branch at the one-dimensional frame of the power with the digits
`powDigits T`, within the integers `prm c`, for some linear physical rule and reference odd residue. -/
def PowerSkelSupply (sps : Branch → BranchSpec) (bnd : SkelInts → ℕ) (prm : SheetCode → PairInts) : Prop :=
  ∀ (c : SheetCode) {q : ℕ} (P : Presentation q) (L : List ℝ), branchOf c = .ordinaryOdd →
    Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → (EdgeProblem.ordinary P).FRT →
    Described c (.ordinary P) L →
    ∀ (hT : 1 < powPeriod c) (ι : CyclotomicField (powPeriod c) ℚ →+* ℂ)
      (M : Matrix (Fin q) (Fin q) (CyclotomicField (powPeriod c) ℚ)) (μ : ℂ) (_ : μ ≠ 0)
      (_ : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
      (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : OrdinaryFRT M) (hroot : ∀ x y, ι (M x y) ^ powPeriod c = 1)
      (hcore : ∀ a b, Lf.core a b ^ powPeriod c = 1),
      ∃ (x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt (powDigits _ hT Lf hroot hcore))).k)
        (Dr : PhysicalRule (replicaKin Lf hdiag scale frt (powDigits _ hT Lf hroot hcore)) _ x₀)
        (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ),
        PointSkelSupply Lf hdiag scale frt (powDigits _ hT Lf hroot hcore) Dr hlin r₀ c₀ sps bnd (prm c) c L

/-- **The detector data of the ordinary branch at the synchronised power, with a one-dimensional frame**
(Theorem 43.9, Step 1): at every code of the branch denoting a sheet at FRT, `DetectorSupplyC` holds at
integers `prm c` with one generator, reference dimension at least one and bimodule dimension at least
`powOrder c`, from the listed data at the power. -/
theorem power_detectorSupply {sps : Branch → BranchSpec} {bnd : SkelInts → ℕ} (prm : SheetCode → PairInts)
    (h1 : ∀ c, 1 ≤ (prm c).1) (hK : ∀ c, 1 ≤ (prm c).2.2.1) (hkp : ∀ c, (prm c).2.2.1 ≤ (prm c).2.1)
    (hp : ∀ c, powOrder c ≤ (prm c).2.1) (hskel : PowerSkelSupply sps bnd prm)
    (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd bnd (prm c) c L := by
  cases S with
  | sorted F B => exact absurd (hd.1.symm.trans (ordinary_of_branchOf hb)) (by simp [EdgeProblem.isOrdinary])
  | ordinary P =>
    obtain ⟨Lf, hT1, -, hdiag, hph, hcore⟩ := exists_lift_powPeriod hd hS
    have hsc := Lf.scale_ne_zero
    have hz : ∀ x y, (Lf.scale⁻¹ * P.field.complexEmbedding (P.interaction.table x y)) ^ powPeriod c = 1 := by
      intro x y
      rw [entry_rows Lf x y]
      have e : Lf.scale⁻¹ * (Lf.scale * Lf.rowPhase x * Lf.rowPhase y *
          Lf.core (Lf.rowClass x) (Lf.rowClass y)) =
          Lf.rowPhase x * Lf.rowPhase y * Lf.core (Lf.rowClass x) (Lf.rowClass y) := by
        field_simp
      rw [e, mul_pow, mul_pow, hph, hph, hcore, one_mul, one_mul]
    obtain ⟨ι, M, hM⟩ := exists_cyclotomicPresentation (by omega) _ hz
    let Lf' : OrdinaryLift fun x y => ι (M x y) :=
      OrdPal.ordinaryLiftSmul Lf Lf.scale⁻¹ (inv_ne_zero hsc) fun x y => hM x y
    have scale' : Lf'.scale = 1 := inv_mul_cancel₀ hsc
    have hdiag' : ∀ a, Lf'.core a a = 1 := hdiag
    have hcore' : ∀ a b, Lf'.core a b ^ powPeriod c = 1 := hcore
    have hroot : ∀ x y, ι (M x y) ^ powPeriod c = 1 := fun x y => by rw [hM]; exact hz x y
    have hmap : M.map ι = Lf.scale⁻¹ • (Matrix.of P.interaction.table).map P.field.complexEmbedding :=
      Matrix.ext fun x y => by
        rw [Matrix.map_apply, hM, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    have frt : OrdinaryFRT M := by
      have h0 : OrdinaryFRT ((Matrix.of P.interaction.table).map P.field.complexEmbedding) :=
        (ordinaryFRT_map_iff _ P.field.complexEmbedding).mpr hF
      have h2 := ordinaryFRT_smul _ (inv_ne_zero hsc) h0
      rw [← hmap] at h2
      exact (ordinaryFRT_map_iff M ι).mp h2
    obtain ⟨x₀, Dr, hlin, r₀, c₀, hsk⟩ :=
      hskel c P L hb hd hS hF hL hT1 ι M _ (inv_ne_zero hsc) hM Lf' hdiag' scale' frt hroot hcore'
    refine pointInput_supply Lf' hdiag' scale' frt _ Dr hlin r₀ c₀ (prm c) (h1 c) (hK c) (hkp c) ?_ hsk
    rw [powDigits_order]
    change Lf.order ^ (mixedPrefix (powPeriod c) + 1) ≤ _
    rw [← powOrder_eq hd Lf]
    exact hp c

/-- **Bounded completeness of the ordinary branch at the synchronised power, with a one-dimensional frame**
(Theorem 43.9): for every bounded pair theorem without a simple unit `PairShapeDataC pnorm bnd` and integers
`prm c` with one generator, a reference dimension at least one and a bimodule dimension at least
`powOrder c`, the branch is complete at the size `pnorm ∘ prm`, given the listed data at the power. -/
theorem ordinaryOdd_completeC_power {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (prm : SheetCode → PairInts)
    (hsize : Computable fun c => pnorm (prm c))
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (fun c => pnorm (prm c)) hsize)
    (hB : PairShapeDataC.{1, 0} pnorm bnd)
    (h1 : ∀ c, 1 ≤ (prm c).1) (hK : ∀ c, 1 ≤ (prm c).2.2.1) (hkp : ∀ c, (prm c).2.2.1 ≤ (prm c).2.1)
    (hp : ∀ c, powOrder c ≤ (prm c).2.1) (hskel : PowerSkelSupply sps bnd prm) :
    BranchCompleteB spec .ordinaryOdd :=
  detector_branchCompleteC .ordinaryOdd pnorm bnd prm hsize he hB fun c S L hb hd hS hF hL =>
    power_detectorSupply prm h1 hK hkp hp hskel c S L hb hd hS hF hL

end SymPlGH.Paper.OddMomentSharp
