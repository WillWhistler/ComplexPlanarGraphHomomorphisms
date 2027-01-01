module

public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsTwistedLeft
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWayGen
public import SymPlGH.Paper.Section15StepsLiftsTwistedLeftGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(iv) ((8b)): the two actions of the list algebra, blockwise, and the right action, for charts with either leg

The declarations of `Section15StepsLiftsSecondWayActions` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid




section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The row of `ψ` at a letter `a` of the passing object**: `ψ_a : X^♮ ⊗ H → H`. -/
def psiRowGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (a : Xo) :
    Matrix (G × strType q [false]) (Y.Λ.L × (G × strType q [false])) ℂ :=
  psiRowOf Y.Λ.ψ a

/-- The concatenation of the host carries the right action on `H`, on its adjoint side. -/
theorem hostConc_adjoint_adjRightGen (η : G → ℂ) :
    (strConcatTo K sort [true] [false] (padded []) rfl)ᴴ *
        adjRight (shoreFamily M) sort (K.strCarrier (padded [])) η =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) η) *
      (strConcatTo K sort [true] [false] (padded []) rfl)ᴴ := by
  set ε := strConcatTo K sort [true] [false] (padded []) rfl with hε
  have hco : ε * εᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hr := strConcatTo_adjRight K sort [true] [false] (padded []) rfl η
  have hgram : εᴴ * ε = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ K sort [true] [false]
  have hc := balanceWith_commute_right (sort := sort)
    (rX := adjRight (shoreFamily M) sort (K.strCarrier [true]))
    (lX' := adjLeft (Y := strType q [false]) (shoreFamily M) sort)
    (A := adjRight (shoreFamily M) sort (K.strCarrier [false]) η)
    (fun η' => (adjLeft_adjRight_comm (shoreFamily M) sort _ η' η).symm)
  calc εᴴ * adjRight (shoreFamily M) sort (K.strCarrier (padded [])) η
      = εᴴ * adjRight (shoreFamily M) sort (K.strCarrier (padded [])) η * ε * εᴴ := by
        rw [Matrix.mul_assoc _ ε, hco, Matrix.mul_one]
    _ = εᴴ * ε * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort (K.strCarrier [false]) η) * εᴴ := by
        rw [Matrix.mul_assoc εᴴ, ← hr, ← Matrix.mul_assoc]
    _ = ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort (K.strCarrier [false]) η) * (εᴴ * ε * εᴴ) := by
        rw [hgram, ← hc, ← hgram]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, hco, Matrix.mul_one]

include L in
/-- **(8b), the right action carried by `ψ`**: for a lift whose passage through the host commutes with the right
action of the list algebra, the list passing the object by `ρ`, the rows of `ψ` satisfy
`ψ_a (1 ⊗ r(e_g)) = ∑_{k, g'} ρ_{ak}(g', g) r(e_{g'}) ψ_k` on `X^♮ ⊗ H`, when the cap of the leg is a nonzero multiple
of a coisometry and the leg `M` is cut by an idempotent. -/
theorem psi_right_forwardGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (ρ : Matrix (G × Xo) (Xo × G) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (cX []) ρ) (cX [])
      (rightActMap (F := shoreFamily M) sort (K.strCarrier (padded []))))
    (a : Xo) (g : G) :
    psiRowGen (K := K) Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρ a k g' g •
        (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) * psiRowGen (K := K) Y k) := by
  set ε := strConcatTo K sort [true] [false] (padded []) rfl with hε
  have hb := (commutesPass_rightAct_iff_blocks _ ρ (cX [])).1 hR
  -- the blocks of the passage through the host, read on `M ⊗ H`
  have hK : ∀ d, passageBlock (liftHostPassGen (K := K) cX) a d *
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρ a k g' g •
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1)) *
          passageBlock (liftHostPassGen (K := K) cX) k d) := by
    intro d
    unfold liftHostPassGen
    simp only [passageBlock_conj_maps]
    rw [Matrix.mul_assoc, strConcatTo_adjRight K sort [true] [false] (padded []) rfl,
      ← Matrix.mul_assoc (εᴴ * passageBlock (cX []) a d), Matrix.mul_assoc εᴴ, hb a d g]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    congr 1
    rw [← Matrix.mul_assoc εᴴ, hostConc_adjoint_adjRightGen (K := K)]
    simp only [Matrix.mul_assoc]
  have hKe : liftHostPassGen (K := K) cX = hostPassOf Y.Λ.ψ Y.Λ.φ := liftHostPass_eqGen (K := K) Y hP
  rw [hKe] at hK
  set ψa := psiRowGen (K := K) Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) with hψa
  set ψb := ∑ k, ∑ g', passageBlock ρ a k g' g •
      (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) * psiRowGen (K := K) Y k) with hψb
  -- the two sides read through `φ`
  have hrel : ∀ (h' h : G × strType q [false]) d (m' m : G × strType q [true]),
      ∑ x, Y.Λ.φ (m', x) (d, m) * (ψa - ψb) h' (x, h) = 0 := by
    intro h' h d m' m
    simp only [hψa, hψb, psiRowGen]
    have e := congrFun (congrFun (hK d) (m', h')) (m, h)
    rw [hostPassOf_mul_right] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hostPassOf_mul_left] at e
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [e]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, k]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hzero : ψa - ψb = 0 := by
    ext h' ⟨x, h⟩
    have := eq_zero_of_phi_kills Y.Λ.φ (capVecGen (K := K) M sort pc) (liftEncodingGen (K := K) Y) (fun r x => rfl) lam
      (liftEncoding_gramGen (K := K) (L := L) Y lam hgram hP) hlam (fun x => (ψa - ψb) h' (x, h)) (hrel h' h)
    exact congrFun this x
  exact sub_eq_zero.mp hzero

end Shores

section Second

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}

/-- **The realised padding carries the left action** on `M` to that on `T⁺`. -/
theorem realPad_adjLeftGen (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η * realPadGen (K := K) M sort T ρ =
      realPadGen (K := K) M sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
  unfold realPadGen
  rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The realised padding carries the right action** on `H` to that on `T⁺`. -/
theorem realPad_adjRightGen (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η * realPadGen (K := K) M sort T ρ =
      realPadGen (K := K) M sort T ρ * ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) η) := by
  unfold realPadGen
  rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The adjoint of the realised padding carries the left action** on `T⁺` to that on `M`. -/
theorem realPad_adjoint_adjLeftGen (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    (realPadGen (K := K) M sort T ρ)ᴴ * adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η =
      ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) * (realPadGen (K := K) M sort T ρ)ᴴ := by
  obtain ⟨η', h1, h2⟩ := adjLeft_star (Y := strType q (padded T)) (shoreFamily M) sort η
  have h3 : (adjLeft (Y := strType q [true]) (shoreFamily M) sort η')ᴴ =
      adjLeft (Y := strType q [true]) (shoreFamily M) sort η := by
    rw [adjLeft, conjTranspose_kronecker, conjTranspose_one, ← h1, conjTranspose_conjTranspose]
  have e : adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η =
      (adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η')ᴴ := by
    rw [← h2, conjTranspose_conjTranspose]
  rw [e, ← conjTranspose_mul]
  have k : adjLeft (Y := strType q (padded T)) (shoreFamily M) sort η' * realPadGen (K := K) M sort T ρ =
      realPadGen (K := K) M sort T ρ * ((adjLeft (Y := strType q [true]) (shoreFamily M) sort η' ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
    unfold realPadGen
    rw [← Matrix.mul_assoc, padConc_adjLeft, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [k, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, h3]

/-- **The adjoint of the realised padding carries the right action** on `T⁺` to that on `H`. -/
theorem realPad_adjoint_adjRightGen (T : List Bool) {L : Type} [Fintype L] [DecidableEq L]
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) L ℂ) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    (realPadGen (K := K) M sort T ρ)ᴴ * adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η =
      ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) η) * (realPadGen (K := K) M sort T ρ)ᴴ := by
  obtain ⟨η', h⟩ := adjRight_star_uniform (M := M) (sort := sort) η
  obtain ⟨η'', h'⟩ := adjRight_star_uniform (M := M) (sort := sort) η'
  have hb : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y),
      (adjRight (shoreFamily M) sort Pc η')ᴴ = adjRight (shoreFamily M) sort Pc η := by
    intro Y _ _ Pc
    rw [← h, conjTranspose_conjTranspose]
  have e : adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η =
      (adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η')ᴴ := (hb _ _).symm
  rw [e, ← conjTranspose_mul]
  have k : adjRight (shoreFamily M) sort (K.strCarrier (padded T)) η' * realPadGen (K := K) M sort T ρ =
      realPadGen (K := K) M sort T ρ * ((1 : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ((CodeFamily.Tup (shoreFamily M) sort × strType q [true]) × L) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) η') := by
    unfold realPadGen
    rw [← Matrix.mul_assoc, padConc_adjRight, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [k, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hb]

/-- **Lemma 15.48 ((10d)), the second way commutes with the two actions of the list algebra**, the fine class
passing the list by `ρ_L`: when the padding `φ_P` of the lift of the letter carries the left action on `M` and `ψ_P`
the right action on `H`, both with the list passing the letter by `ρ_L` ((8b), the forward squares), the passage
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)` commutes with the left and the right action on `T_Y⁺`. -/
theorem secondPass_actionsGen {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo) (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (b : Bool)
    (Pw : LiftedStringGen (K := K) (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hφ : ∀ (k₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort),
      phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k₀) * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g 1) =
        ∑ k, ∑ g', passageBlock ρL k k₀ g' g •
          ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
            phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k)))
    (hψ : ∀ (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort),
      psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) =
        ∑ k, ∑ g', passageBlock ρL a₀ k g' g •
          (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) *
            psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k))) :
    CommutesPass (successiveCarrierPassage ρL (secondPassGen (K := K) Y n ρ ν b Pw ρP νP)) (secondPassGen (K := K) Y n ρ ν b Pw ρP νP)
        (leftActMap (F := shoreFamily M) sort (strType q (padded (realPow n)))) ∧
      CommutesPass (successiveCarrierPassage (secondPassGen (K := K) Y n ρ ν b Pw ρP νP) ρL) (secondPassGen (K := K) Y n ρ ν b Pw ρP νP)
        (rightActMap (F := shoreFamily M) sort (K.strCarrier (padded (realPow n)))) := by
  set e := letterEquiv (d := d) b with he
  set Zs := padA2 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (Ut := Y.Λ.L) Pw.Λ.ψ *
    padA3 (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true]) (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (liftCrossGen (K := K) Y Pw 1 ρP νP)ᴴ *
    padA4 (Ut := Y.Λ.L) (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) Pw.Λ.φ with hZs
  set Rp := realPadGen (K := K) M sort (realPow n) ρ with hRp
  have hblk : ∀ a b', passageBlock (secondPassGen (K := K) Y n ρ ν b Pw ρP νP) a b' =
      ((ν : ℂ)⁻¹) • (Rp * passageBlock Zs (e.symm a) (e.symm b') * Rpᴴ) := by
    intro a b'
    unfold secondPassGen secondPassZGen
    rw [passageBlock_smul, passageBlock_conj_maps]
    rfl
  constructor
  · rw [commutesPass_leftAct_iff_blocks]
    intro a b' g
    have hφ' : ∀ (d' : stringWire d [(b, false)]) (g₀ : CodeFamily.Tup (shoreFamily M) sort),
        phiCol Pw.Λ.φ d' * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g₀ 1) =
          ∑ k, ∑ g', passageBlock ρL (e k) (e d') g' g₀ •
            ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ
              (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * phiCol Pw.Λ.φ k) := by
      intro d' g₀
      have h := hφ (e d') g₀
      rw [Equiv.symm_apply_apply] at h
      rw [h, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
    have hz := padZ_left (Ψ := Pw.Λ.ψ) (Yp := (liftCrossGen (K := K) Y Pw 1 ρP νP)ᴴ) (Φ := Pw.Λ.φ) (Ut := Y.Λ.L)
      (Ht := CodeFamily.Tup (shoreFamily M) sort × strType q [false]) (fun g₀ => adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g₀ 1))
      (fun k d' g' g₀ => passageBlock ρL (e k) (e d') g' g₀) hφ' (e.symm a) (e.symm b') g
    simp only [Equiv.apply_symm_apply] at hz
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc _ Rpᴴ, hRp, realPad_adjoint_adjLeftGen (K := K), ← hRp,
      ← Matrix.mul_assoc _ _ Rpᴴ, Matrix.mul_assoc Rp, hz]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, smul_comm]
    congr 1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc Rp, hRp, ← realPad_adjLeftGen (K := K), ← hRp]
    simp only [hZs, Matrix.mul_assoc]
  · rw [commutesPass_rightAct_iff_blocks]
    intro a b' g
    have hψ' : ∀ (a' : stringWire d [(b, false)]) (g₀ : CodeFamily.Tup (shoreFamily M) sort),
        psiRowOf Pw.Λ.ψ a' * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g₀ 1)) =
          ∑ k, ∑ g', passageBlock ρL (e a') (e k) g' g₀ •
            (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) *
              psiRowOf Pw.Λ.ψ k) := by
      intro a' g₀
      have h := hψ (e a') g₀
      rw [Equiv.symm_apply_apply] at h
      rw [h, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
    have hz := padZ_right (Ψ := Pw.Λ.ψ) (Yp := (liftCrossGen (K := K) Y Pw 1 ρP νP)ᴴ) (Φ := Pw.Λ.φ) (Ut := Y.Λ.L)
      (Mt := CodeFamily.Tup (shoreFamily M) sort × strType q [true])
      (fun g₀ => adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g₀ 1))
      (fun a' k g' g₀ => passageBlock ρL (e a') (e k) g' g₀) hψ' (e.symm a) (e.symm b') g
    simp only [Equiv.apply_symm_apply] at hz
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc _ Rpᴴ, hRp, realPad_adjoint_adjRightGen (K := K), ← hRp,
      ← Matrix.mul_assoc _ _ Rpᴴ, Matrix.mul_assoc Rp, hz]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, smul_comm]
    congr 1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc Rp, hRp, ← realPad_adjRightGen (K := K), ← hRp]
    simp only [hZs, Matrix.mul_assoc]

end Second

section SecondPsi

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **The right action carried by `ψ_P`, read at the fine wire of the letter**: the hypothesis `hψ` of
`secondPass_actions`, with `ρ_L` the passage of the list read through `letterEquiv`. -/
theorem secondPass_psi_hypGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedStringGen (K := K) (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (ρS : Matrix (CodeFamily.Tup (shoreFamily M) sort × stringWire d [(b, false)]) (stringWire d [(b, false)] × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
        [] [(b, false)]) ρS) (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
      (rightActMap (F := shoreFamily M) sort (K.strCarrier (padded []))))
    (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock (ρS.submatrix (fun p => (p.1, (letterEquiv (d := d) b).symm p.2))
          (fun p => ((letterEquiv (d := d) b).symm p.1, p.2))) a₀ k g' g •
        (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) *
          psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k)) := by
  have h := psi_right_forwardGen (K := K) (L := L) Pw hP lam hgram hlam ρS hR ((letterEquiv (d := d) b).symm a₀) g
  simp only [psiRowGen] at h
  rw [h, ← (letterEquiv (d := d) b).symm.sum_comp]
  rfl

end SecondPsi

section SecondHost

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- The passage of the fine classes of the side `b` through the list wire, of a wire that they pass. -/
def finePassRhoOfGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {T : List Bool}
    (W : FinePasses K sort (shoreFineWires M d) pc T) : (b : Bool) →
    Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ
  | false => W.ρL
  | true => W.ρR

/-- The two actions of a wire that the fine classes pass, for the side `b`. -/
theorem finePass_actions_ofGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {T : List Bool}
    (W : FinePasses K sort (shoreFineWires M d) pc T) (b : Bool) :
    CommutesPass (successiveCarrierPassage (finePassRhoOfGen (K := K) W b) (finePassOfGen (K := K) W b)) (finePassOfGen (K := K) W b)
        (leftActMap (F := shoreFamily M) sort (strType q T)) ∧
      CommutesPass (successiveCarrierPassage (finePassOfGen (K := K) W b) (finePassRhoOfGen (K := K) W b)) (finePassOfGen (K := K) W b)
        (rightActMap (F := shoreFamily M) sort (K.strCarrier T)) := by
  cases b
  · exact W.actionsL
  · exact W.actionsR

/-- **The passage of one fine letter through the host commutes with the two actions**, the list passing the letter
by the passage of the host: the host passage `c_{D,E}` is the passage of the fine classes through `E = (V Vᵛ)^c`,
cut by the projection of the place, which is central. -/
theorem cutLetter_actionsGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (hpc : IsPlace M sort pc) (b : Bool) :
    CommutesPass (successiveCarrierPassage (hostLetterRho b (finePassRhoOfGen (K := K) (FP []) b))
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]))
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (leftActMap (F := shoreFamily M) sort (strType q (padded []))) ∧
      CommutesPass (successiveCarrierPassage
          (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
          (hostLetterRho b (finePassRhoOfGen (K := K) (FP []) b)))
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (rightActMap (F := shoreFamily M) sort (K.strCarrier (padded []))) := by
  obtain ⟨-, -, hcen⟩ := isPlace_facts hpc
  set e := letterEquiv (d := d) b with he
  set c := finePassOfGen (K := K) (FP []) b with hc
  set Q := returning K sort pc (padded []) with hQ
  have hblk : ∀ a b' : stringWire d [(b, false)],
      passageBlock (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]) a b' =
        passageBlock c (e a) (e b') * Q := by
    intro a b'
    ext x y
    simp only [passageBlock, cutStringThroughGen, stringThroughGen]
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [cutStringThroughGen, stringThroughGen, stringPass, letterPass, passageBlock, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, successiveCablePassage, Fintype.sum_prod_type, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Bool.false_eq_true, ite_false,
      Fintype.univ_punit, Finset.sum_singleton, Prod.mk.injEq, and_true]
    rfl
  have hQl : ∀ η, Q * adjLeft (Y := strType q (padded [])) (shoreFamily M) sort η =
      adjLeft (Y := strType q (padded [])) (shoreFamily M) sort η * Q := by
    intro η
    simp only [hQ, returning, returnProj, Matrix.mul_assoc]
    rw [← adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjLeft_mul, hcen, adjLeft_mul, Matrix.mul_assoc]
  have hQr : ∀ η, Q * adjRight (shoreFamily M) sort (K.strCarrier (padded [])) η =
      adjRight (shoreFamily M) sort (K.strCarrier (padded [])) η * Q := by
    intro η
    simp only [hQ, returning, returnProj, Matrix.mul_assoc]
    rw [← adjRight_mul, ← hcen, adjRight_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjLeft_adjRight_comm]
  obtain ⟨hL, hR⟩ := finePass_actions_ofGen (K := K) (FP []) b
  rw [commutesPass_leftAct_iff_blocks] at hL
  rw [commutesPass_rightAct_iff_blocks] at hR
  constructor
  · rw [commutesPass_leftAct_iff_blocks]
    intro a b' g
    rw [hblk, Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, hL, Matrix.sum_mul, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc]
    rfl
  · rw [commutesPass_rightAct_iff_blocks]
    intro a b' g
    rw [hblk, Matrix.mul_assoc, hQr, ← Matrix.mul_assoc, hR, Matrix.sum_mul, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [hblk, Matrix.smul_mul, Matrix.mul_assoc]
    rfl

/-- **The left action carried by `φ_P`, read at the fine wire of the letter** (Lemma 15.43(iv)): the hypothesis
`hφ` of `secondPass_actions`, from the forward square of `φ`. -/
theorem secondPass_phi_hypGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedStringGen (K := K) (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage (hostLetterRho b ρL)
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]))
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (leftActMap (F := shoreFamily M) sort (strType q (padded []))))
    (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (k₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k₀) * adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g 1) =
      ∑ k, ∑ g', passageBlock ρL k k₀ g' g •
        ((adjLeft (Y := strType q [true]) (shoreFamily M) sort (Pi.single g' 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
          phiCol Pw.Λ.φ ((letterEquiv (d := d) b).symm k)) := by
  have h := phi_leftAct_forwardGen (K := K) Pw (hostLetterRho b ρL) hR lam hlam hgram hP hQ ((letterEquiv (d := d) b).symm k₀) g
  have e1 : ∀ x, phiCol Pw.Λ.φ x = Pw.Λ.φ.submatrix id (fun m₀ => (x, m₀)) := fun x => rfl
  simp only [e1]
  rw [h, ← (letterEquiv (d := d) b).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [hostLetterRho, passageBlock, Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- **The right action carried by `ψ_P`, read at the fine wire of the letter**: the hypothesis `hψ` of
`secondPass_actions`, from `psi_right_forward`. -/
theorem secondPass_psi_hyp_ofGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)} (b : Bool)
    (Pw : LiftedStringGen (K := K) (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (ρL : Matrix (CodeFamily.Tup (shoreFamily M) sort × fineWire d b) (fineWire d b × CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (hR : CommutesPass (successiveCarrierPassage
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]) (hostLetterRho b ρL))
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
        (rightActMap (F := shoreFamily M) sort (K.strCarrier (padded []))))
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1) (hlam : lam ≠ 0)
    (a₀ : fineWire d b) (g : CodeFamily.Tup (shoreFamily M) sort) :
    psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm a₀) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g 1)) =
      ∑ k, ∑ g', passageBlock ρL a₀ k g' g •
        (adjRight (shoreFamily M) sort (K.strCarrier [false]) (Pi.single g' 1) *
          psiRowOf Pw.Λ.ψ ((letterEquiv (d := d) b).symm k)) := by
  rw [secondPass_psi_hypGen (K := K) (L := L) b Pw hP lam hgram hlam (hostLetterRho b ρL) hR a₀ g]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g' _ => ?_
  simp only [hostLetterRho, passageBlock, Matrix.submatrix_apply, Equiv.apply_symm_apply]

end SecondHost

end SymPlGH.Paper.Section15Steps
