module

public import SymPlGH.Paper.Section15DualLegJunction
public import SymPlGH.Paper.Section15BundlesLabelsActStringRead
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15DualLegActFrame

/-!
# Lemma 15.68 for `J′`: the lift carried past the leg `V` and cut at the place

The action of the bundle of `J′` on the wire `V Vᵛ` is formed as `υ_J` is, with the two legs in the other order.
The lift of the object is carried past the first letter `V` by its passage `R_{X,V}` (Lemma 15.43(iv)); cut by the
place at the junction, the lift there is the object itself (rule (L3)), which gives
`ψ′ : X^♮ ⊗_𝒩 M′ → M′ ⊗ X` with `M′ = r(p_c)(𝒩 ⊗ V)`. The object then acts at the junction, and the lists are read
by `𝟙^*`.

* `placeCutV`: the insertion of the object into its lift at the place (the map `W` of rule (L3) at `p_c`);
* `psiV`: `ψ′ = (1 ⊗ placeCutV^*) R_{X,V}`, with `psiV_mul_adj` (`ψ′ ψ′^* = r(p_c) ⊗ 1` on `M′ ⊗ X`) and
  `psiV_adj_mul` (`ψ′^* ψ′ = R^* (1 ⊗ l(p_c)) R`);
* `placeReadV`, `liftPastV`: the lift carried past `V` on the free modules, through the passage `R̲_{X,V}` of the
  bundle (`liftPastV_eq`: it is `ψ′` read on the free module);
* `liftReadV`, `liftPairActV`: the reads `T′_{l,x}` and the action `υ′_l = Σ_x a(x) (T′_{l,x} ⊗ 1)`
  (`placeSlice_liftPairActV`);
* `secondWireW`, `secondWireAction`: for the bundle of `J′`, the map `W` of its rule (L3) and **the action of the
  bundle of `J′` on `V Vᵛ`**, with the action `a′` of the pairs at the junction (`dualHatAct`).

Paper: Lemma 15.68; Lemma 15.43(iv), (L3); Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "V1" => strType q [true]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

/-- **The insertion of the object into its lift at the place** (rule (L3)): `x ↦ W (p_c ⊗ x)`, for the map
`W : 𝒩 ⊗ X → X^♮` of rule (L3). -/
def placeCutV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix Y.Λ.L Xo ℂ :=
  W * Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0

/-- **The lift carried past the leg `V` and cut at the place** (Lemma 15.68 for `J′`):
`ψ′ = (1 ⊗ placeCutV^*) R_{X,V} : X^♮ ⊗_𝒩 (𝒩 ⊗ V) → (𝒩 ⊗ V) ⊗ X`. -/
def psiV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix (Gm × Xo) (Y.Λ.L × Gm) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * Y.R [true]

/-- **The cut at the place, read on the free module**: `(1 ⊗ placeCutV^*)` after the identification of `V ⊗ X̲`
with `(𝒩 ⊗ V) ⊗_𝒩 X^♮`. -/
def placeReadV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix (Gm × Xo) (V1 × Y.Λ.L) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * freeL ((shoreKindCharts M).strCarrier [true]) Y.Λ.bim.l

/-- **The lift carried past `V` and cut at the place, on the free modules**: the passage `R̲_{X,V}` of the bundle,
then the cut at the place. -/
def liftPastV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ) :
    Matrix (Gm × Xo) (Y.Λ.L × V1) ℂ :=
  placeReadV Y W * bundlePass Y [true]

/-- The letter `V` in the coordinates of `Fin q`. -/
def letterVEquiv : Fin q ≃ V1 := (Equiv.prodPUnit (Fin q)).symm

/-- **The read of the lift past `V`**: `T′_{l,x}(c, p) = Σ_g ψ̃′((g, c), x; l, p)`. -/
abbrev liftReadV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ)
    (l : Y.Λ.L) (x : Xo) : Matrix (Fin q) (Fin q) ℂ :=
  junctionBlockOf letterVEquiv (liftPastV Y W) l x

/-- **The action of the lift on the wire `V Vᵛ`** (Lemma 15.68 for `J′`): the lift is carried past the first letter
`V` and cut at the place (`liftPastV`), the object acts at the junction by `a`, and the lists are read by `𝟙^*`:
`υ′(l)(c ⊗ m) = Σ_{g, c', x} ψ̃′((g, c'), x; l, c) a(x)(c' ⊗ m)`. -/
abbrev liftPairActV (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (W : Matrix Y.Λ.L (G × Xo) ℂ)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Fin q × Fin q) (Y.Λ.L × (Fin q × Fin q)) ℂ :=
  pairActOf letterVEquiv (liftPastV Y W) a

variable (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
  (W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ)

/-- **`ψ′` read on the free module is the lift carried past `V`**: `ψ′ freeR = liftPastV`. -/
theorem liftPastV_eq :
    liftPastV Y W = psiV Y W * freeR (F := shoreFamily M) V1 Y.Λ.bim.r := by
  rw [liftPastV, placeReadV, psiV, Matrix.mul_assoc, Matrix.mul_assoc,
    liftR_freeR (shoreFamily_mixedLiteral (M := M)) Y [true]]

variable {Y W}

section Cut

variable (hpc : IsPlace M bundleSort pc)
  (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
  (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
  (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
include hpc hW1 hW3

/-- **The cut of the lift at a list, read on the object**: `placeCutV^* l(e_g) placeCutV` is `1` at the place and `0`
at every other list. -/
theorem placeCutV_adj_l (g : G) :
    (placeCutV Y W)ᴴ * Y.Λ.bim.l (bpt g) * placeCutV Y W =
      (pc g) • (1 : Matrix Xo Xo ℂ) := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hre : (placeCutV Y W)ᴴ * Y.Λ.bim.l (bpt g) * placeCutV Y W =
      (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)ᴴ *
        ((Wᴴ * W) * (listLeft (shoreFamily M) bundleSort (bpt g) ⊗ₖ (1 : Matrix Xo Xo ℂ))) *
        (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) := by
    unfold placeCutV
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Y.Λ.bim.l (bpt g)) W, ← hW3]
    simp only [Matrix.mul_assoc]
  rw [hre, hW1]
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    listLeft_bundle_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, hc₀, bpt,
    Pi.single_apply]
  by_cases h : g = c₀
  · subst h
    by_cases hx : x = x'
    · simp [hx]
    · simp [hx, Ne.symm hx]
  · simp [h, Ne.symm h]

include hW2 in
/-- **The insertion at the place followed by its adjoint is the cut of the lift at the place**:
`placeCutV placeCutV^* = l(p_c)`. -/
theorem placeCutV_mul_adj : placeCutV Y W * (placeCutV Y W)ᴴ = Y.Λ.bim.l pc := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hP : (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) *
      (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)ᴴ =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    ext ⟨g, x⟩ ⟨g', x'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      listLeft_bundle_apply, Matrix.one_apply, hc₀, Pi.single_apply]
    by_cases h1 : g = c₀ <;> by_cases h2 : g' = c₀ <;> by_cases h3 : x = x' <;>
      simp [h1, h2, h3, eq_comm]
  have hl := leftAct_single_mul (shoreFamily_mixedLiteral (M := M)) Y.Λ.bim.isLeftActionOf c₀ c₀
  have hre : placeCutV Y W * (placeCutV Y W)ᴴ =
      (W * (listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))) * Wᴴ := by
    unfold placeCutV
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Wᴴ, hP, Matrix.mul_assoc]
  have hl' : Y.Λ.bim.l pc * Y.Λ.bim.l pc = Y.Λ.bim.l pc := by
    rw [if_pos rfl] at hl
    convert hl using 2 <;> exact congrArg _ hc₀
  rw [hre, hW3, Matrix.mul_assoc, hW2, hl']

include hW2 in
/-- **`ψ′ ψ′^*` is the cut of `M′ = r(p_c)(𝒩 ⊗ V)`, beside the object** (Lemma 15.68 for `J′`). -/
theorem psiV_mul_adj :
    psiV Y W * (psiV Y W)ᴴ =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hRR : Y.R [true] * (Y.R [true])ᴴ =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
        Y.Λ.bim.l := (Y.isPass [true]).2.1
  rw [psiV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.R [true]), hRR,
    balanceWith_bundle hM, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.sum_mul, Matrix.mul_sum]
  have e : ∀ g : G, ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
      ((adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (bpt g) ⊗ₖ
        Y.Λ.bim.l (bpt g)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ placeCutV Y W)) =
      (pc g) • (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (bpt g) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, placeCutV_adj_l hpc hW1 hW3 g, Matrix.kronecker_smul]
  simp only [e]
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  rw [Finset.sum_eq_single c₀ (fun g _ hg => by rw [hc₀, Pi.single_apply, if_neg hg, zero_smul]) (by simp),
    hc₀, Pi.single_apply, if_pos rfl, one_smul]

include hW2 in
/-- **The lift carried past `V` has the Gram of the cut of `M′`**: `ψ̃′ ψ̃′^* = r(p_c) ⊗ 1`. -/
theorem liftPastV_mul_adj :
    liftPastV Y W * (liftPastV Y W)ᴴ =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hfr := bundle_freeR_range hM Y [true]
  have hRRR : Y.R [true] * ((Y.R [true])ᴴ * Y.R [true]) = Y.R [true] := by
    have k := fixed_of_partialIsometry (Y.R [true]) (by
      rw [(Y.isPass [true]).1]
      exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← Matrix.mul_assoc, k]
  have hps : psiV Y W * ((Y.R [true])ᴴ * Y.R [true]) = psiV Y W := by
    rw [psiV, Matrix.mul_assoc, hRRR]
  rw [liftPastV_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (freeR _ _), hfr,
    ← Matrix.mul_assoc, hps, psiV_mul_adj hpc hW1 hW2 hW3]

/-- **`ψ′^* ψ′` is the passage read through the cut of the lift at the place** (Lemma 15.68 for `J′`):
`ψ′^* ψ′ = R_{X,V}^* (1 ⊗ l(p_c)) R_{X,V}`. -/
theorem psiV_adj_mul (hW2 : W * Wᴴ = Y.Λ.bim.l pc) :
    (psiV Y W)ᴴ * psiV Y W =
      (Y.R [true])ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.l pc) * Y.R [true] := by
  rw [psiV, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.R [true]),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, placeCutV_mul_adj hpc hW1 hW2 hW3, Matrix.mul_assoc]

end Cut

end Lift

/-! ### The bundle of `J′` -/

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc false

include lxfer in
/-- **Rule (L3) for the bundle of `J′`**, at the passages of Lemma 15.39. -/
theorem secondWire_ruleL3 :
    rule_L3 (BJ).base (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) :=
  (Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc (BJ).base (BJ).base).2.2.1

/-- The passages of the object of `J′` through the strings, cut by the place at both ends. -/
abbrev secondWireCutPass (T : List Bool) :
    Matrix ((G × strType q T) × (BJ).X.Xo) ((BJ).X.Xo × (G × strType q T)) ℂ :=
  cutComp d (BJ).X.word (BJ).X.incl
    (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
    (returning (shoreKindCharts M) bundleSort pc T)

/-- The constant `m` of the cap at the place, `ev ev^* = m`. -/
def secondWireCapConst : ℝ := Classical.choose (place_data (M := M) hpc)

/-- **The map `W` of rule (L3) for the bundle of `J′`** (Lemma 15.43, (L3)): `𝒩 ⊗ X → X^♮`, onto the cut of the lift at
the place, built from `ψ` and the cap of the leg (`placeIso`, `cornerW`). -/
def secondWireW : Matrix (BJ).base.Λ.L (G × (BJ).X.Xo) ℂ :=
  placeIso (BJ).base (HMul.hMul (α := Matrix (BJ).base.Λ.L (BJ).base.Λ.L ℂ) (β := Matrix (BJ).base.Λ.L (BJ).X.Xo ℂ)
    (γ := Matrix (BJ).base.Λ.L (BJ).X.Xo ℂ) ((BJ).base.Λ.bim.l pc)
    (cornerW (BJ).base (secondWireCapConst M hpc) (secondWireCutPass M xfer roots conj keep positive d hpc [false])))

set_option maxHeartbeats 1600000 in
include lxfer in
/-- **Rule (L3) at the map `secondWireW`**: `W^* W = l(p_c) ⊗ 1`, `W W^* = l(p_c)`, `W` carries the left action of
`𝒩`, and the passage of the lift through every string, cut by the place at both ends, is the passage of the
object. -/
theorem secondWireW_spec :
    (secondWireW M xfer roots conj keep positive d hpc)ᴴ * secondWireW M xfer roots conj keep positive d hpc =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ∧
      secondWireW M xfer roots conj keep positive d hpc * (secondWireW M xfer roots conj keep positive d hpc)ᴴ =
        (BJ).base.Λ.bim.l pc ∧
      (∀ η, secondWireW M xfer roots conj keep positive d hpc *
          (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ)) =
        (BJ).base.Λ.bim.l η * secondWireW M xfer roots conj keep positive d hpc) ∧
      ∀ T : List Bool,
        (BJ).base.R T * (balanceWith bundleSort (BJ).base.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) *
            ((secondWireW M xfer roots conj keep positive d hpc *
                Matrix.of fun (p : G × (BJ).X.Xo) (x : (BJ).X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
              (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
          ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) =
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
            (BJ).base.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (secondWireW M xfer roots conj keep positive d hpc *
              Matrix.of fun (p : G × (BJ).X.Xo) (x : (BJ).X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
          secondWireCutPass M xfer roots conj keep positive d hpc T := by
  unfold secondWireW
  have hk : ∀ T, CutKeeps d (BJ).X.word (BJ).X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => (BJ).X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  have hcut : ∀ T, (secondWireCutPass M xfer roots conj keep positive d hpc) T * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = (secondWireCutPass M xfer roots conj keep positive d hpc) T := by
    intro T
    simp only [secondWireCutPass, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, ((secondWireCutPass M xfer roots conj keep positive d hpc) T)ᴴ * (secondWireCutPass M xfer roots conj keep positive d hpc) T = (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      (secondWireCutPass M xfer roots conj keep positive d hpc) T * ((secondWireCutPass M xfer roots conj keep positive d hpc) T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) :=
    fun T => cutComp_unitary_at (BJ).X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, (BJ).X.pass T = (secondWireCutPass M xfer roots conj keep positive d hpc) (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, (secondWireCutPass M xfer roots conj keep positive d hpc) (T ++ T') * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ)) * successiveCarrierPassage ((secondWireCutPass M xfer roots conj keep positive d hpc) T) ((secondWireCutPass M xfer roots conj keep positive d hpc) T') :=
    fun T T' => cutComp_junction hpc
      (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc) (BJ).X.iso T T' (hk T)
  obtain ⟨-, -, hlr, -⟩ := secondWire_ruleL3 M xfer roots conj keep positive d lxfer hpc
  obtain ⟨hc, hgram, hpp, -, -, -, -, -⟩ := Classical.choose_spec (place_data (M := M) hpc)
  have hj : (secondWireCutPass M xfer roots conj keep positive d hpc) (padded []) * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ)) * successiveCarrierPassage ((secondWireCutPass M xfer roots conj keep positive d hpc) [true]) ((secondWireCutPass M xfer roots conj keep positive d hpc) [false]) :=
    hJ [true] [false]
  have hpad : (BJ).X.pass [] = (secondWireCutPass M xfer roots conj keep positive d hpc) (padded []) *
      ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : ((secondWireCutPass M xfer roots conj keep positive d hpc) [true] * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      ((secondWireCutPass M xfer roots conj keep positive d hpc) [true] * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : ((secondWireCutPass M xfer roots conj keep positive d hpc) [true] * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ *
      ((secondWireCutPass M xfer roots conj keep positive d hpc) [true] * ((1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix (BJ).X.Xo (BJ).X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  obtain ⟨h1, h2, h3, h4⟩ := placeIso_corner hpc (BJ).base (secondWireCutPass M xfer roots conj keep positive d hpc) hj hpad hC hC'
    (secondWireCapConst M hpc) hc hgram hlr
  have hll : (BJ).base.Λ.bim.l pc * (BJ).base.Λ.bim.l pc = (BJ).base.Λ.bim.l pc := by
    obtain ⟨c₁, hc₁⟩ := place_eq_single M hpc
    have hl := leftAct_single_mul (shoreFamily_mixedLiteral (M := M)) (BJ).base.Λ.bim.isLeftActionOf c₁ c₁
    rw [if_pos rfl] at hl
    convert hl using 2 <;> exact congrArg _ hc₁
  have hphi := phi_cut_corner hpc (BJ).base (secondWireCutPass M xfer roots conj keep positive d hpc) hj hpad hC (secondWireCapConst M hpc) hc hgram
  rw [hcut] at hphi
  have hpsi := psi_corner hpc (BJ).base (secondWireCutPass M xfer roots conj keep positive d hpc) hj hpad hC (secondWireCapConst M hpc) hc hgram
  refine ⟨h1, h2, h3, fun T => ?_⟩
  have hR := (BJ).base.isPass T
  have hRB : (BJ).base.R T * balanceWith bundleSort (BJ).base.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) =
      (BJ).base.R T := by
    have k := fixed_of_partialIsometry ((BJ).base.R T) (by
      rw [hR.1]; exact balanceWith_idem (BJ).base.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← hR.1, ← Matrix.mul_assoc, k]
  rw [h4, ← Matrix.mul_assoc, hRB, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact cut_passage_rule hpc (BJ).base (secondWireCutPass M xfer roots conj keep positive d hpc) hcut (fun T => (hU T).2) hpadT hJ hlr _ (by rw [← Matrix.mul_assoc, hll]) hphi hpsi T


set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **The action of the mirror bundle of the pairs (`b = false`) on the wire `V Vᵛ`**: the lift of the
object carried past the first letter `V` by `R_{X,V}`, cut at the place by the map `W` of rule (L3), the object
acting at the junction by `a′` (`dualHatAct`), the lists read by `𝟙^*`; scaled by the factor of the normalised product
of the bundle, read on the string of legs `V Vᵛ` of the shore. -/
def secondWireAction :
    Matrix (strType q [true, false]) ((BJ).L × strType q [true, false]) ℂ :=
  ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc false) : ℝ) : ℂ))⁻¹ •
    liftPairActV (BJ).base (secondWireW M xfer roots conj keep positive d hpc)
      (dualHatAct d (BJ).X.incl)).submatrix (fun p => (p.1, p.2.1)) (Prod.map id fun p => (p.1, p.2.1))

end Bundle

end SymPlGH.Paper.Section15Steps
