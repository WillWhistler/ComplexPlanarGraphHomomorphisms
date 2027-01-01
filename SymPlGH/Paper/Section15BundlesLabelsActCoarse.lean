module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Paper.Section15StepsBundlesTauRealIntertwine
public import SymPlGH.Paper.Section15StepsDoubledChartLegs
public import SymPlGH.Evaluation.Odd.Codes.PassReaderRead
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode

/-!
# Lemma 15.68: the action of the bundles is natural for the coarse classes, and the action at the second wire

Lemma 15.68 ((5d), the action commutes with the passages of the coarse classes), Lemma 13.19 (numbering (d)),
Lemmas 15.56, 15.57, 15.67.

* `liftPastDual_eq`: the lift carried past `Vᵛ` and cut at the place is `ψ` after the insertion of the unit of `𝒪`;
* `bundlePairAct_natural_coarse`: the action `υ_J` of the bundle of `J` on the doubled wire is natural for
  the passage of every coarse class through the doubled wire and through the bundle;
* `bundlePairActAt`: the action at the two wires of the pair, the second read along a unitary of the doubled wire;
  its unit clause, its product and dagger clauses and its naturality are those of the action at the bundles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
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

variable (M) in
/-- **The insertion of the unit of `𝒪` beside `Vᵛ`**: `v ↦ 𝟙 ⊗ v`, the sum of the insertions at the points. -/
def onesInsH : Matrix (G × strType q [false]) (strType q [false]) ℂ :=
  ∑ g : G, insH (strType q [false]) g

theorem onesInsH_apply (p : G × strType q [false]) (y : strType q [false]) :
    onesInsH M p y = if p.2 = y then 1 else 0 := by
  simp only [onesInsH, Matrix.sum_apply, insH, Matrix.of_apply, ite_and]
  rw [Finset.sum_ite_eq]
  simp

/-- **The lift carried past `Vᵛ` and cut at the place is `ψ` after the insertion of the unit of `𝒪`**:
`ψ (Σ_g r(e_g) ⊗ e_g ⊗ 1) = ψ (1 ⊗ 𝟙 ⊗ 1)`, `ψ` reading its input on the product over `𝒪`. -/
theorem liftPastDual_eq (hpc : IsPlace M bundleSort pc) (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    liftPastDual Y = Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ onesInsH M) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hr := Y.Λ.bim.isRightActionOf
  set l := adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort with hl
  have hlA : IsLeftActionOf bundleSort l := isLeftActionOf_adjLeft
  have hB := psi_balance hpc Y
  rw [balanceWith_bundle hM] at hB
  have hli : ∀ g : G, l (bpt g) * insH (strType q [false]) g = insH (strType q [false]) g := by
    intro g
    rw [hl, ← insH_proj hM g, Matrix.mul_assoc, insH_gram, if_pos rfl, Matrix.mul_one]
  have key : ∀ g : G, Y.Λ.ψ * (Y.Λ.bim.r (bpt g) ⊗ₖ insH (strType q [false]) g) =
      Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ insH (strType q [false]) g) := by
    intro g
    have e1 : Y.Λ.bim.r (bpt g) ⊗ₖ insH (strType q [false]) g =
        (Y.Λ.bim.r (bpt g) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ insH (strType q [false]) g) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have e2 : (∑ h : G, Y.Λ.bim.r (bpt h) ⊗ₖ l (bpt h)) *
        (Y.Λ.bim.r (bpt g) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
        (∑ h : G, Y.Λ.bim.r (bpt h) ⊗ₖ l (bpt h)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ l (bpt g)) := by
      simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        rightAct_single_mul hM hr, leftAct_single_mul hM hlA]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases e : h = g
      · subst e; simp
      · simp [e]
    rw [e1, ← hB, Matrix.mul_assoc Y.Λ.ψ, ← Matrix.mul_assoc _ (_ ⊗ₖ (1 : Matrix (G × strType q [false]) _ ℂ)), e2,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hli, ← Matrix.mul_assoc, hB]
  unfold liftPastDual freeR
  rw [Matrix.mul_sum, Finset.sum_congr rfl fun g _ => key g, ← Matrix.mul_sum, onesInsH, const_kron_sum]

end Lift

section Passes

variable {U A B X X' Y Y' U' : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U'] [DecidableEq U']

/-- **Relabelling the coordinates of a carrier is natural** for the relabelled passage. -/
theorem commutesPass_relabel (e : B ≃ A) (P : Matrix (A × U) (U × A) ℂ) :
    CommutesPass (reindexCarrierPassage e P) P (coordRelabel e.symm) := by
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_reindexCarrier]
  ext α β
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (e.symm α)]
  · simp
  · intro y _ hy
    rw [if_neg (fun h => hy (by rw [h, Equiv.symm_apply_apply]))]
  · simp

/-- **Naturality does not depend on the names of the labels of the passing code.** -/
theorem commutesPass_of_reindexLabel (e : U' ≃ U) {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ}
    {f : Matrix Y X ℂ}
    (h : CommutesPass (P.submatrix (Prod.map id e) (Prod.map e id)) (Q.submatrix (Prod.map id e) (Prod.map e id)) f) :
    CommutesPass P Q f := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  have k := h (e.symm a) (e.symm b)
  have e1 : ∀ (R : Type) [Fintype R] [DecidableEq R] (T : Matrix (R × U) (U × R) ℂ),
      passageBlock (T.submatrix (Prod.map id e) (Prod.map e id)) (e.symm a) (e.symm b) = passageBlock T a b := by
    intro R _ _ T
    ext y z
    simp only [passageBlock, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.apply_symm_apply]
  rw [e1, e1] at k
  exact k

/-- The passage `beside3` is the planar passage through `H ⊗ X ⊗ M`, read in the coordinates `X ⊗ (H ⊗ M)`. -/
theorem beside3_eq_reindex {Hh Xo Mm C : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo]
    [Fintype Mm] [DecidableEq Mm] [Fintype C] [DecidableEq C] (ΦH : Matrix (Hh × C) (C × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × C) (C × (Xo × Mm)) ℂ) :
    beside3 ΦH ΦN = reindexCarrierPassage (hxmEquiv Xo Hh Mm) (successiveCarrierPassage ΦH ΦN) := by
  ext ⟨⟨x, h, m⟩, u⟩ ⟨u', ⟨x', h', m'⟩⟩
  simp only [beside3, Matrix.of_apply, reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, hxmEquiv, Equiv.coe_fn_mk, successiveCarrierPassage_apply]

/-- **A compression by an isometry whose range projection commutes with the passage**: the isometry is natural from
the compressed passage. -/
theorem commutesPass_dispCompress {L : Type} [Fintype L] [DecidableEq L] (P : Matrix (A × U) (U × A) ℂ)
    (i : Matrix A L ℂ) (hi : iᴴ * i = 1)
    (hP : ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * P = P * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ))) :
    CommutesPass (SymPlGH.Paper.StepsClassChannelAt.dispCompress P i) P i := by
  unfold CommutesPass SymPlGH.Paper.StepsClassChannelAt.dispCompress
  have k1 : (i ⊗ₖ (1 : Matrix U U ℂ)) * (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) = (i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ i) = (1 : Matrix U U ℂ) ⊗ₖ i := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  calc P * ((1 : Matrix U U ℂ) ⊗ₖ i) = P * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ i) := by
        rw [Matrix.mul_assoc, k2]
    _ = (i ⊗ₖ (1 : Matrix U U ℂ)) * ((iᴴ ⊗ₖ (1 : Matrix U U ℂ)) * P * ((1 : Matrix U U ℂ) ⊗ₖ i)) := by
        rw [← hP, ← k1]; simp only [Matrix.mul_assoc]

end Passes

section Chain

variable {Hh Xo Mm Rr : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]
  [Fintype Rr] [DecidableEq Rr]

/-- **The second leg as a chain**: `X` passes the pair `M H` it meets, then `Z` contracts the first `H` with that pair,
from `(X ⊗ (H ⊗ M)) ⊗ H` to `H ⊗ X`. -/
def legChain (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    Matrix (Hh × Xo) ((Xo × (Hh × Mm)) × Hh) ℂ :=
  Matrix.of fun o i => ∑ m : Mm, ∑ h : Hh, Z o.1 (i.1.2.1, (m, h)) * Dm ((m, h), o.2) (i.1.1, (i.1.2.2, i.2))

set_option maxHeartbeats 1000000 in
theorem legChain_eq (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    legChain Z Dm =
      (Z ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (CodeFamily.Carrier.assocMat Hh (Mm × Hh) Xo *
        (((1 : Matrix Hh Hh ℂ) ⊗ₖ Dm) * (((1 : Matrix Hh Hh ℂ) ⊗ₖ coordRelabel (Equiv.prodAssoc Xo Mm Hh).symm) *
          (coordRelabel (Equiv.prodAssoc Hh (Xo × Mm) Hh).symm *
            (coordRelabel (hxmEquiv Xo Hh Mm).symm ⊗ₖ (1 : Matrix Hh Hh ℂ)))))) := by
  ext ⟨h, y⟩ ⟨⟨x, h₁, m₁⟩, h₂⟩
  simp only [legChain, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    CodeFamily.Carrier.assocMat, hxmEquiv, Equiv.coe_fn_symm_mk, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

set_option maxHeartbeats 1000000 in
/-- **The chain commutes with the passages** when the contraction and the passage do. -/
theorem legChain_commutes {Z : Matrix Hh (Hh × (Mm × Hh)) ℂ} {Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ}
    (ΦH : Matrix (Hh × Rr) (Rr × Hh) ℂ) (ΦX : Matrix (Xo × Rr) (Rr × Xo) ℂ) (ΦM : Matrix (Mm × Rr) (Rr × Mm) ℂ)
    (hZ : CommutesPass (successiveCarrierPassage ΦH (successiveCarrierPassage ΦM ΦH)) ΦH Z)
    (hD : CommutesPass (successiveCarrierPassage ΦX (successiveCarrierPassage ΦM ΦH))
      (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦX) Dm) :
    CommutesPass (successiveCarrierPassage (beside3 ΦH (successiveCarrierPassage ΦX ΦM)) ΦH)
      (successiveCarrierPassage ΦH ΦX) (legChain Z Dm) := by
  have s1 := (commutesPass_relabel (hxmEquiv Xo Hh Mm) (successiveCarrierPassage ΦH (successiveCarrierPassage ΦX ΦM))
    ).passKron (CommutesPass.passOne (cX := ΦH))
  rw [← beside3_eq_reindex] at s1
  have s2 := commutesPass_assoc_symm ΦH (successiveCarrierPassage ΦX ΦM) ΦH
  have s3 := (CommutesPass.passOne (cX := ΦH)).passKron (commutesPass_assoc_symm ΦX ΦM ΦH)
  have s4 := (CommutesPass.passOne (cX := ΦH)).passKron hD
  have s5 := commutesPass_assoc ΦH (successiveCarrierPassage ΦM ΦH) ΦX
  have s6 := hZ.passKron (CommutesPass.passOne (cX := ΦX))
  rw [legChain_eq]
  simp only [← Matrix.mul_assoc]
  exact s1.passComp (s2.passComp (s3.passComp (s4.passComp (s5.passComp s6))))

end Chain

section TupSums

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool)

/-- **The columns of the blocks of the passage of a code through the tuples add up to the identity**: the unit of the
list algebra passes the line of the code literally. -/
theorem tupCarrier_colSum (c : Bool) (a b : F.X c) (g' : F.Tup w) :
    ∑ g, passageBlock ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) a b g g' = if a = b then 1 else 0 := by
  have e := congrFun (congrFun (framePassage_unitIns w _ (F.lineCarrier c)) (b, g')) a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, unitInsR, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  have k : ∀ g, passageBlock ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) a b g g' =
      star (F.framePassage (F.lineCarrier c) w (b, g') (g, a)) := fun g => by
    rw [SymPlGH.Paper.Section15.tupCarrier_pass]; rfl
  simp only [k, ← star_sum, e]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The rows of the blocks of the passage of a code through the tuples add up to the identity**, the blocks being
Hermitian. -/
theorem tupCarrier_rowSum (c : Bool) (a b : F.X c) (g : F.Tup w) :
    ∑ g', passageBlock ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) a b g g' = if a = b then 1 else 0 := by
  have hh := ((SymPlGH.Paper.Section15.tupCarrier F w).magic c).hermitian a b
  have k : ∀ g', passageBlock ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) a b g g' =
      star (passageBlock ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) a b g' g) := fun g' => by
    conv_lhs => rw [← hh.eq]
    rfl
  simp only [k, ← star_sum, tupCarrier_colSum]
  split_ifs <;> simp

theorem tupCarrier_rowUnit (c : Bool) : CarrierRowUnit ((SymPlGH.Paper.Section15.tupCarrier F w).pass c) := by
  intro u v a
  rw [tupCarrier_colSum]
  by_cases h : v = u
  · subst h; simp
  · simp [h, Ne.symm h]

end TupSums

section Code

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (c : Bool)

open SymPlGH.Paper.StepsClassChannelAt (dispCompress)

local notation "cc" => ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)

/-- The passage of the code `c` through the object of a bundle: through its string, compressed to the object. -/
abbrev objCodePass : Matrix (B.X.Xo × (shoreFamily M).X c) ((shoreFamily M).X c × B.X.Xo) ℂ :=
  dispCompress ((wordCarrier M d B.X.word).pass c) B.X.incl

/-- The passage of the code `c` through `X ⊗ (H ⊗ M)`: through `H`, then the object, then `M`. -/
abbrev hxmCodePass := beside3 ((legHCarrier M bundleSort).pass c)
  (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c) ((legMCarrier M bundleSort).pass c))

/-- **The passage of a code through the bundle is that through `X ⊗ H ⊗ M`, compressed by `i`.** -/
theorem bundleCode_pass_eq :
    (bundleCodeCarrier M xfer roots conj keep positive d B).pass c =
      dispCompress (hxmCodePass M xfer roots conj keep positive d B c) B.i := by
  show dispCompress ((coarseAmb M d bundleSort B.X.word).pass c) (coarseEmbed M d bundleSort B.X.word B.X.incl B.i) = _
  unfold coarseEmbed
  rw [dispCompress_mul, dispCompress_mul]
  simp only [CodeFamily.Carrier.tensor_pass]
  rw [dispCompress_besideSwap, dispCompress_beside3_incl]
  rfl

/-- **The isometry of the bundle is natural for the coarse codes**, from the bundle into `X ⊗ H ⊗ M`. -/
theorem bundleCode_i_commutes :
    CommutesPass ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
      (hxmCodePass M xfer roots conj keep positive d B c) B.i := by
  rw [bundleCode_pass_eq]
  refine commutesPass_dispCompress _ _ B.hi ?_
  rw [B.hii]
  exact hostPi_beside3_comm M xfer roots conj keep positive d bundleSort cc hpc B.X c

/-- The passage of the further list `![c]` through `𝒪 ⊗ T` is that of the code `c`, relabelled. -/
theorem longStrPass_one (T : List Bool) :
    longStrPass (shoreKindCharts M) bundleSort ![c] T =
      (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T)).pass c).submatrix (Prod.map id (oneTupEquiv c))
        (Prod.map (oneTupEquiv c) id) := by
  rw [longStrPass, longTailCarrier, listStrPass_one]

/-- The passage of the further list `![c]` through the object is that of the code `c`, relabelled. -/
theorem objRhoOf_one :
    (objRhoOf M d B.X.word B.X.incl ![c])ᴴ =
      (objCodePass M xfer roots conj keep positive d B c).submatrix (Prod.map id (oneTupEquiv c))
        (Prod.map (oneTupEquiv c) id) := by
  rw [objRhoOf_adj, framePassage_one, dispCompress_reindexLabel]

include hpc in
/-- **The contraction `Z` is natural for the coarse codes.** -/
theorem capConN_code :
    CommutesPass (successiveCarrierPassage ((legHCarrier M bundleSort).pass c)
        (successiveCarrierPassage ((legMCarrier M bundleSort).pass c) ((legHCarrier M bundleSort).pass c)))
      ((legHCarrier M bundleSort).pass c) (capConN M bundleSort pc cc) := by
  have h := capConN_commutes (c := cc) M bundleSort ![c] hpc
  rw [longStrPass_one, longStrPass_one, successive_reindexLabel, successive_reindexLabel] at h
  exact commutesPass_of_reindexLabel _ h

/-- **The passage of the object through the host is natural for the coarse codes.** -/
theorem liftHostPass_code :
    CommutesPass (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        (successiveCarrierPassage ((legMCarrier M bundleSort).pass c) ((legHCarrier M bundleSort).pass c)))
      (successiveCarrierPassage (successiveCarrierPassage ((legMCarrier M bundleSort).pass c)
        ((legHCarrier M bundleSort).pass c)) (objCodePass M xfer roots conj keep positive d B c))
      (liftHostPass (M := M) (sort := bundleSort) B.X.pass) := by
  have h := liftHostPass_commutes M xfer roots conj keep positive d bundleSort ![c] hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![c] hpc B.X)
  rw [longStrPass_one, longStrPass_one, objRhoOf_one, successive_reindexLabel, successive_reindexLabel,
    successive_reindexLabel] at h
  exact commutesPass_of_reindexLabel _ h

/-- **The second leg is the chain of the passage through the host and the contraction.** -/
theorem hostVFull_eq_legChain :
    hostVFull pc cc (B.X.pass []) = legChain (capConN M bundleSort pc cc) (liftHostPass (M := M) (sort := bundleSort)
      B.X.pass) := by
  have H := longerHostHyps M xfer roots conj keep positive d bundleSort hpc B.X
  ext ⟨h, y⟩ ⟨⟨x, ⟨g₁, v₁⟩, m₁⟩, h₂⟩
  simp only [hostVFull, blkMat, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, legEquivV,
    Equiv.coe_fn_mk, Matrix.of_apply]
  rw [hostVV_eq_capConN H]
  simp only [legChain, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, passageBlock, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Prod.mk.injEq, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **`ψ` is natural for the coarse codes**, from `X^♮ ⊗ H` to `H ⊗ X`. -/
theorem psi_code :
    CommutesPass (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) (objCodePass M xfer roots conj keep positive d B c))
      B.base.Λ.ψ := by
  have h1 := (bundleCode_i_commutes M xfer roots conj keep positive d B c).passKron
    (CommutesPass.passOne (cX := (legHCarrier M bundleSort).pass c))
  have h2 := legChain_commutes ((legHCarrier M bundleSort).pass c) (objCodePass M xfer roots conj keep positive d B c)
    ((legMCarrier M bundleSort).pass c) (capConN_code M c (hpc := hpc))
    (liftHostPass_code M xfer roots conj keep positive d B c)
  rw [← hostVFull_eq_legChain M xfer roots conj keep positive d B] at h2
  have e : B.base.Λ.ψ = hostVFull pc cc (B.X.pass []) * (B.i ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false]) _ ℂ)) := rfl
  rw [e]
  exact h1.passComp h2

/-- **The insertion of the unit of `𝒪` is natural**, from `Vᵛ` to `𝒪 ⊗ Vᵛ`. -/
theorem onesInsH_code :
    CommutesPass (((shoreKindCharts M).strCarrier [false]).pass c) ((legHCarrier M bundleSort).pass c)
      (onesInsH M) := by
  rw [commutesPass_iff_block]
  intro a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  ext ⟨g, y⟩ y'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, onesInsH_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, tupCarrier_rowSum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz; simp [hz, Ne.symm hz]
  · simp

/-- **The lift carried past `Vᵛ` and cut at the place is natural for the coarse codes**, from `X^♮ ⊗ Vᵛ` to
`(𝒪 ⊗ Vᵛ) ⊗ X`. -/
theorem liftPastDual_code :
    CommutesPass (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
        (((shoreKindCharts M).strCarrier [false]).pass c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) (objCodePass M xfer roots conj keep positive d B c))
      (liftPastDual B.base) := by
  rw [liftPastDual_eq hpc]
  exact ((CommutesPass.passOne (cX := (bundleCodeCarrier M xfer roots conj keep positive d B).pass c)).passKron
    (onesInsH_code M c)).passComp (psi_code M xfer roots conj keep positive d B c)

end Code

section Loops

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts) (d : FineCodeData M.X S.charts.right S.charts.left)

/-- The matrices of the fine classes on the leg are the corners of the fine classes. -/
theorem classDiag_eq_fineCornerOf : ∀ b : Bool, classDiag M d b = fineCornerOf d b
  | false => funext fun φ => classDiag_false_eq M d φ
  | true => funext fun ψ => classDiag_true_eq M d ψ

/-- **The coordinate `ŵ` of the doubled wire as a vector of `V Vᵛ`**: the matrices of its two fine classes on the
leg, juxtaposed, and the cap of the two middle legs. -/
def loopVec (b : Bool) : Matrix (strType q [true, false]) (stringWire d (loopWord b)) ℂ :=
  capMidTF (q := q) * appendTF (q := q) * (classLeg M d b ⊗ₖ classLeg M d (!b)) *
    ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b)))

/-- **The vector of a coordinate is a map of carriers**, from the string `F_b F_{!b}` to `V Vᵛ`. -/
theorem loopVec_hom (b : Bool) :
    CodeFamily.Carrier.Hom (wordCarrier M d (loopWord b)) ((shoreKindCharts M).strCarrier [true, false])
      (loopVec M d b) := by
  have hw : wordCarrier M d (loopWord b) =
      (fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor (CodeFamily.Carrier.unitC (shoreFamily M))) := by
    simp only [loopWord, wordCarrier, objLetterCarrier, Bool.false_eq_true, ite_false]
  rw [hw]
  have h1 : CodeFamily.Carrier.Hom ((fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor
        (CodeFamily.Carrier.unitC (shoreFamily M)))) ((fineCarrier M d b).tensor (fineCarrier M d (!b)))
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b))) :=
    (CodeFamily.Carrier.Hom.id (fineCarrier M d b)).kron (CodeFamily.Carrier.hom_rightUnitor (fineCarrier M d (!b)))
  have h2 := (jmathLeg_hom M d b).kron (jmathLeg_hom M d (!b))
  have h3 : CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier [true, false]).tensor
        ((shoreKindCharts M).strCarrier [true, false]))
      ((shoreKindCharts M).strCarrier [true, false, true, false]) (appendTF (q := q)) :=
    appendMat_hom (shoreKindCharts M) [true, false] [true, false]
  have h4 : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier [true, false, true, false])
      ((shoreKindCharts M).strCarrier [true, false]) (capMidTF (q := q)) := capStr_hom M [true] [false] false
  unfold loopVec
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

/-- **The entries of the vector of a coordinate** are those of `ŵ = Q_ψ P_φ` (or `P_φ Q_ψ`). -/
theorem loopVec_apply (b : Bool) (w : strType q [true, false]) (z : stringWire d (loopWord b)) :
    loopVec M d b w z = loopHat d b z w.1 w.2.1 := by
  obtain ⟨i, j, u⟩ := w
  obtain ⟨ψ, φ, v⟩ := z
  have hcap : capMidTF (q := q) = ∑ c : Fin q, funMat (Corner.capIns (q := q) [true] [false] false c) :=
    Corner.capStr_eq_sum M [true] [false] false
  have hB : ∀ (K : Matrix (strType q [true, false] × strType q [true, false])
      (fineWire d b × (fineWire d (!b) × Unit)) ℂ) (z : strType q [true, false, true, false])
      (x : fineWire d b × (fineWire d (!b) × Unit)),
      (appendTF (q := q) * K) z x = K (strAppendEquiv (q := q) [true, false] [true, false] z) x := by
    intro K z x
    simp only [appendTF, appendMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hA : ∀ (y : strType q [true, false] × strType q [true, false]),
      ((classLeg M d b ⊗ₖ classLeg M d (!b)) *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (fineWire d (!b)))) y
          (ψ, φ, v) = classLeg M d b y.1 ψ * classLeg M d (!b) y.2 φ := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single (ψ, φ)]
    · simp [Matrix.kroneckerMap_apply, CodeFamily.Carrier.rightUnitorMat]
    · rintro ⟨ψ', φ'⟩ - hne
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply]
      by_cases h1 : ψ' = ψ
      · subst h1
        have h2 : φ' ≠ φ := fun h => hne (by rw [h])
        simp [h2, Ne.symm h2]
      · simp [h1]
    · simp
  have e : loopHat d b (ψ, φ, v) i j = ∑ c : Fin q, classDiag M d b ψ i c * classDiag M d (!b) φ c j := by
    simp only [loopHat, Matrix.mul_apply, classDiag_eq_fineCornerOf]
  rw [e, loopVec, Matrix.mul_assoc, Matrix.mul_assoc, hcap, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  erw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Corner.capIns (q := q) [true] [false] false c (i, j, u))]
  · erw [funMat_apply, if_pos rfl, one_mul, hB, hA]
    rfl
  · intro z _ hz
    erw [funMat_apply, if_neg hz, zero_mul]
  · simp

/-- The cap `Vᵛ V → ℂ` of the leg. -/
def capVecFT : Matrix Unit (strType q [false, true]) ℂ := legCapVec q

/-- The juxtapositions of strings used by the caps. -/
def appF_TF : Matrix (strType q [false, true, false]) (strType q [false] × strType q [true, false]) ℂ :=
  appendMat (q := q) [false] [true, false]

def appFT_F : Matrix (strType q [false, true, false]) (strType q [false, true] × strType q [false]) ℂ :=
  appendMat (q := q) [false, true] [false]

def appTF_T : Matrix (strType q [true, false, true]) (strType q [true, false] × strType q [true]) ℂ :=
  appendMat (q := q) [true, false] [true]

def appT_FT : Matrix (strType q [true, false, true]) (strType q [true] × strType q [false, true]) ℂ :=
  appendMat (q := q) [true] [false, true]

/-- **The cap of `Vᵛ` with the first leg of `V Vᵛ`**: `Vᵛ ⊗ (V Vᵛ) → Vᵛ`, a vector of `V Vᵛ` acting on `Vᵛ` from the
right. -/
def capRight : Matrix (strType q [false]) (strType q [false] × strType q [true, false]) ℂ :=
  CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
    (capVecFT (q := q) ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) * (appFT_F (q := q))ᴴ *
    appF_TF (q := q)

/-- **The cap of the second leg of `V Vᵛ` with `V`**: `(V Vᵛ) ⊗ V → V`, a vector of `V Vᵛ` acting on `V` from the
left. -/
def capLeft : Matrix (strType q [true]) (strType q [true, false] × strType q [true]) ℂ :=
  CodeFamily.Carrier.rightUnitorMat (strType q [true]) *
    ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capVecFT (q := q)) * (appT_FT (q := q))ᴴ *
    appTF_T (q := q)

theorem capRight_hom :
    CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier [false]).tensor ((shoreKindCharts M).strCarrier [true, false]))
      ((shoreKindCharts M).strCarrier [false]) (capRight (q := q)) := by
  have h1 := appendMat_hom (shoreKindCharts M) [false] [true, false]
  have h2 := (appendMat_hom (shoreKindCharts M) [false, true] [false]).adjoint
  have h3 := (legCap_hom M).kron (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [false]))
  have h4 := CodeFamily.Carrier.hom_unitor ((shoreKindCharts M).strCarrier [false])
  unfold capRight
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

theorem capLeft_hom :
    CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier [true, false]).tensor ((shoreKindCharts M).strCarrier [true]))
      ((shoreKindCharts M).strCarrier [true]) (capLeft (q := q)) := by
  have h1 := appendMat_hom (shoreKindCharts M) [true, false] [true]
  have h2 := (appendMat_hom (shoreKindCharts M) [true] [false, true]).adjoint
  have h3 := (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [true])).kron (legCap_hom M)
  have h4 := CodeFamily.Carrier.hom_rightUnitor ((shoreKindCharts M).strCarrier [true])
  unfold capLeft
  simp only [Matrix.mul_assoc]
  exact ((h1.comp h2).comp h3).comp h4

theorem mul_appendMat_apply {X : Type} (S S' : List Bool) (A : Matrix X (strType q (S ++ S')) ℂ) (x : X)
    (p : strType q S × strType q S') : (A * appendMat (q := q) S S') x p = A x ((strAppendEquiv S S').symm p) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((strAppendEquiv S S').symm p)]
  · simp [appendMat]
  · intro z _ hz
    simp only [appendMat, Matrix.of_apply]
    rw [if_neg (fun h => hz (by rw [← h, Equiv.symm_apply_apply])), mul_zero]
  · simp

theorem mul_appendMat_adj_apply {X : Type} (S S' : List Bool) (A : Matrix X (strType q S × strType q S') ℂ) (x : X)
    (z : strType q (S ++ S')) : (A * (appendMat (q := q) S S')ᴴ) x z = A x (strAppendEquiv S S' z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (strAppendEquiv S S' z)]
  · simp [appendMat]
  · intro v _ hv
    simp only [appendMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg (fun h => hv h.symm), star_zero, mul_zero]
  · simp

theorem capRight_apply (o : strType q [false]) (p : strType q [false] × strType q [true, false]) :
    capRight (q := q) o p = if p.1.1 = p.2.1 ∧ p.2.2.1 = o.1 then 1 else 0 := by
  obtain ⟨o, ⟨⟩⟩ := o
  obtain ⟨⟨c, ⟨⟩⟩, ⟨w₁, w₂, ⟨⟩⟩⟩ := p
  have e1 : (capRight (q := q)) (o, ()) ((c, ()), (w₁, (w₂, ()))) =
      ((CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
        (capVecFT (q := q) ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ))) * (appFT_F (q := q))ᴴ)
        (o, ()) ((strAppendEquiv (q := q) [false] [true, false]).symm ((c, ()), (w₁, (w₂, ())))) :=
    mul_appendMat_apply [false] [true, false] _ _ _
  have e2 : ((CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
        (capVecFT (q := q) ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ))) * (appFT_F (q := q))ᴴ)
        (o, ()) ((strAppendEquiv (q := q) [false] [true, false]).symm ((c, ()), (w₁, (w₂, ())))) =
      (CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
        (capVecFT (q := q) ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ))) (o, ())
        (strAppendEquiv (q := q) [false, true] [false]
          ((strAppendEquiv (q := q) [false] [true, false]).symm ((c, ()), (w₁, (w₂, ()))))) :=
    mul_appendMat_adj_apply [false, true] [false] _ _ _
  rw [e1, e2]
  show (CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
    (capVecFT (q := q) ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ))) (o, ()) ((c, (w₁, ())), (w₂, ())) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, CodeFamily.Carrier.leftUnitorMat,
    Matrix.of_apply, Matrix.kroneckerMap_apply, capVecFT, legCapVec, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : c = w₁ <;> by_cases h2 : w₂ = o <;> simp [h1, h2, Prod.ext_iff, eq_comm]
  all_goals first | done | (intro h; have := congrArg Prod.fst h; simp_all)

theorem capLeft_apply (o : strType q [true]) (p : strType q [true, false] × strType q [true]) :
    capLeft (q := q) o p = if p.1.1 = o.1 ∧ p.1.2.1 = p.2.1 then 1 else 0 := by
  obtain ⟨o, ⟨⟩⟩ := o
  obtain ⟨⟨w₁, w₂, ⟨⟩⟩, ⟨y, ⟨⟩⟩⟩ := p
  have e1 : (capLeft (q := q)) (o, ()) ((w₁, (w₂, ())), (y, ())) =
      ((CodeFamily.Carrier.rightUnitorMat (strType q [true]) *
        ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capVecFT (q := q))) * (appT_FT (q := q))ᴴ)
        (o, ()) ((strAppendEquiv (q := q) [true, false] [true]).symm ((w₁, (w₂, ())), (y, ()))) :=
    mul_appendMat_apply [true, false] [true] _ _ _
  have e2 : ((CodeFamily.Carrier.rightUnitorMat (strType q [true]) *
        ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capVecFT (q := q))) * (appT_FT (q := q))ᴴ)
        (o, ()) ((strAppendEquiv (q := q) [true, false] [true]).symm ((w₁, (w₂, ())), (y, ()))) =
      (CodeFamily.Carrier.rightUnitorMat (strType q [true]) *
        ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capVecFT (q := q))) (o, ())
        (strAppendEquiv (q := q) [true] [false, true]
          ((strAppendEquiv (q := q) [true, false] [true]).symm ((w₁, (w₂, ())), (y, ())))) :=
    mul_appendMat_adj_apply [true] [false, true] _ _ _
  rw [e1, e2]
  show (CodeFamily.Carrier.rightUnitorMat (strType q [true]) *
    ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capVecFT (q := q))) (o, ()) ((w₁, ()), (w₂, (y, ()))) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, CodeFamily.Carrier.rightUnitorMat,
    Matrix.of_apply, Matrix.kroneckerMap_apply, capVecFT, legCapVec, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : w₁ = o <;> by_cases h2 : w₂ = y <;> simp [h1, h2, Prod.ext_iff, eq_comm]
  all_goals first | done | (intro h; have := congrArg Prod.fst h; simp_all)

/-- **A coordinate of the doubled wire acting on `Vᵛ` from the right**: `e ⊗ w ↦ e ŵ`. -/
def loopActRight (b : Bool) : Matrix (strType q [false]) (strType q [false] × stringWire d (loopWord b)) ℂ :=
  capRight (q := q) * ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ loopVec M d b)

/-- **A coordinate of the doubled wire acting on `V` from the left**: `w ⊗ e ↦ ŵ e`. -/
def loopActLeft (b : Bool) : Matrix (strType q [true]) (stringWire d (loopWord b) × strType q [true]) ℂ :=
  capLeft (q := q) * (loopVec M d b ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

theorem loopActRight_hom (b : Bool) :
    CodeFamily.Carrier.Hom (((shoreKindCharts M).strCarrier [false]).tensor (wordCarrier M d (loopWord b)))
      ((shoreKindCharts M).strCarrier [false]) (loopActRight M d b) :=
  ((CodeFamily.Carrier.Hom.id _).kron (loopVec_hom M d b)).comp (capRight_hom M)

theorem loopActLeft_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((wordCarrier M d (loopWord b)).tensor ((shoreKindCharts M).strCarrier [true]))
      ((shoreKindCharts M).strCarrier [true]) (loopActLeft M d b) :=
  ((loopVec_hom M d b).kron (CodeFamily.Carrier.Hom.id _)).comp (capLeft_hom M)

theorem loopActRight_apply (b : Bool) (o : strType q [false]) (c : strType q [false]) (z : stringWire d (loopWord b)) :
    loopActRight M d b o (c, z) = loopHat d b z c.1 o.1 := by
  rw [loopActRight, Matrix.mul_apply, Finset.sum_eq_single
    ((c, ((c.1, (o.1, ())) : strType q [true, false])) : strType q [false] × strType q [true, false])]
  · rw [capRight_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos ⟨rfl, rfl⟩, if_pos rfl, one_mul, one_mul,
      loopVec_apply]
  · rintro ⟨c', w⟩ _ hne
    rw [capRight_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : c'.1 = w.1 ∧ w.2.1 = o.1
    · by_cases h2 : c' = c
      · exfalso; apply hne
        subst h2
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨w₁, w₂, u⟩ := w
        simp only at h1a h1b
        subst h1a; subst h1b; rfl
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  · simp

theorem loopActLeft_apply (b : Bool) (o : strType q [true]) (z : stringWire d (loopWord b)) (y : strType q [true]) :
    loopActLeft M d b o (z, y) = loopHat d b z o.1 y.1 := by
  rw [loopActLeft, Matrix.mul_apply, Finset.sum_eq_single
    ((((o.1, (y.1, ())) : strType q [true, false]), y) : strType q [true, false] × strType q [true])]
  · rw [capLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos ⟨rfl, rfl⟩, if_pos rfl, one_mul, mul_one,
      loopVec_apply]
  · rintro ⟨w, y'⟩ _ hne
    rw [capLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : w.1 = o.1 ∧ w.2.1 = y'.1
    · by_cases h2 : y' = y
      · exfalso; apply hne
        subst h2
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨w₁, w₂, u⟩ := w
        simp only at h1a h1b
        subst h1a; subst h1b; rfl
      · have h2' : y ≠ y' := fun h => h2 h.symm
        simp [h2, h2']
    · rw [if_neg h1]; simp
  · simp

/-- **The splitting of the string `𝖢 𝖢` into its two coordinates of `𝖢`.** -/
def pairSplitMat (b : Bool) : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
    (stringWire d (pairWord b)) ℂ :=
  CodeFamily.Carrier.assocMat (fineWire d b) (fineWire d (!b) × Unit) (stringWire d (loopWord b)) *
    ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      CodeFamily.Carrier.assocMat (fineWire d (!b)) Unit (stringWire d (loopWord b))) *
    ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ ((1 : Matrix (fineWire d (!b)) (fineWire d (!b)) ℂ) ⊗ₖ
      (CodeFamily.Carrier.leftUnitorMat (stringWire d (loopWord b)))ᴴ))

theorem pairSplitMat_hom (b : Bool) :
    CodeFamily.Carrier.Hom (wordCarrier M d (pairWord b))
      ((wordCarrier M d (loopWord b)).tensor (wordCarrier M d (loopWord b))) (pairSplitMat M d b) := by
  have hw : wordCarrier M d (loopWord b) =
      (fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor (CodeFamily.Carrier.unitC (shoreFamily M))) := by
    simp only [loopWord, wordCarrier, objLetterCarrier, Bool.false_eq_true, ite_false]
  have hp : wordCarrier M d (pairWord b) =
      (fineCarrier M d b).tensor ((fineCarrier M d (!b)).tensor (wordCarrier M d (loopWord b))) := by
    simp only [pairWord, loopWord, List.cons_append, List.nil_append, wordCarrier, objLetterCarrier,
      Bool.false_eq_true, ite_false]
  rw [hp]
  have h1 := (CodeFamily.Carrier.Hom.id (fineCarrier M d b)).kron ((CodeFamily.Carrier.Hom.id (fineCarrier M d (!b))).kron
    (CodeFamily.Carrier.hom_unitor (wordCarrier M d (loopWord b))).adjoint)
  have h2 := (CodeFamily.Carrier.Hom.id (fineCarrier M d b)).kron (CodeFamily.Carrier.Hom.assoc (fineCarrier M d (!b))
    (CodeFamily.Carrier.unitC (shoreFamily M)) (wordCarrier M d (loopWord b)))
  have h3 := CodeFamily.Carrier.Hom.assoc (fineCarrier M d b)
    ((fineCarrier M d (!b)).tensor (CodeFamily.Carrier.unitC (shoreFamily M))) (wordCarrier M d (loopWord b))
  rw [← hw] at h3
  unfold pairSplitMat
  rw [Matrix.mul_assoc]
  exact (h1.comp h2).comp h3

theorem pairSplit_cons (b : Bool) (z₁ : fineWire d b) (z₂ : fineWire d (!b)) (r : stringWire d (loopWord b)) :
    pairSplit d b ((z₁, (z₂, r)) : stringWire d (pairWord b)) = ((z₁, (z₂, ())), r) := rfl

theorem pairSplitMat_apply (b : Bool) (p : stringWire d (loopWord b) × stringWire d (loopWord b))
    (z : stringWire d (pairWord b)) : pairSplitMat M d b p z = if pairSplit d b z = p then 1 else 0 := by
  obtain ⟨⟨x₁, x₂, u₁⟩, r'⟩ := p
  obtain ⟨z₁, z₂, r⟩ := z
  rw [pairSplit_cons]
  simp only [pairSplitMat, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, CodeFamily.Carrier.leftUnitorMat,
    Matrix.of_apply, apply_ite star, star_one, star_zero, Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h1 : z₁ = x₁ <;> by_cases h2 : z₂ = x₂ <;> by_cases h3 : r = r' <;> simp [h1, h2, h3, eq_comm]
  all_goals first | done | rfl | exact fun h => by simp_all | simp_all

/-- The regrouping `(Vᵛ ⊗ 𝖢𝖢) ⊗ V → (Vᵛ ⊗ 𝖢) ⊗ (𝖢 ⊗ V)` along the splitting of `𝖢 𝖢`. -/
def pairRegroup (b : Bool) : Matrix ((strType q [false] × stringWire d (loopWord b)) ×
    (stringWire d (loopWord b) × strType q [true])) ((strType q [false] × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  (CodeFamily.Carrier.assocMat (strType q [false] × stringWire d (loopWord b)) (stringWire d (loopWord b))
      (strType q [true]))ᴴ *
    (CodeFamily.Carrier.assocMat (strType q [false]) (stringWire d (loopWord b)) (stringWire d (loopWord b)) ⊗ₖ
      (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *
    (((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ pairSplitMat M d b) ⊗ₖ
      (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

theorem pairRegroup_apply (b : Bool) (r : (strType q [false] × stringWire d (loopWord b)) ×
    (stringWire d (loopWord b) × strType q [true])) (x : (strType q [false] × stringWire d (pairWord b)) ×
      strType q [true]) :
    pairRegroup M d b r x =
      if r = ((x.1.1, (pairSplit d b x.1.2).1), ((pairSplit d b x.1.2).2, x.2)) then 1 else 0 := by
  obtain ⟨⟨c', w₁⟩, ⟨w₂, y'⟩⟩ := r
  obtain ⟨⟨c, z⟩, y⟩ := x
  simp only [pairRegroup, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, CodeFamily.Carrier.assocMat, Matrix.of_apply, pairSplitMat_apply, apply_ite star,
    star_one, star_zero, Prod.mk.injEq, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h1 : c' = c <;> by_cases h2 : w₁ = (pairSplit d b z).1 <;> by_cases h3 : w₂ = (pairSplit d b z).2 <;>
    by_cases h4 : y' = y <;> simp [h1, h2, h3, h4, eq_comm, Prod.ext_iff]
  all_goals first | done | rfl | simp_all

theorem pairRegroup_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((((shoreKindCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b))).tensor
        ((shoreKindCharts M).strCarrier [true]))
      ((((shoreKindCharts M).strCarrier [false]).tensor (wordCarrier M d (loopWord b))).tensor
        ((wordCarrier M d (loopWord b)).tensor ((shoreKindCharts M).strCarrier [true])))
      (pairRegroup M d b) := by
  have h1 := ((CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [false])).kron (pairSplitMat_hom M d b)).kron
    (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [true]))
  have h2 := (CodeFamily.Carrier.Hom.assoc ((shoreKindCharts M).strCarrier [false]) (wordCarrier M d (loopWord b))
    (wordCarrier M d (loopWord b))).kron (CodeFamily.Carrier.Hom.id ((shoreKindCharts M).strCarrier [true]))
  have h3 := (CodeFamily.Carrier.Hom.assoc (((shoreKindCharts M).strCarrier [false]).tensor
    (wordCarrier M d (loopWord b))) (wordCarrier M d (loopWord b)) ((shoreKindCharts M).strCarrier [true])).adjoint
  unfold pairRegroup
  simp only [Matrix.mul_assoc]
  exact (h1.comp h2).comp h3

/-- **A pair of coordinates of the doubled wire acting on `Vᵛ V`**: the first on `Vᵛ` from the right, the second on
`V` from the left. -/
def pairAct0 (b : Bool) : Matrix (strType q [false] × strType q [true])
    ((strType q [false] × stringWire d (pairWord b)) × strType q [true]) ℂ :=
  (loopActRight M d b ⊗ₖ loopActLeft M d b) * pairRegroup M d b

theorem pairAct0_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((((shoreKindCharts M).strCarrier [false]).tensor (wordCarrier M d (pairWord b))).tensor
        ((shoreKindCharts M).strCarrier [true]))
      (((shoreKindCharts M).strCarrier [false]).tensor ((shoreKindCharts M).strCarrier [true])) (pairAct0 M d b) :=
  (pairRegroup_hom M d b).comp ((loopActRight_hom M d b).kron (loopActLeft_hom M d b))

theorem pairAct0_apply (b : Bool) (o : strType q [false] × strType q [true])
    (x : (strType q [false] × stringWire d (pairWord b)) × strType q [true]) :
    pairAct0 M d b o x = loopHat d b (pairSplit d b x.1.2).1 x.1.1.1 o.1.1 *
      loopHat d b (pairSplit d b x.1.2).2 o.2.1 x.2.1 := by
  rw [pairAct0, Matrix.mul_apply, Finset.sum_eq_single
    ((x.1.1, (pairSplit d b x.1.2).1), ((pairSplit d b x.1.2).2, x.2))]
  · rw [pairRegroup_apply, if_pos rfl, mul_one, Matrix.kroneckerMap_apply, loopActRight_apply, loopActLeft_apply]
  · intro r _ hr
    rw [pairRegroup_apply, if_neg hr, mul_zero]
  · simp

end Loops

section Entries

variable {q : ℕ} {X : Type} [Fintype X]

theorem appendMat_mul_apply (S S' : List Bool) (A : Matrix (strType q S × strType q S') X ℂ)
    (y : strType q (S ++ S')) (x : X) : (appendMat (q := q) S S' * A) y x = A (strAppendEquiv S S' y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (strAppendEquiv S S' y)]
  · simp [appendMat]
  · intro v _ hv
    simp only [appendMat, Matrix.of_apply]
    rw [if_neg (fun h => hv h.symm), zero_mul]
  · simp

theorem mul_one_kron_appendAdj_apply {L : Type} [Fintype L] [DecidableEq L] (S S' : List Bool)
    (A : Matrix X (L × (strType q S × strType q S')) ℂ) (x : X) (l : L) (y : strType q (S ++ S')) :
    (A * ((1 : Matrix L L ℂ) ⊗ₖ (appendMat (q := q) S S')ᴴ)) x (l, y) = A x (l, strAppendEquiv S S' y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, strAppendEquiv S S' y)]
  · simp [appendMat, Matrix.kroneckerMap_apply]
  · rintro ⟨l', v⟩ _ hv
    simp only [appendMat, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : l' = l
    · subst h1
      have h2 : ¬ strAppendEquiv S S' y = v := fun h => hv (by rw [h])
      simp [h2]
    · simp [h1]
  · simp

theorem sum_strType_one (b : Bool) (f : strType q [b] → ℂ) : ∑ c, f c = ∑ c : Fin q, f (c, ()) :=
  (Fintype.sum_equiv (legEquiv b) _ _ fun _ => rfl).symm

end Entries

section Natural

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The counit of `𝒪` beside `Vᵛ`**: `e_g ⊗ v ↦ v`. -/
def onesCutH : Matrix (strType q [false]) (G × strType q [false]) ℂ :=
  CodeFamily.Carrier.leftUnitorMat (strType q [false]) *
    (CodeFamily.Carrier.onesRow G ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ))

theorem onesCutH_apply (y : strType q [false]) (h : G × strType q [false]) :
    onesCutH M y h = if h.2 = y then 1 else 0 := by
  obtain ⟨g, v⟩ := h
  simp [onesCutH, Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, CodeFamily.Carrier.onesRow,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  split_ifs <;> simp

theorem onesCutH_hom :
    CodeFamily.Carrier.Hom (legHCarrier M bundleSort) ((shoreKindCharts M).strCarrier [false]) (onesCutH M) :=
  ((CodeFamily.Carrier.hom_counit _ (tupCarrier_rowUnit bundleSort)).kron (CodeFamily.Carrier.Hom.id _)).comp
    (CodeFamily.Carrier.hom_unitor _)

theorem commutesPass_of_hom {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {A : (shoreFamily M).Carrier Y} {B : (shoreFamily M).Carrier Z} {f : Matrix Z Y ℂ}
    (h : CodeFamily.Carrier.Hom A B f) (c : Bool) : CommutesPass (A.pass c) (B.pass c) f :=
  (commutesPass_iff_block _ _ _).2 (h c)

variable (hpc : IsPlace M bundleSort pc) (b : Bool)

local notation "BB" => pairLoopsBundle M xfer roots conj keep positive d hpc b

/-- The juxtaposition `Vᵛ ⊗ V → Vᵛ V`. -/
def appFT : Matrix (strType q [false, true]) (strType q [false] × strType q [true]) ℂ := appendMat (q := q) [false] [true]

/-- The inclusion of the object of the bundle into its string `𝖢 𝖢`. -/
def pairIncl : Matrix (stringWire d (pairWord b)) (BB).X.Xo ℂ := (BB).X.incl

/-- The lift of the object carried past `Vᵛ` and cut at the place, on the space of the bundle. -/
def pairPastDual : Matrix ((G × strType q [false]) × (BB).X.Xo) ((BB).L × strType q [false]) ℂ :=
  liftPastDual (BB).base

/-- **The action of a pair of loops on `Vᵛ V`, read on the object** (the bare action at the place). -/
def pairObjAct : Matrix (strType q [false] × strType q [true])
    (((G × strType q [false]) × (BB).X.Xo) × strType q [true]) ℂ :=
  pairAct0 M d b * ((onesCutH M ⊗ₖ pairIncl M xfer roots conj keep positive d hpc b) ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))

/-- **The action `υ_J` on the string `Vᵛ V`**: the lift carried past `Vᵛ`, cut at the place, the pairs acting on the
two letters, and the lists read by `𝟙^*`; read on the coordinates of the string. -/
def bundlePairStr : Matrix (strType q [false, true]) ((BB).L × strType q [false, true]) ℂ :=
  appFT (q := q) * pairObjAct M xfer roots conj keep positive d hpc b *
    (pairPastDual M xfer roots conj keep positive d hpc b ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *
    CodeFamily.Carrier.assocMat (BB).L (strType q [false]) (strType q [true]) *
    ((1 : Matrix (BB).L (BB).L ℂ) ⊗ₖ (appFT (q := q))ᴴ)

theorem bundlePairStr_commutes (c : Bool) :
    CommutesPass (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
        (((shoreKindCharts M).strCarrier [false, true]).pass c))
      (((shoreKindCharts M).strCarrier [false, true]).pass c) (bundlePairStr M xfer roots conj keep positive d hpc b) := by
  set pL := (bundleCodeCarrier M xfer roots conj keep positive d BB).pass c with hpL
  set pF := ((shoreKindCharts M).strCarrier [false]).pass c
  set pT := ((shoreKindCharts M).strCarrier [true]).pass c
  set pFT := ((shoreKindCharts M).strCarrier [false, true]).pass c
  set pH := (legHCarrier M bundleSort).pass c
  set pX := objCodePass M xfer roots conj keep positive d BB c
  have hX : CommutesPass pX ((wordCarrier M d (pairWord b)).pass c) (pairIncl M xfer roots conj keep positive d hpc b) :=
    commutesPass_dispCompress _ _ (BB).X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc (BB).X c)
  have hA : CommutesPass (successiveCarrierPassage pF pT) pFT (appFT (q := q)) :=
    commutesPass_of_hom M (appendMat_hom (shoreKindCharts M) [false] [true]) c
  have hAd : CommutesPass pFT (successiveCarrierPassage pF pT) (appFT (q := q))ᴴ :=
    commutesPass_of_hom M (appendMat_hom (shoreKindCharts M) [false] [true]).adjoint c
  have a1 : CommutesPass (successiveCarrierPassage pL pFT) (successiveCarrierPassage pL (successiveCarrierPassage pF pT))
      ((1 : Matrix (BB).L (BB).L ℂ) ⊗ₖ (appFT (q := q))ᴴ) := (CommutesPass.passOne (cX := pL)).passKron hAd
  have a2 : CommutesPass (successiveCarrierPassage pL (successiveCarrierPassage pF pT))
      (successiveCarrierPassage (successiveCarrierPassage pL pF) pT)
      (CodeFamily.Carrier.assocMat (BB).L (strType q [false]) (strType q [true])) := commutesPass_assoc pL pF pT
  have a3 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pL pF) pT)
      (successiveCarrierPassage (successiveCarrierPassage pH pX) pT)
      (pairPastDual M xfer roots conj keep positive d hpc b ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) :=
    (liftPastDual_code M xfer roots conj keep positive d BB c).passKron (CommutesPass.passOne (cX := pT))
  have h0 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pF ((wordCarrier M d (pairWord b)).pass c))
      pT) (successiveCarrierPassage pF pT) (pairAct0 M d b) := commutesPass_of_hom M (pairAct0_hom M d b) c
  have hcut : CommutesPass pH pF (onesCutH M) := commutesPass_of_hom M (onesCutH_hom M) c
  have a4 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage pH pX) pT)
      (successiveCarrierPassage pF pT) (pairObjAct M xfer roots conj keep positive d hpc b) :=
    ((hcut.passKron hX).passKron (CommutesPass.passOne (cX := pT))).passComp h0
  unfold bundlePairStr
  exact a1.passComp (a2.passComp (a3.passComp (a4.passComp hA)))

theorem appFT_mul_apply {X : Type} [Fintype X] (A : Matrix (strType q [false] × strType q [true]) X ℂ)
    (o : strType q [false, true]) (x : X) : (appFT (q := q) * A) o x = A ((o.1, ()), (o.2.1, ())) x :=
  appendMat_mul_apply [false] [true] A o x

theorem mul_appFT_adj_apply {X L : Type} [Fintype X] [Fintype L] [DecidableEq L]
    (A : Matrix X (L × (strType q [false] × strType q [true])) ℂ) (x : X) (l : L) (y : strType q [false, true]) :
    (A * ((1 : Matrix L L ℂ) ⊗ₖ (appFT (q := q))ᴴ)) x (l, y) = A x (l, ((y.1, ()), (y.2.1, ()))) :=
  mul_one_kron_appendAdj_apply [false] [true] A x l y

theorem pairObjAct_apply (v : strType q [false] × strType q [true]) (h : G × strType q [false]) (x : (BB).X.Xo)
    (t : strType q [true]) :
    pairObjAct M xfer roots conj keep positive d hpc b v ((h, x), t) =
      ∑ z, pairIncl M xfer roots conj keep positive d hpc b z x *
        (loopHat d b (pairSplit d b z).1 h.2.1 v.1.1 * loopHat d b (pairSplit d b z).2 v.2.1 t.1) := by
  rw [pairObjAct, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, onesCutH_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single h.2]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [if_pos rfl, pairAct0_apply]
    ring
  · intro c _ hc
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg (Ne.symm hc)]
  · simp

/-- **The action on the string is `υ_J` read on the string**, before the scale. -/
theorem bundlePairStr_apply (o : strType q [false, true]) (l : (BB).L) (y : strType q [false, true]) :
    bundlePairStr M xfer roots conj keep positive d hpc b o (l, y) =
      liftPairAct (BB).base (pairHatAct d b (BB).X.incl) (o.1, o.2.1) (l, (y.1, y.2.1)) := by
  rw [bundlePairStr, mul_appFT_adj_apply, CodeFamily.Carrier.mul_assocMat_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, appFT_mul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [liftPairAct, Matrix.of_apply, pairHatAct, pairObjAct_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sum_strType_one]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  rw [pairObjAct_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [pairPastDual, pairIncl]
  ring

variable (q) in
/-- The doubled wire `Fin q × Fin q` as the string of legs `Vᵛ V`. -/
def doubledLegEquiv : Fin q × Fin q ≃ strType q [false, true] where
  toFun p := (p.1, (p.2, ()))
  invFun p := (p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The action `υ_J` of the bundle of `J` (`b = true`) or `J′` (`b = false`) read on the string `Vᵛ V`**
(Lemma 15.68): `bundlePairAct` on the coordinates `strType q [false, true]` of the doubled wire. -/
def bundlePairActStr : Matrix (strType q [false, true]) ((BB).L × strType q [false, true]) ℂ :=
  (bundlePairAct M xfer roots conj keep positive d hpc b).submatrix (doubledLegEquiv q).symm
    (Prod.map id (doubledLegEquiv q).symm)

theorem bundlePairActStr_eq :
    bundlePairActStr M xfer roots conj keep positive d hpc b =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ •
        bundlePairStr M xfer roots conj keep positive d hpc b := by
  ext o ⟨l, y⟩
  rw [Matrix.smul_apply, bundlePairStr_apply]
  rfl

/-- **Lemma 15.68, the action of the bundles of `J` and `J′` commutes with the passages of the coarse classes**, on
the string `Vᵛ V`: for every coarse code `c`, the slices of `υ_J` are natural for the passage of `c` through `Vᵛ V`,
with line the passage of `c` through the bundle. -/
theorem bundlePairAct_natural_coarse_str (c : Bool) :
    SymPlGH.Even.Record.PassReaderNatural (((shoreKindCharts M).strCarrier [false, true]).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
      (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b)) := by
  have h := (bundlePairStr_commutes M xfer roots conj keep positive d hpc b c).passSmul
    (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹
  rw [← bundlePairActStr_eq] at h
  have h' : SymPlGH.Evaluation.Odd.Record.OnePassHom
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
        (((shoreKindCharts M).strCarrier [false, true]).pass c))
      (((shoreKindCharts M).strCarrier [false, true]).pass c) (bundlePairActStr M xfer roots conj keep positive d hpc b) :=
    (commutesPass_iff_block _ _ _).1 h
  exact SymPlGH.Evaluation.Odd.Codes.passReaderNatural_of_onePassHom h'

/-- **Lemma 15.68, coarse naturality on the doubled wire** `Fin q × Fin q`. -/
theorem bundlePairAct_natural_coarse_wire (c : Bool) :
    SymPlGH.Even.Record.PassReaderNatural
      (reindexCarrierPassage (doubledLegEquiv q) (((shoreKindCharts M).strCarrier [false, true]).pass c))
      ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
      (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b)) := by
  have h := SymPlGH.Evaluation.Odd.Codes.PassReaderNatural.reindex_letter
    (bundlePairAct_natural_coarse_str M xfer roots conj keep positive d hpc b c) (doubledLegEquiv q)
  convert h using 1
  funext x
  ext i j
  simp only [placeSlice, bundlePairActStr, Matrix.submatrix_apply, Prod.map_apply, id, Equiv.symm_apply_apply]

/-- **Lemma 15.68, the action `υ_J` is natural for the coarse codes of the joint family** of Lemma 15.67 (the
bundles of Part C): for every coarse code `s`, the slices of `υ_J` on the string `Vᵛ V` are natural for the passage of
`s` through `Vᵛ V` as a carrier of the joint family and for its passage through the bundle of `J`. -/
theorem bundlePairAct_natural_coarse (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (s : Bool) :
    SymPlGH.Even.Record.PassReaderNatural
      ((jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [false, true]).pass (Sum.inl s))
      ((jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).T (Sum.inl s)
        (Sum.inr (Sum.inr (Sum.inr true))))
      (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc true)) :=
  bundlePairAct_natural_coarse_str M xfer roots conj keep positive d hpc true s

end Natural

section Transfer

open SymPlGH.Evaluation.Odd.Codes (FrobCode)

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **An action read along a unitary of the strand**: every slice conjugated, `ρ'_h = Wᴴ ρ_h W`. -/
def conjPlace (W : Matrix Y Y ℂ) (ρ : Matrix Y (H × Y) ℂ) : Matrix Y (H × Y) ℂ :=
  Matrix.of fun y p => (Wᴴ * placeSlice ρ p.1 * W) y p.2

theorem placeSlice_conjPlace (W : Matrix Y Y ℂ) (ρ : Matrix Y (H × Y) ℂ) (h : H) :
    placeSlice (conjPlace W ρ) h = Wᴴ * placeSlice ρ h * W := rfl

variable {W : Matrix Y Y ℂ}

/-- **The unit clause is kept along a unitary.** -/
theorem conjPlace_unit (hW : Wᴴ * W = 1) {η : H → ℂ} {ρ : Matrix Y (H × Y) ℂ}
    (h : ∑ x, η x • placeSlice ρ x = 1) : ∑ x, η x • placeSlice (conjPlace W ρ) x = 1 := by
  simp only [placeSlice_conjPlace]
  have e : Wᴴ * (∑ x, η x • placeSlice ρ x) * W = 1 := by rw [h, Matrix.mul_one, hW]
  rw [← e, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The product clause is kept along a unitary.** -/
theorem conjPlace_mul (hW : W * Wᴴ = 1) {m : Matrix H (H × H) ℂ} {ρ : Matrix Y (H × Y) ℂ}
    (h : ∀ x x', placeSlice ρ x * placeSlice ρ x' = ∑ g, m g (x, x') • placeSlice ρ g) (x x' : H) :
    placeSlice (conjPlace W ρ) x * placeSlice (conjPlace W ρ) x' = ∑ g, m g (x, x') • placeSlice (conjPlace W ρ) g := by
  simp only [placeSlice_conjPlace]
  calc Wᴴ * placeSlice ρ x * W * (Wᴴ * placeSlice ρ x' * W)
      = Wᴴ * placeSlice ρ x * (W * Wᴴ) * placeSlice ρ x' * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (placeSlice ρ x * placeSlice ρ x') * W := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The dagger clause is kept along a unitary.** -/
theorem conjPlace_dagger {cup : H → H → ℂ} {ρ : Matrix Y (H × Y) ℂ}
    (h : ∀ x, (placeSlice ρ x)ᴴ = ∑ c, cup x c • placeSlice ρ c) (x : H) :
    (placeSlice (conjPlace W ρ) x)ᴴ = ∑ c, cup x c • placeSlice (conjPlace W ρ) c := by
  simp only [placeSlice_conjPlace]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h,
    ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **A natural dagger action is kept along a unitary.** -/
theorem conjPlace_placeAction (K : FrobCode) {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ)
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) : K.PlaceAction (conjPlace W ρ) where
  mul := conjPlace_mul hW' hρ.mul
  unit := conjPlace_unit hW hρ.unit
  dagger := conjPlace_dagger hρ.dagger

/-- **Naturality is kept along a unitary**: an action natural for a passage `P` is, read along `W`, natural for every
passage `P'` whose blocks are those of `P` conjugated by `W`, with the same line. -/
theorem conjPlace_natural {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {P P' : Matrix (Y × U) (U × Y) ℂ} {line : Matrix (Z × U) (U × Z) ℂ} {ρ : Matrix Y (Z × Y) ℂ}
    (h : SymPlGH.Even.Record.PassReaderNatural P line (placeSlice ρ)) (hW : W * Wᴴ = 1)
    (hP : ∀ a c, passageBlock P' a c = Wᴴ * passageBlock P a c * W) :
    SymPlGH.Even.Record.PassReaderNatural P' line (placeSlice (conjPlace W ρ)) :=
  SymPlGH.Evaluation.Odd.Codes.PassReaderNatural.conjAct h hW hP

end Transfer

section Second

open SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-! ### The letters of the second wire -/

/-- **The first letter `l(R, 1)` of the second pair has the leg `Vᵛ`**: its kept grade is `N − 1`. -/
theorem keptLeg_pairOne_first :
    keptLeg (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)) = false := by
  have hm : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)).1 = ((-1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_one]
  unfold keptLeg
  rw [hm]
  obtain ⟨n, hn⟩ : ∃ n, period = n + 1 := ⟨period - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero
    (NeZero.ne period))).symm⟩
  subst hn
  rw [ZMod.val_neg_one]
  simp

/-- **The second letter `l(R, −1)` of the second pair has the leg `V`**, for `2 < N`: its kept grade is `1`. -/
theorem keptLeg_pairOne_second (hper : 2 < period) :
    keptLeg (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)) = true := by
  have hm : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)).1 = ((1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_negOne, neg_neg]
  unfold keptLeg
  rw [hm, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have : (1 : ℕ) ≠ period - 1 := by omega
  simp [this]

/-- **The two letters of the second pair are `l(R, 1) l(R, −1)`.** -/
theorem chargedPair_one :
    chargedPair period 1 = [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne] := rfl

/-! ### The doubled wire read along the source -/

/-- **The normalized source on the doubled wire**: `Vᵛ V` read along the conjugate of `H / √q` on `Vᵛ` and along
`H / √q` on `V` (the source identification of Step 9). -/
def legSourcePair : Matrix (strType q [false, true]) (strType q [false, true]) ℂ :=
  (legSource (D := D) false ⊗ₖ legSource (D := D) true).submatrix (doubledLegEquiv q).symm (doubledLegEquiv q).symm

theorem legSourcePair_eq_kron :
    legSourcePair (D := D) =
      legSource (D := D) false ⊗ₖ (legSource (D := D) true ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) := by
  ext ⟨a, b, u⟩ ⟨a', b', u'⟩
  cases u; cases u'
  simp [legSourcePair, Matrix.kroneckerMap_apply, doubledLegEquiv]

include M in
theorem legSourcePair_unitary :
    (legSourcePair (D := D))ᴴ * legSourcePair (D := D) = 1 ∧ legSourcePair (D := D) * (legSourcePair (D := D))ᴴ = 1 := by
  obtain ⟨a1, a2⟩ := legSource_unitary M false
  obtain ⟨b1, b2⟩ := legSource_unitary M true
  unfold legSourcePair
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a1, a2, b1, b2,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

/-- **The right carriers of the second pair**: `V_(R,1) V_(R,−1)`, the right carriers of the mirror shore at the legs
`Vᵛ`, `V`. -/
def rightPairCarrier : (shoreFamily M).Carrier (strType q [false, true]) :=
  (rightLeg M false).tensor ((rightLeg M true).tensor (CodeFamily.Carrier.unitC (shoreFamily M)))

/-- **The source carries the right carriers of the second pair to the doubled wire.** -/
theorem rightPair_hom :
    CodeFamily.Carrier.Hom (rightPairCarrier M) ((shoreKindCharts M).strCarrier [false, true])
      (legSourcePair (D := D)) := by
  rw [legSourcePair_eq_kron]
  exact (shore_V_hom_kept M false).kron ((shore_V_hom_kept M true).kron (CodeFamily.Carrier.Hom.id _))

/-- The blocks of the passages through the right carriers of the second pair are those through the doubled wire,
conjugated by the source. -/
theorem rightPair_block (c : Bool) (a b : (shoreFamily M).X c) :
    passageBlock ((rightPairCarrier M).pass c) a b =
      (legSourcePair (D := D))ᴴ * passageBlock (((shoreKindCharts M).strCarrier [false, true]).pass c) a b *
        legSourcePair (D := D) := by
  have h := rightPair_hom M c a b
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, (legSourcePair_unitary M).1, Matrix.one_mul]

/-- **The right carriers of the grades of the second pair are the right carriers of the mirror shore at `Vᵛ`, `V`**,
for `2 < N`. -/
theorem shore_V_pass_pairOne (hper : 2 < period) (s : Bool) :
    (S.V (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
        (Charged.isKeptD_one period true)).1).pass s = (rightLeg M false).pass s ∧
      (S.V (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
        (Charged.isKeptD_negOne period true)).1).pass s = (rightLeg M true).pass s := by
  refine ⟨?_, ?_⟩
  · rw [shore_V_pass_kept M, keptLeg_pairOne_first]
  · rw [shore_V_pass_kept M, keptLeg_pairOne_second hper]

/-! ### The action at the two wires -/

/-- The bundle acting at the wire `j`: `J` at the first, `J′` at the second. -/
abbrev pairAtSort (j : Fin 2) : Bool := decide (j = 0)

/-- **The action at the two wires of the pair** (Lemma 15.68): the action `υ_J` of `J` on `Vᵛ V` at the first wire,
and at the second the action `υ_{J′}` read along the normalized source of the right carriers. -/
def bundlePairActAt : (j : Fin 2) → Matrix (strType q [false, true])
    ((pairLoopsBundle M xfer roots conj keep positive d hpc (pairAtSort j)).L × strType q [false, true]) ℂ
  | 0 => bundlePairActStr M xfer roots conj keep positive d hpc true
  | 1 => conjPlace (legSourcePair (D := D)) (bundlePairActStr M xfer roots conj keep positive d hpc false)

/-- The carriers of the two wires: the doubled wire, and the right carriers of the second pair. -/
def pairAtCarrier : Fin 2 → (shoreFamily M).Carrier (strType q [false, true])
  | 0 => (shoreKindCharts M).strCarrier [false, true]
  | 1 => rightPairCarrier M

/-- **The action of the bundles on the string `Vᵛ V` has the unit clause.** -/
theorem bundlePairActStr_unit (b : Bool) :
    ∑ h, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.η h () •
      placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) h = 1 := by
  have h := bundlePairAct_unit M xfer roots conj keep positive d hpc b
  ext i k
  have hk := congrFun (congrFun h ((doubledLegEquiv q).symm i)) ((doubledLegEquiv q).symm k)
  simp only [Matrix.sum_apply, Matrix.smul_apply] at hk ⊢
  refine (Eq.trans (Finset.sum_congr rfl fun x _ => rfl) hk).trans ?_
  simp only [Matrix.one_apply, (doubledLegEquiv q).symm.injective.eq_iff]

/-- **The action at the two wires has the unit clause** (Lemma 15.68). -/
theorem bundlePairActAt_unit (j : Fin 2) :
    ∑ h, (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.η h () •
      placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) h = 1 := by
  match j with
  | 0 => exact bundlePairActStr_unit M xfer roots conj keep positive d hpc true
  | 1 => exact (conjPlace_unit (legSourcePair_unitary M).1
      (bundlePairActStr_unit M xfer roots conj keep positive d hpc false))

/-- **The product clause at the two wires, from the product clause at the bundles.** -/
theorem bundlePairActAt_mul
    (hmul : ∀ b x x', placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) x *
      placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) x' =
        ∑ g, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.m g (x, x') •
          placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) g) (j : Fin 2) :
    ∀ x x' : (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.H,
    placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) x *
      placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) x' =
        ∑ g, (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.m g (x, x') •
          placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) g := by
  match j with
  | 0 => exact hmul true
  | 1 => exact conjPlace_mul (legSourcePair_unitary M).2 (hmul false)

/-- **The dagger clause at the two wires, from the dagger clause at the bundles.** -/
theorem bundlePairActAt_dagger
    (hdag : ∀ b x, (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) x)ᴴ =
      ∑ c, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.cup x c •
        placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b) c) (j : Fin 2) :
    ∀ x : (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.H,
    (placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) x)ᴴ =
      ∑ c, (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.cup x c •
        placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j) c := by
  match j with
  | 0 => exact hdag true
  | 1 => exact conjPlace_dagger (hdag false)

/-- **The action at the two wires is a natural dagger action**, when the actions at the bundles are. -/
theorem bundlePairActAt_placeAction
    (hb : ∀ b, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.PlaceAction
      (bundlePairActStr M xfer roots conj keep positive d hpc b)) (j : Fin 2) :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc (pairAtSort j)).code.PlaceAction
      (bundlePairActAt M xfer roots conj keep positive d hpc j) := by
  match j with
  | 0 => exact hb true
  | 1 => exact conjPlace_placeAction _ (hb false) (legSourcePair_unitary M).1 (legSourcePair_unitary M).2

/-- **The action at the two wires is natural for the coarse codes** (Lemma 15.68): at the first wire through the
doubled wire, at the second through the right carriers of the second pair. -/
theorem bundlePairActAt_natural_coarse (j : Fin 2) (c : Bool) :
    SymPlGH.Even.Record.PassReaderNatural ((pairAtCarrier M j).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d
        (pairLoopsBundle M xfer roots conj keep positive d hpc (pairAtSort j))).pass c)
      (placeSlice (bundlePairActAt M xfer roots conj keep positive d hpc j)) := by
  match j with
  | 0 => exact bundlePairAct_natural_coarse_str M xfer roots conj keep positive d hpc true c
  | 1 => exact (conjPlace_natural (bundlePairAct_natural_coarse_str M xfer roots conj keep positive d hpc false c)
      (legSourcePair_unitary M).2 (rightPair_block M c))

include M in
/-- **Naturality at the second wire from naturality at the bundle `J′`**, for any further passage: an action natural
for a passage through the doubled wire is, read along the source, natural for every passage whose blocks are the
conjugates by the source (the passages through the right carriers of the second pair). -/
theorem bundlePairActAt_natural_of {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {Pd Pr : Matrix (strType q [false, true] × U) (U × strType q [false, true]) ℂ}
    {line : Matrix (Z × U) (U × Z) ℂ} {ρ : Matrix (strType q [false, true]) (Z × strType q [false, true]) ℂ}
    (h : SymPlGH.Even.Record.PassReaderNatural Pd line (placeSlice ρ))
    (hP : ∀ a c, passageBlock Pr a c = (legSourcePair (D := D))ᴴ * passageBlock Pd a c * legSourcePair (D := D)) :
    SymPlGH.Even.Record.PassReaderNatural Pr line (placeSlice (conjPlace (legSourcePair (D := D)) ρ)) :=
  conjPlace_natural h (legSourcePair_unitary M).2 hP

end Second

end SymPlGH.Paper.Section15Steps
