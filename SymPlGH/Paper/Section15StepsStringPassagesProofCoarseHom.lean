module

public import SymPlGH.Paper.Section15StepsStringPassagesProofFine
public import SymPlGH.Paper.Section15StepsShoreChartsMembers
public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier
public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemmas 15.38–15.39 (7g, 7h): the passage of the fine classes through a string commutes with the
# passages of the coarse classes

A passage `u` of the fine classes of rows `D` through a string `T` of legs, supported on the diagonal block `B_R` of the
passage of the coarse classes of columns at the reference class (the string returning to the place at a single
number), commutes with the passages of both coarse label wires: `u` is a map of carriers `D T → T D`. Both passages
keep `B_R`; compressed to the range of `B_R` they are unitary passages, the shared seed is a common transparent vector,
and the five-wire lemma gives the half-braid of the coarse passage of `D`, the coarse passage of `T` and `u`.

* `passageBlock_restrict`: the blocks of a passage restricted through an isometry `J` are `J^* B J`.
* `restrict_magic_of_comm`, `restrict_magic_of_onRange`: the restrictions are passages with blocks that are
  orthogonal projections.
* `ProbeHalfBraid.unrestrict`: the half-braid of the restrictions gives the half-braid of the passages.
* `commutesPass_of_braid`: a half-braid of `C`, `U`, `V` makes `V` a map of the successive passages.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- The blocks of a passage restricted through `J` are `J^* B J`. -/
theorem passageBlock_restrict (J : Matrix X Y ℂ) (V : Matrix (X × A) (A × X) ℂ) (a b : A) :
    passageBlock (restrictBetweenCurrentCharts J J V) a b = Jᴴ * passageBlock V a b * J := by
  have e : restrictBetweenCurrentCharts J J V =
      (Jᴴ ⊗ₖ (1 : Matrix A A ℂ)) * V * ((1 : Matrix A A ℂ) ⊗ₖ J) := by
    rw [restrictBetweenCurrentCharts, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  rw [e, passageBlock_sandwich]
  rfl

variable {J : Matrix X Y ℂ}

/-- **A passage whose blocks commute with `J J^*` restricts to a passage with projection blocks.** -/
theorem restrict_magic_of_comm (hJ : Jᴴ * J = 1) {V : Matrix (X × A) (A × X) ℂ}
    (hV : CheckerboardBlockProjections V)
    (hc : ∀ a b, passageBlock V a b * (J * Jᴴ) = (J * Jᴴ) * passageBlock V a b) :
    CheckerboardBlockProjections (restrictBetweenCurrentCharts J J V) := by
  have hQJ : ∀ a b, J * Jᴴ * passageBlock V a b * J = passageBlock V a b * J := by
    intro a b
    rw [← hc]
    calc passageBlock V a b * (J * Jᴴ) * J = passageBlock V a b * (J * (Jᴴ * J)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  have prod : ∀ a b c d, Jᴴ * passageBlock V a b * J * (Jᴴ * passageBlock V c d * J) =
      Jᴴ * (passageBlock V a b * passageBlock V c d) * J := by
    intro a b c d
    calc Jᴴ * passageBlock V a b * J * (Jᴴ * passageBlock V c d * J)
        = Jᴴ * passageBlock V a b * (J * Jᴴ * passageBlock V c d * J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQJ]; simp only [Matrix.mul_assoc]
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
  · rw [passageBlock_restrict]
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hV.hermitian a x).eq,
      Matrix.mul_assoc]
  · rw [passageBlock_restrict, passageBlock_restrict, prod, hV.rowProduct]
    split_ifs <;> simp
  · rw [passageBlock_restrict, passageBlock_restrict, prod, hV.columnProduct]
    split_ifs <;> simp
  · simp only [passageBlock_restrict]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hV.rowSum, Matrix.mul_one, hJ]
  · simp only [passageBlock_restrict]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hV.columnSum, Matrix.mul_one, hJ]

/-- **A passage on the range of `J J^*` restricts to a passage with projection blocks.** -/
theorem restrict_magic_of_onRange (hJ : Jᴴ * J = 1) {V : Matrix (X × A) (A × X) ℂ}
    (hV : PassageOnRange (J * Jᴴ) V) : CheckerboardBlockProjections (restrictBetweenCurrentCharts J J V) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV
  have prod : ∀ a b c d, Jᴴ * passageBlock V a b * J * (Jᴴ * passageBlock V c d * J) =
      Jᴴ * (passageBlock V a b * passageBlock V c d) * J := by
    intro a b c d
    calc Jᴴ * passageBlock V a b * J * (Jᴴ * passageBlock V c d * J)
        = Jᴴ * (passageBlock V a b * (J * Jᴴ)) * passageBlock V c d * J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(h3 a b).1]; simp only [Matrix.mul_assoc]
  have herm : ∀ a x, (Jᴴ * passageBlock V a x * J)ᴴ = Jᴴ * passageBlock V a x * J := by
    intro a x
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      PassageOnRange.block_herm ⟨h1, h2, h3, h4, h5, h6⟩ a x, Matrix.mul_assoc]
  have colProd : ∀ x a c, passageBlock (restrictBetweenCurrentCharts J J V) a x *
      passageBlock (restrictBetweenCurrentCharts J J V) c x =
        if a = c then passageBlock (restrictBetweenCurrentCharts J J V) a x else 0 := by
    intro x a c
    rw [passageBlock_restrict, passageBlock_restrict, prod, h4]
    split_ifs <;> simp
  have rowS : ∀ a, ∑ x, passageBlock (restrictBetweenCurrentCharts J J V) a x = 1 := by
    intro a
    simp only [passageBlock_restrict]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h5, ← Matrix.mul_assoc, hJ, Matrix.one_mul, hJ]
  refine ⟨fun a x => ?_, fun a x z => ?_, colProd, rowS, fun x => ?_⟩
  · unfold Matrix.IsHermitian
    rw [passageBlock_restrict, herm]
  · refine product_eq_of_projection_sum (fun x => passageBlock (restrictBetweenCurrentCharts J J V) a x)
      (fun x => ?_) (fun x => ?_) (rowS a) x z
    · unfold Matrix.IsHermitian
      rw [passageBlock_restrict, herm]
    · unfold IsIdempotentElem
      rw [colProd]; simp
  · simp only [passageBlock_restrict]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h6, ← Matrix.mul_assoc, hJ, Matrix.one_mul, hJ]

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- **The half-braid of the restrictions is the half-braid of the passages**, when the blocks of the first passage
commute with `J J^*` and the second passage is supported on the range of `J J^*`. -/
theorem ProbeHalfBraid.unrestrict (hJ : Jᴴ * J = 1) {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ}
    (hR : ∀ a b, passageBlock R a b * (J * Jᴴ) = (J * Jᴴ) * passageBlock R a b)
    (hS : ∀ a b, passageBlock S a b * (J * Jᴴ) = passageBlock S a b ∧
      (J * Jᴴ) * passageBlock S a b = passageBlock S a b)
    (h : ProbeHalfBraid C (restrictBetweenCurrentCharts J J R) (restrictBetweenCurrentCharts J J S)) :
    ProbeHalfBraid C R S := by
  have qq : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hRS : ∀ a b c d, passageBlock R a b * passageBlock S c d =
      J * (Jᴴ * passageBlock R a b * J * (Jᴴ * passageBlock S c d * J)) * Jᴴ := by
    intro a b c d
    calc passageBlock R a b * passageBlock S c d
        = passageBlock R a b * (J * Jᴴ * passageBlock S c d) := by rw [(hS c d).2]
      _ = J * Jᴴ * passageBlock R a b * passageBlock S c d := by rw [← Matrix.mul_assoc, hR]
      _ = J * Jᴴ * passageBlock R a b * (J * Jᴴ * passageBlock S c d * (J * Jᴴ)) := by
          rw [Matrix.mul_assoc (J * Jᴴ) (passageBlock S c d), (hS c d).1, (hS c d).2]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hSR : ∀ a b c d, passageBlock S c d * passageBlock R a b =
      J * (Jᴴ * passageBlock S c d * J * (Jᴴ * passageBlock R a b * J)) * Jᴴ := by
    intro a b c d
    calc passageBlock S c d * passageBlock R a b
        = J * Jᴴ * passageBlock S c d * (J * Jᴴ) * passageBlock R a b := by
          rw [Matrix.mul_assoc (J * Jᴴ) (passageBlock S c d), (hS c d).1, (hS c d).2]
      _ = J * Jᴴ * passageBlock S c d * (passageBlock R a b * (J * Jᴴ)) := by
          rw [Matrix.mul_assoc (J * Jᴴ * passageBlock S c d), hR]
      _ = J * Jᴴ * passageBlock S c d * (J * Jᴴ * passageBlock R a b * (J * Jᴴ)) := by
          rw [← hR, Matrix.mul_assoc (passageBlock R a b), qq]
      _ = _ := by simp only [Matrix.mul_assoc]
  intro p u q v
  have e := congrArg (fun M => J * M * Jᴴ) (h p u q v)
  simp only [passageBlock_restrict, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at e
  simp only [hRS, hSR]
  exact e

/-- **COPY of the carrier coordinates is natural for a carrier passage with the COPY law**, read with the carrier
as the probe. -/
theorem secondCopy_of_carrierMagic {C : Matrix (Q × P) (P × Q) ℂ} (h : SymPlGH.Evaluation.Odd.Fine.CarrierMagic C) :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := Q))ᴴ := by
  refine (matrixPassNatural_copyProduct_iff _).mpr fun k b c => ?_
  ext x x'
  have e := h x' x k c b
  simp only [passageBlock] at e
  simp only [Matrix.mul_apply, passageBlock, secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  rw [show (∑ y, C (k, x) (y, b) * C (k, y) (x', c)) = ∑ y, C (k, y) (x', c) * C (k, x) (y, b) from
    Finset.sum_congr rfl fun y _ => mul_comm _ _, e]
  by_cases hbc : b = c
  · subst hbc; simp [passageBlock]
  · simp [hbc, Ne.symm hbc]

/-- **The units of a carrier passage with projection blocks and the carrier row unit.** -/
theorem probeExchangeUnits_of_magic {C : Matrix (Q × P) (P × Q) ℂ} (hC : CheckerboardBlockProjections C)
    (hU : SymPlGH.Evaluation.Odd.Fine.CarrierRowUnit C) : ProbeExchangeUnits C := by
  refine ⟨fun u v b => ?_, fun u v a => ?_⟩
  · have e := congrArg (fun M : Matrix Q Q ℂ => M u b) (hC.rowSum v)
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using e
  · have e := hU a v u
    have hh : ∀ b, C (u, v) (a, b) = star (C (b, v) (a, u)) := by
      intro b
      have := congrArg (fun M : Matrix Q Q ℂ => M u b) (hC.hermitian v a).eq
      simpa only [Matrix.conjTranspose_apply, passageBlock] using this.symm
    simp only [hh]
    rw [← star_sum]
    simp only [passageBlock] at e
    rw [e]
    by_cases h : a = v
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **A half-braid makes the third passage a map of the successive passages**: from the half-braid of `C`, `U`, `V`,
`(U C)(1 ⊗ V) = (V ⊗ 1)(C U)`. -/
theorem commutesPass_of_braid {C : Matrix (Q × P) (P × Q) ℂ} {U : Matrix (X × P) (P × X) ℂ}
    {V : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C U V) :
    CommutesPass (successiveCarrierPassage C U) (successiveCarrierPassage U C) V := by
  have nat := (probeHalfBraid_iff_cableNatural _ _ _).mp h.adjoint_all
  unfold MatrixPassNatural at nat
  have adj := congrArg Matrix.conjTranspose nat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at adj
  unfold CommutesPass
  rw [successiveCarrierPassage, successiveCarrierPassage]
  exact adj.symm

end Generic


namespace Corner

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted

section Block

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (T : List Bool)

/-- **The cut `B_R` of a string at the reference class**: the diagonal block of the passage of the coarse classes
of columns at the reference class, the string returning to the place at a single number. -/
abbrev refBlock : Matrix (strType q T) (strType q T) ℂ :=
  (passageBlock (((shoreKindCharts M).strCarrier T).pass true) (refC M) (refC M))ᴴ

theorem refBlock_eq : refBlock M T = passageBlock (((shoreKindCharts M).strCarrier T).pass true) (refC M) (refC M) :=
  ((((shoreKindCharts M).strCarrier T).magic true).hermitian _ _).eq

theorem refBlock_herm : (refBlock M T)ᴴ = refBlock M T := by
  rw [refBlock_eq]
  exact ((((shoreKindCharts M).strCarrier T).magic true).hermitian _ _).eq

theorem refBlock_idem : refBlock M T * refBlock M T = refBlock M T := by
  rw [refBlock_eq, (((shoreKindCharts M).strCarrier T).magic true).rowProduct]
  simp

/-- **`B_R` commutes with every block of the passages of both coarse label wires** through the string: the
reference class flips the classes of both sorts. -/
theorem refBlock_comm (s : Bool) (a b : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b * refBlock M T =
      refBlock M T * passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b := by
  rw [refBlock_eq, block_mul_pointBlock _ M.flipsR, Fintype.sum_eq_single (refC M, b)]
  · rw [cross_column_flips _ M.flipsR]
    simp
  · intro j hj
    have hn : ¬ (j.1 = refC M ∧ j.2 = b) := fun h => hj (Prod.ext h.1 h.2)
    rw [cross_column_flips _ M.flipsR]
    simp [hn]

/-- **The seed of the string lies in the range of `B_R`.** -/
theorem refBlock_seed : refBlock M T *ᵥ strSeed M T = strSeed M T := by
  rw [refBlock_eq, strSeed_transparent M T true]
  simp

theorem legSeed_ne : legSeed M ≠ 0 := by
  obtain ⟨a, -, hw⟩ := w_eq_legSeed M
  intro h
  have hn := M.w_norm
  have hz : M.w = 0 := by
    ext y u
    rw [hw y, h]
    simp
  rw [hz] at hn
  simp at hn

/-- **The seed of a string is not zero.** -/
theorem strSeed_ne : ∀ T : List Bool, strSeed M T ≠ 0
  | [] => fun h => by
    have e : (1 : ℂ) = 0 := congrFun h ()
    exact one_ne_zero e
  | b :: T => by
    intro h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (legSeed_ne M)
    obtain ⟨y, hy⟩ := Function.ne_iff.mp (strSeed_ne T)
    have e : (if b then legSeed M x else star (legSeed M x)) * strSeed M T y = 0 := congrFun h (x, y)
    simp only [Pi.zero_apply] at hx hy
    rcases mul_eq_zero.mp e with e | e
    · cases b
      · simp only [Bool.false_eq_true, ite_false, star_eq_zero] at e; exact hx e
      · simp only [ite_true] at e; exact hx e
    · exact hy e

end Block


section Bank

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Record.Direct (emptyChart)
open SymPlGH.Decision.Spaces.Pair (isoMat isoMat_spec)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer in
/-- **The passage of either coarse label wire through a string of legs is a member**, letter by letter, at the
charts of the shores. -/
theorem strCarrier_pass_mem_sort (positive : 0 < q) (s : Bool) :
    ∀ T : List Bool, ((shoreKindCharts M).strCarrier T).pass s ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legString T).side)
        (Fin.append ((shoreKindCharts M).legString T).side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legString T).current)
        (Fin.append ((shoreKindCharts M).legString T).current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legString T).chart)
        (orderedProductChart ((shoreKindCharts M).legString T).chart (outerCodeChart S.charts s))
  | [] => by
    have h := outerCode_wire xfer S.charts s
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
      (u' := Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legString []).side)
      (v' := Fin.append ((shoreKindCharts M).legString []).side (shores (outerCodeWord D period s)))
      (p' := Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legString []).current)
      (q' := Fin.append ((shoreKindCharts M).legString []).current (currents (outerCodeWord D period s)))
      (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
      (by funext i; fin_cases i; rfl) (Equiv.prodPUnit _) (Equiv.punitProd _)
      (A' := orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legString []).chart)
      (B' := orderedProductChart ((shoreKindCharts M).legString []).chart (outerCodeChart S.charts s))
      (by
        ext w ⟨x, u⟩
        change outerCodeChart S.charts s (w ∘ Fin.cast _) x =
          outerCodeChart S.charts s (fun i => w (Fin.castAdd 0 i)) x * 1
        rw [mul_one]; rfl)
      (by
        ext w ⟨u, x⟩
        change outerCodeChart S.charts s (w ∘ Fin.cast _) x =
          1 * outerCodeChart S.charts s (fun j => w (Fin.natAdd 0 j)) x
        rw [one_mul]
        congr 1
        funext j
        fin_cases j
        rfl)
    have e : ((shoreKindCharts M).strCarrier []).pass s =
        (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ).submatrix (Equiv.punitProd _)
          (Equiv.prodPUnit _) := by
      ext ⟨u, x⟩ ⟨x', u'⟩
      change (1 : Matrix ((shoreFamily M).X s × Unit) ((shoreFamily M).X s × Unit) ℂ) (x, u) (x', u') =
        (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ) x x'
      obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
      by_cases h : x = x'
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
    rw [e]
    exact h2
  | b :: T => by
    rw [KindCharts.strCarrier, CodeFamily.Carrier.tensor_pass]
    have hleg : ((shoreKindCharts M).legCarrier b).pass s ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legWord b).side)
          (Fin.append ((shoreKindCharts M).legWord b).side (shores (outerCodeWord D period s)))
          (Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legWord b).current)
          (Fin.append ((shoreKindCharts M).legWord b).current (currents (outerCodeWord D period s)))
          (orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legWord b).chart)
          (orderedProductChart ((shoreKindCharts M).legWord b).chart (outerCodeChart S.charts s)) := by
      cases b
      · exact ChargedBase.pass_mem xfer ⟨false, period - 1, M.Lv, leftLv_eq M⟩ s
      · exact ChargedBase.pass_mem xfer ⟨false, 1, M.L1, leftL1_eq M⟩ s
    exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
      (outerCodeChart_iso S.charts s) ((shoreKindCharts M).legWord b).iso ((shoreKindCharts M).legString T).iso
      hleg (strCarrier_pass_mem_sort positive s T) (legWord_wire (M := M) C positive b)
      (legString_wire (M := M) C positive T)

include xfer roots conj keep in
/-- **The cut `B_R` of a string is a member** at the chart of the string: an entry of the passage of the coarse
classes of columns at two member point states. -/
theorem refBlock_mem (positive : 0 < q) (T : List Bool) :
    refBlock M T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((shoreKindCharts M).legString T).side ((shoreKindCharts M).legString T).side
      ((shoreKindCharts M).legString T).current ((shoreKindCharts M).legString T).current
      ((shoreKindCharts M).legString T).chart ((shoreKindCharts M).legString T).chart := by
  rw [refBlock_eq]
  exact bank_passageBlock (local_adjointClosed conj keep C) (outerCodeChart_iso S.charts true)
    ((shoreKindCharts M).legString T).iso _ _ (strCarrier_pass_mem_sort M xfer positive true T)
    (legString_wire (M := M) C positive T) _ _ (outerCode_pointRight xfer S.charts C finite roots)
    (outerCode_pointRight xfer S.charts C finite roots)


omit [NeZero period] in
/-- The chart of two wires side by side is the ordered product of the charts. -/
theorem wordChart_tensor_chart {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : WordChart (FramedCyclicPresentation.localPalette D period) X)
    (B : WordChart (FramedCyclicPresentation.localPalette D period) Y) :
    (A.tensor B).chart = orderedProductChart A.chart B.chart := by
  ext w ⟨x, y⟩
  rfl

include xfer conj keep in
/-- **The passage of the fine classes of rows through a string is a member** in the ordered product of the fine
chart and the chart of the string, when its adjoint is realisable at the wires of the shores. -/
theorem rowStringPass_mem (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) (u : Matrix (strType q T × pair.rightSupport) (pair.rightSupport × strType q T) ℂ)
    (real : (((shoreKindCharts M).legString T).tensor (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor ((shoreKindCharts M).legString T)) uᴴ) :
    u ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) ((shoreKindCharts M).legString T).side)
      (Fin.append ((shoreKindCharts M).legString T).side (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) ((shoreKindCharts M).legString T).current)
      (Fin.append ((shoreKindCharts M).legString T).current (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) ((shoreKindCharts M).legString T).chart)
      (orderedProductChart ((shoreKindCharts M).legString T).chart (dChart M)) := by
  have h := WordChart.Realisable.adjoint C conj keep real
  unfold WordChart.Realisable at h
  rw [wordChart_tensor_chart, wordChart_tensor_chart, fineRowsWord, fineWordL_eq M d] at h
  rw [leftHostAL_currents M]
  rw [← Matrix.conjTranspose_conjTranspose u]
  exact h


include xfer in
/-- **COPY of the fine classes of rows is a member** at the fine chart (06 Q179), transferred from the fine palette. -/
theorem leftFine_copy :
    coordinateCopy (C := pair.rightSupport) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftHostAL M).word) (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (currents (leftHostAL M).word) (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (dChart M) (orderedProductChart (dChart M) (dChart M)) := by
  have h := M.family.copy false
  rw [M.family_chart, M.family_shore, append_zero_currents'] at h
  have h' := fineToLocal_zero xfer h
  have e : Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word) = 0 := by
    rw [leftHostAL_currents M]; exact append_zero_currents _ _
  rw [e, leftHostAL_currents M]
  exact h'

include xfer roots conj keep in
/-- **Lemmas 15.38–15.39, the passage of the fine classes through a string at one number commutes with the passages
of the coarse classes**: a passage `u` of the fine classes of rows through the string `T`, on the
range of the cut `B_R` at the reference class, realisable at the wires of the shores and with the seed `w̃_T`
transparent, is a map of carriers `D T → T D` for both coarse label wires. The coarse passages keep `B_R`; restricted
to its range the passages of `D`, of the coarse classes through `T` and `u` are unitary passages with the common
transparent vector `w̃_T`, and the five-wire lemma gives their half-braid. -/
theorem stringPass_hom (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) (u : Matrix (strType q T × pair.rightSupport) (pair.rightSupport × strType q T) ℂ)
    (hu : PassageOnRange (passageBlock (((shoreKindCharts M).strCarrier T).pass true) S.charts.right.referenceClass
      S.charts.right.referenceClass)ᴴ u)
    (real : (((shoreKindCharts M).legString T).tensor (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor ((shoreKindCharts M).legString T)) uᴴ)
    (seed : Transparent u (strSeed M T)) :
    CodeFamily.Carrier.Hom (M.DL.tensor ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor M.DL) u := by
  change PassageOnRange (refBlock M T) u at hu
  obtain ⟨hJ1, hJ2⟩ := isoMat_spec (refBlock_herm M T) (refBlock_idem M T)
  set JR := isoMat (refBlock M T) with hJR
  have hu' : PassageOnRange (JR * JRᴴ) u := by rw [hJ2]; exact hu
  have proj : JR * JRᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      ((shoreKindCharts M).legString T).side ((shoreKindCharts M).legString T).side
      ((shoreKindCharts M).legString T).current ((shoreKindCharts M).legString T).current
      ((shoreKindCharts M).legString T).chart ((shoreKindCharts M).legString T).chart := by
    rw [hJ2]; exact refBlock_mem M xfer roots conj keep positive T
  have hH : (((shoreKindCharts M).legString T).chart * JR)ᴴ * (((shoreKindCharts M).legString T).chart * JR) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ((shoreKindCharts M).legString T).chart,
      ((shoreKindCharts M).legString T).iso, Matrix.one_mul, hJ1]
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  have uMem := rowStringPass_mem M xfer conj keep d T u real
  intro s a b
  have : Nonempty ((outerCodeFamily _ _ M.hL M.hR).X s) := ⟨M.pt s⟩
  have : Nonempty (outerClasses (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) s) := ⟨M.pt s⟩
  have hcomm : ∀ a b, passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b * (JR * JRᴴ) =
      (JR * JRᴴ) * passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b := by
    intro a b; rw [hJ2]; exact refBlock_comm M T s a b
  have magU := restrict_magic_of_comm hJ1 (((shoreKindCharts M).strCarrier T).magic s) hcomm
  have magV := restrict_magic_of_onRange hJ1 hu'
  have hseedQ : JR *ᵥ (JRᴴ *ᵥ strSeed M T) = strSeed M T := by
    rw [Matrix.mulVec_mulVec, hJ2, refBlock_seed]
  have live : JRᴴ *ᵥ strSeed M T ≠ 0 := by
    intro h
    apply strSeed_ne M T
    rw [← hseedQ, h, Matrix.mulVec_zero]
  have pointU : ∀ i, passageBlock (restrictBetweenCurrentCharts JR JR (((shoreKindCharts M).strCarrier T).pass s)) i i
      *ᵥ (JRᴴ *ᵥ strSeed M T) = JRᴴ *ᵥ strSeed M T := by
    intro i
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ,
      strSeed_transparent M T s i i]
    simp
  have pointV : ∀ j, passageBlock (restrictBetweenCurrentCharts JR JR u) j j
      *ᵥ (JRᴴ *ᵥ strSeed M T) = JRᴴ *ᵥ strSeed M T := by
    intro j
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, seed j j]
    simp
  have copyMat : ∀ (Y : Type) [DecidableEq Y], copyMatrix Y = coordinateCopy (C := Y) := by
    intro Y _
    ext ⟨k, l⟩ i
    simp only [copyMatrix, coordinateCopy, Prod.ext_iff]
  have copyA := outerCode_comul xfer S.charts roots C conj keep s
  rw [copyMat] at copyA
  have braid := (FramedCyclicPresentation.localPalette D period).probeHalfBraid_of_currentHost
    (outerCodeChart_iso S.charts s) (d_iso M) hH (M.DL.pass s)
    (restrictBetweenCurrentCharts JR JR (((shoreKindCharts M).strCarrier T).pass s))
    (restrictBetweenCurrentCharts JR JR u) (M.DL.unitary s).1 (M.DL.unitary s).2 magU.unitary.2 magV.unitary.2
    ((matrixPassNatural_copyProduct_iff _).mpr (M.DL.magic s).rowProduct)
    (secondCopy_of_carrierMagic (M.DL_magic s))
    ((matrixPassNatural_copyProduct_iff _).mpr magU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr magV.rowProduct)
    (probeExchangeUnits_of_magic (M.DL.magic s) (M.DL_rowUnit s))
    (JRᴴ *ᵥ strSeed M T) live pointU pointV
    (FineBase.pass_mem xfer (leftFine M xfer) s)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (outerCodeChart_iso S.charts s) ((shoreKindCharts M).legString T).iso JR
      (((shoreKindCharts M).strCarrier T).pass s) (outerCode_wire xfer S.charts s) proj
      (strCarrier_pass_mem_sort M xfer positive s T))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d_iso M) ((shoreKindCharts M).legString T).iso JR u (leftFine_wire M xfer) proj uMem)
    copyA (leftFine_copy M xfer) (outerCode_wire xfer S.charts s) (leftFine_wire M xfer)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire proj)
    Mi.placement Mi.edge Mi.left Mi.right conj keep (C.finite_markedRays_of_rawType finite _)
  have hb := ProbeHalfBraid.unrestrict hJ1 hcomm (fun a b => hu'.2.2.1 a b) braid
  have hc := (commutesPass_iff_block _ _ _).1 (commutesPass_of_braid hb)
  exact hc a b

end Bank

end Corner

end SymPlGH.Paper.Section15Steps
