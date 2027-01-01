module

public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHat
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinClassPairs
public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin

/-!
# Lemma 15.61: the coordinates of the doubled wire commute with the cut of the leg `H`

A coordinate `ŵ = f^{-1/2} χ(e_w)` of the doubled wire lies in `𝖢 = ⊕ P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥`, so it commutes with the
class projections `P_ℐ` and `Q_𝒥` of both sides (`loopHat_comm_leftOuter`, `loopHat_comm_rightOuter`). At a place
`p_c` of the distinguished classes the cut `Q = r(p_c)` of the leg `H = r(p_c)(𝒩 ⊗ Vᵛ)` is made of the passages of the
coarse classes through `Vᵛ` out of the distinguished classes, whose blocks are the transposes `P_ℐᵀ`, `Q_𝒥ᵀ`; hence
the right action `ρ(ŵ)` of `ŵ` on the letter `Vᵛ` commutes with `Q` (`loopHatH_comm_legHs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (hadamard : Hc.IsHadamard)
  (hC : ∀ a b, (CR.row a).2 = (CR.row b).2 → (CL.column a).1 = (CL.column b).1)
  (hD : ∀ a b, (CL.row a).2 = (CL.row b).2 → (CR.column a).1 = (CR.column b).1)

include hC in
theorem fineRowCorner_comm_leftOuter (a : S) (i : Fin (Fintype.card (Fin q) / T.card)) :
    fineRowCorner CR a * fineLeftOuter CR CL i = fineLeftOuter CR CL i * fineRowCorner CR a := by
  ext x z
  rw [fineRowCorner_mul_apply, mul_fineRowCorner_apply, fineLeftOuter_apply hC]
  by_cases h : x = z
  · subst h; simp
  · simp [h]

include hadamard in
theorem fineColumnCorner_comm_rightOuter (b : T) (j : Fin (Fintype.card (Fin q) / S.card)) :
    fineColumnCorner CL b * fineRightOuter CR CL j = fineRightOuter CR CL j * fineColumnCorner CL b := by
  by_cases hb : CL.outerOfFine CR b = j
  · rw [column_mul_fineRightOuter CR CL hadamard hb, fineRightOuter_mul_column CR CL hadamard hb]
  · rw [fineRightOuter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have hne : b ≠ b' := by
      intro e; subst e
      exact hb (Finset.mem_filter.mp hb').2
    rw [fineColumnCorner_mul CL hadamard, fineColumnCorner_mul CL hadamard, if_neg hne, if_neg (Ne.symm hne)]

include F G hadamard hC hD in
theorem fineCorner_comm_leftOuter (b : Bool) (x : fineWire d b) (i : Fin (Fintype.card (Fin q) / T.card)) :
    fineCornerOf d b x * fineLeftOuter CR CL i = fineLeftOuter CR CL i * fineCornerOf d b x := by
  cases b
  · exact fineRowCorner_comm_leftOuter hC x i
  · exact fineColumnCorner_comm_leftOuter CR CL G hadamard hC x i

include F G hadamard hC hD in
theorem fineCorner_comm_rightOuter (b : Bool) (x : fineWire d b) (j : Fin (Fintype.card (Fin q) / S.card)) :
    fineCornerOf d b x * fineRightOuter CR CL j = fineRightOuter CR CL j * fineCornerOf d b x := by
  cases b
  · exact fineRowCorner_comm_rightOuter CR CL F hD x j
  · exact fineColumnCorner_comm_rightOuter hadamard x j

include F G hadamard hC hD in
/-- **A coordinate of the doubled wire commutes with the left class projections** `P_ℐ`. -/
theorem loopHat_comm_leftOuter (b : Bool) (w : stringWire d (loopWord b)) (i : Fin (Fintype.card (Fin q) / T.card)) :
    loopHat d b w * fineLeftOuter CR CL i = fineLeftOuter CR CL i * loopHat d b w := by
  unfold loopHat
  rw [Matrix.mul_assoc, fineCorner_comm_leftOuter d F G hadamard hC hD, ← Matrix.mul_assoc,
    fineCorner_comm_leftOuter d F G hadamard hC hD, Matrix.mul_assoc]

include F G hadamard hC hD in
/-- **A coordinate of the doubled wire commutes with the right class projections** `Q_𝒥`. -/
theorem loopHat_comm_rightOuter (b : Bool) (w : stringWire d (loopWord b)) (j : Fin (Fintype.card (Fin q) / S.card)) :
    loopHat d b w * fineRightOuter CR CL j = fineRightOuter CR CL j * loopHat d b w := by
  unfold loopHat
  rw [Matrix.mul_assoc, fineCorner_comm_rightOuter d F G hadamard hC hD, ← Matrix.mul_assoc,
    fineCorner_comm_rightOuter d F G hadamard hC hD, Matrix.mul_assoc]

end Hat

section Kron

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- The right action of a matrix on the letter `Vᵛ` is `1 ⊗ Aᵀ`, read on `strType q [false]`. -/
theorem vdualAct_eq_kron (A : Matrix (Fin q) (Fin q) ℂ) :
    vdualAct (G := G) A = (1 : Matrix G G ℂ) ⊗ₖ (Matrix.of fun (o i : strType q [false]) => A i.1 o.1) := by
  ext o i
  simp only [vdualAct, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem one_kron_comm_sum {ι : Type} [Fintype ι] (B : Matrix Y Y ℂ) (R : ι → Matrix G G ℂ) (K : ι → Matrix Y Y ℂ)
    (h : ∀ k, B * K k = K k * B) :
    ((1 : Matrix G G ℂ) ⊗ₖ B) * (∑ k, R k ⊗ₖ K k) = (∑ k, R k ⊗ₖ K k) * ((1 : Matrix G G ℂ) ⊗ₖ B) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

end Kron

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left}

/-- A matrix of `V` read on the letter `Vᵛ` through the transpose: `A ↦ ((o, i) ↦ A(i, o))`. -/
abbrev vdT (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (strType q [false]) (strType q [false]) ℂ :=
  Matrix.of fun o i => A i.1 o.1

theorem vdT_mul (A B : Matrix (Fin q) (Fin q) ℂ) : vdT A * vdT B = vdT (B * A) := by
  ext o i
  simp only [vdT, Matrix.mul_apply, Matrix.of_apply]
  let e : Fin q ≃ strType q [false] := ⟨fun j => (j, ()), fun t => t.1, fun _ => rfl, fun _ => rfl⟩
  refine (Fintype.sum_equiv e.symm (fun m : strType q [false] => A m.1 o.1 * B i.1 m.1)
    (fun j : Fin q => A j o.1 * B i.1 j) (fun m => rfl)).trans ?_
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem vdT_comm {A O : Matrix (Fin q) (Fin q) ℂ} (h : A * O = O * A) : vdT A * vdT O = vdT O * vdT A := by
  rw [vdT_mul, vdT_mul, h]

/-- **The blocks of the passage of the coarse classes through `Vᵛ`, conjugated**, are the transposed blocks of the
passage through `V`, read on the letter `Vᵛ`. -/
theorem strCarrier_false_block_adj (s : Bool) (x x' : (shoreFamily M).X s)
    (hO : (passageBlock (M.L1.pass s) x' x)ᴴ = passageBlock (M.L1.pass s) x' x) :
    (passageBlock (((shoreKindCharts M).strCarrier [false]).pass s) x x')ᴴ = vdT (passageBlock (M.L1.pass s) x' x) := by
  ext o i
  have e : passageBlock (((shoreKindCharts M).strCarrier [false]).pass s) x x' =
      ∑ k, passageBlock (M.Lv.pass s) k x' ⊗ₖ passageBlock ((CodeFamily.Carrier.unitC (shoreFamily M)).pass s) x k :=
    CodeFamily.Carrier.passageBlock_tensor _ _ s x x'
  rw [Matrix.conjTranspose_apply, e, Matrix.sum_apply]
  rw [Finset.sum_eq_single x (fun k _ hk => by
    rw [Matrix.kroneckerMap_apply, CodeFamily.Carrier.unitC_block, if_neg (Ne.symm hk), Matrix.zero_apply, mul_zero])
    (by simp)]
  rw [Matrix.kroneckerMap_apply, CodeFamily.Carrier.unitC_block, if_pos rfl]
  have h1 : (1 : Matrix (strType q []) (strType q []) ℂ) i.2 o.2 = 1 := by
    rw [show i.2 = o.2 from rfl]; exact Matrix.one_apply_eq _
  rw [h1, mul_one, M.Lv_mate s x x', Matrix.transpose_apply]
  have h2 := congrFun (congrFun hO i.1) o.1
  rw [Matrix.conjTranspose_apply] at h2
  rw [h2]
  rfl

/-- The blocks of the passage of the coarse classes through `V` out of the distinguished classes are the class
projections, which commute with the coordinates of the doubled wire. -/
theorem loopHat_comm_L1_ref (b : Bool) (w : stringWire d (loopWord b)) (s : Bool) (x : (shoreFamily M).X s)
    (hx : (s = false ∧ HEq x S.charts.left.referenceClass) ∨ (s = true ∧ HEq x S.charts.right.referenceClass))
    (x' : (shoreFamily M).X s) :
    loopHat d b w * passageBlock (M.L1.pass s) x' x = passageBlock (M.L1.pass s) x' x * loopHat d b w ∧
      (passageBlock (M.L1.pass s) x' x)ᴴ = passageBlock (M.L1.pass s) x' x := by
  have hC := (pair.classRefinement M.hadamard S.charts).2.2.1
  have hD := (pair.classRefinement M.hadamard S.charts).2.2.2.1
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · obtain rfl := eq_of_heq hx
    rw [M.L1_leftBlock_ref x']
    exact ⟨loopHat_comm_leftOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w x',
      fineLeftOuter_conjTranspose S.charts.right S.charts.left hC x'⟩
  · obtain rfl := eq_of_heq hx
    obtain ⟨σ, hσ⟩ := M.exists_L1_rightBlock_ref
    rw [hσ x']
    exact ⟨loopHat_comm_rightOuter d S.charts.rightForm S.charts.leftForm M.hadamard hC hD b w (σ x'),
      fineRightOuter_conjTranspose S.charts.right S.charts.left (σ x')⟩

/-- The right action of a coordinate of the doubled wire on `Vᵛ` commutes with the right action of a point of the
lists at a distinguished class. -/
theorem loopHatH_comm_slot {N : ℕ} (sort : Fin N → Bool) (b : Bool) (w : stringWire d (loopWord b)) (k : Fin N)
    (x : (shoreFamily M).X (sort k))
    (hx : (sort k = false ∧ HEq x S.charts.left.referenceClass) ∨ (sort k = true ∧ HEq x S.charts.right.referenceClass)) :
    loopHatH d b w * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false])
        (listGamma (shoreFamily M) sort k x) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false])
        (listGamma (shoreFamily M) sort k x) * loopHatH d b w := by
  show vdualAct (loopHat d b w) * _ = _ * vdualAct (loopHat d b w)
  rw [vdualAct_eq_kron]
  show _ * rightActM _ _ _ = rightActM _ _ _ * _
  rw [SymPlGH.Evaluation.Odd.Codes.FrameChain.rightActM_slotPoint (shoreFamily M) sort
    ((shoreKindCharts M).strCarrier [false]) k x]
  refine one_kron_comm_sum _ _ _ fun x' => ?_
  obtain ⟨hc, hh⟩ := loopHat_comm_L1_ref b w (sort k) x hx x'
  rw [strCarrier_false_block_adj (sort k) x x' hh]
  exact vdT_comm hc

/-- **The coordinates of the doubled wire commute with the cut of the leg `H`** (Lemma 15.61): at a place `p_c` of the
distinguished classes, `Q ρ(ŵ) = ρ(ŵ) Q`, `Q = r(p_c)` and `ρ(ŵ)` the right action of `ŵ` on the letter `Vᵛ`. -/
theorem loopHatH_comm_legHs {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (b : Bool) (w : stringWire d (loopWord b)) :
    legHs (shoreKindCharts M) sort pc * loopHatH d b w = loopHatH d b w * legHs (shoreKindCharts M) sort pc := by
  obtain ⟨lnum, rnum, hl, hr, a, b', ha, hb, rfl⟩ := hpc
  show adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false])
      (place (shoreFamily M) sort lnum rnum a b') * loopHatH d b w = loopHatH d b w *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) (place (shoreFamily M) sort lnum rnum a b')
  rw [place, adjRight_mul]
  have h1 := loopHatH_comm_slot sort b w lnum a (Or.inl ⟨hl, ha⟩)
  have h2 := loopHatH_comm_slot sort b w rnum b' (Or.inr ⟨hr, hb⟩)
  rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

end Shores

section Cuts

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {N : ℕ} {sort : Fin N → Bool} {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **`ψ` lands in `H ⊗ X`**: `(Q ⊗ 1) ψ = ψ`, `Q = r(p_c)` the cut of `H`. -/
theorem LiftAt.psi_cut_left (Λ : LiftAt K sort pc Xo cX) (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hQi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    (legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Λ.ψ = Λ.ψ := by
  set E := legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) with hE
  have hEE : E * E = E := by rw [hE, ← Matrix.mul_kronecker_mul, hQi, Matrix.one_mul]
  have hEh : Eᴴ = E := by rw [hE, Matrix.conjTranspose_kronecker, hQh, Matrix.conjTranspose_one]
  have hr : Λ.ψ * Λ.ψᴴ = E := Λ.ψ_range
  set Dm := E * Λ.ψ - Λ.ψ with hD
  have h0 : Dm * Dmᴴ = 0 := by
    have e1 : (E * Λ.ψ) * (E * Λ.ψ)ᴴ = E := by
      rw [Matrix.conjTranspose_mul, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc Λ.ψ, hr, ← Matrix.mul_assoc, hEE, hEE]
    have e2 : (E * Λ.ψ) * Λ.ψᴴ = E := by rw [Matrix.mul_assoc, hr, hEE]
    have e3 : Λ.ψ * (E * Λ.ψ)ᴴ = E := by
      rw [Matrix.conjTranspose_mul, hEh, ← Matrix.mul_assoc, hr, hEE]
    rw [hD, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, hr]
    abel
  have h1 : Dmᴴ = 0 :=
    (Matrix.conjTranspose_mul_self_eq_zero (A := Dmᴴ)).1 (by rw [Matrix.conjTranspose_conjTranspose]; exact h0)
  have h2 : Dm = 0 := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  exact sub_eq_zero.mp h2

/-- **`ψ` is cut by `Q` on `H`**: `ψ (1 ⊗ Q) = ψ`. -/
theorem LiftAt.psi_cut_right (Λ : LiftAt K sort pc Xo cX) (hQh : (legHs K sort pc)ᴴ = legHs K sort pc)
    (hQi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    Λ.ψ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) = Λ.ψ := by
  have hpi : Λ.ψ * (Λ.ψᴴ * Λ.ψ) = Λ.ψ := by
    rw [← Matrix.mul_assoc, Λ.ψ_range, Λ.psi_cut_left hQh hQi]
  have hQ : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) =
      (1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQi]
  calc Λ.ψ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc)
      = Λ.ψ * (Λ.ψᴴ * Λ.ψ) * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) := by rw [hpi]
    _ = Λ.ψ * (Λ.ψᴴ * Λ.ψ) := by rw [Λ.ψ_source, Matrix.mul_assoc, Matrix.mul_assoc, hQ]
    _ = Λ.ψ := hpi

end Cuts

section Uncut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Qh" => legHs (shoreKindCharts M) sort pc

variable {M} in
/-- **The rows of `ψ` land in `H`**: `Q ψ_k = ψ_k`. -/
theorem legHs_mul_psiRow {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (k : Xo) :
    Qh * psiRow Y k = psiRow Y k := by
  obtain ⟨-, -, hQh, hQi, -, -⟩ := isPlace_letterFacts M sort pc hpc
  have h := Y.Λ.psi_cut_left hQh hQi
  ext h' p
  have e := congrFun (congrFun h (h', k)) p
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  simp only [psiRow, psiRowOf, Matrix.mul_apply, Matrix.of_apply]
  exact e

variable {M} in
/-- **The rows of `ψ` are cut on `H`**: `ψ_a (1 ⊗ Q) = ψ_a`. -/
theorem psiRow_mul_legHs {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (a : Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = psiRow Y a := by
  obtain ⟨-, -, hQh, hQi, -, -⟩ := isPlace_letterFacts M sort pc hpc
  have h := Y.Λ.psi_cut_right hQh hQi
  ext h' p
  have e := congrFun (congrFun h (h', a)) p
  simp only [psiRow, psiRowOf, Matrix.mul_apply, Matrix.of_apply] at e ⊢
  exact e

include xfer roots conj keep positive in
/-- **The loops act on `H` through `ψ`, letting the loop pass the object, without the cuts** (Lemma 15.68): for an
object `X` of grade zero at the place, its lift `Y` and a coordinate `w` of the doubled wire `𝖢 = F_R F_L`,

  `ψ_a (1 ⊗ ρ(ŵ)) = ∑_{k, w'} c_{X,𝖢}((w', a), (k, w)) ρ(ŵ') ψ_k`. -/
theorem psi_loopHat_forward_uncut (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (Y : Lifted X) (H : HostHyps pc c (X.pass [])) (w : stringWire d (loopWord true)) (a : X.Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ loopHatH d true w) =
      ∑ k, ∑ w', passageBlock (X.loopCross true) a k w' w • (loopHatH d true w' * psiRow Y k) := by
  obtain ⟨-, -, hQh, hQi, -, -⟩ := isPlace_letterFacts M sort pc hpc
  have hcut : ∀ w : stringWire d (loopWord true), Qh * loopHatH d true w * Qh = loopHatH d true w * Qh := by
    intro w
    rw [loopHatH_comm_legHs hpc true w, Matrix.mul_assoc, hQi]
  have hL : psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ loopHatH d true w) =
      psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d true w * Qh)) := by
    rw [hcut, ← loopHatH_comm_legHs hpc true w]
    conv_lhs => rw [← psiRow_mul_legHs hpc Y a]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hL, psi_loopHat_forward M xfer roots conj keep positive d lxfer hpc X Y H w a]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [hcut, Matrix.mul_assoc, legHs_mul_psiRow hpc Y k]

end Uncut

end SymPlGH.Paper.Section15Steps
