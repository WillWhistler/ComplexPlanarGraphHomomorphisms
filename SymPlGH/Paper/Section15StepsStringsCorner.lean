module

public import SymPlGH.Paper.Section15StepsStrings
public import SymPlGH.Evaluation.Odd.Structure.ShoreLeftSquare
public import SymPlGH.Evaluation.Odd.Structure.CornerIdentity
public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin
public import SymPlGH.Evaluation.Odd.Structure.OuterChartMul
public import SymPlGH.Evaluation.Odd.Structure.HostCornerKeep
public import SymPlGH.Evaluation.Odd.Structure.HostCornerChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.33 (7b): the corner wire

At the matrices `M` of the left shore of a support pair (`OddSupportPair.ShoreMatrices`), the coarse label
wires of rows and of columns are the codes `false` and `true` of the outer code family, `V = L1` is the leg
of degree one, and the fine classes of rows are the strand `D = D_L` on the right support `S`. The lists
are those of the coarse classes of columns (`listR k`, all `k` numbers of the right kind), `p` is the
projection `γ_𝔯(e_{csup})` at a number `𝔯`, and `U_m` (`charts.right.maskedSource`) is the edge restricted
to the functions on the columns supported on `csup = S`: its range is the wire `Y ⊆ V`, with the
projection `Z₀ = U_m U_m^*`. The passage `c` of the fine classes through `Y`, written in the coordinates
`S` of `Y`, is the charged fine crossing at the seed state `f̄` (`ShoreMatrices.cornerPass`), and the seed
`w̃ ∈ Y` is the column `f̄ = seedCol`.

* `cornerProj_block`: the entry of the passage of `C_R` through `V` at `(csup, csup)` is `Z₀`, and every
  entry fixes or kills `Z₀`;
* `returnProj_corner`: **`V^p = p𝒩 ⊗ Y`**, `l(p) r(p) = L_p ⊗ Z₀`;
* `adjRight_corner`: on `𝒩 ⊗ Y` the right action is the right multiplication of the first factor;
* `cornerPass_commute`: the entries of `c` commute with those of the passage of `C_R` through `Y`;
* `corner_wire`: **Lemma 15.33**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine   SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

/-- **The sorts of a list of the coarse classes of columns alone**, `k` numbers of the right kind. -/
abbrev listR (k : ℕ) : Fin k → Bool := fun _ => true

section CableFlip

open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The blocks of a cable whose entries fix or kill a matrix `Z` from the left fix or kill it. -/
theorem cableBlocks_leftFlip (Z : Matrix Y Y ℂ) : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a b, Z * passageBlock (P i) a b = if a = b then Z else 0) →
    ∀ a c, Z * cableBlocks P a c = if a = c then Z else 0
  | 0, D, _, _, P, _, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, D, _, _, P, h, a, c => by
    have ih := cableBlocks_leftFlip Z (fun i => P i.succ) (fun i => h i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)
    rw [cableBlocks_succ, ← Matrix.mul_assoc, h 0]
    have split : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases h0 : a 0 = c 0
    · simp only [h0, ite_true, ih]
      by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ
      · simp [ht, split, h0]
      · simp [ht, split]
    · simp [h0, split]

end CableFlip


section Generic

variable {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The projection of a string of one letter returning to `p = γ_𝔯(e_x)`**, at a point carried by the
point flips: `l(p) r(p) = L_p ⊗ B^*`, `B` the entry of the passage of the code of `𝔯` through the
letter at `(x, x)`. -/
theorem returnProj_place {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (r : Fin N) (x : F.X (sort r))
    (flips : F.PointFlips (sort r) x) :
    returnProj F sort P (placeOne F sort r x) =
      listLeft F sort (placeOne F sort r x) ⊗ₖ (passageBlock (P.pass (sort r)) x x)ᴴ := by
  rw [returnProj, adjRight, FrameChain.rightActM_slotPoint F sort P r x, adjLeft, Matrix.mul_sum]
  have term : ∀ a' : F.X (sort r),
      (listLeft F sort (placeOne F sort r x) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (rightMulM (F.frameMul sort) (slotPoint F sort r a') ⊗ₖ (passageBlock (P.pass (sort r)) x a')ᴴ) =
      if a' = x then listLeft F sort (placeOne F sort r x) ⊗ₖ (passageBlock (P.pass (sort r)) x x)ᴴ else 0 := by
    intro a'
    rw [← mul_kronecker_mul, Matrix.one_mul, placeOne_central F sort r _ flips]
    rw [show listRight F sort (placeOne F sort r x) * rightMulM (F.frameMul sort) (slotPoint F sort r a') =
        listRight F sort (F.frameProd sort (listGamma F sort r a') (placeOne F sort r x)) from
          (listRight_mul F sort _ _).symm,
      frameProd_listGamma_placeOne F sort r _ a' flips]
    by_cases h : a' = x
    · subst h
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ← placeOne_central F sort r _ flips]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      have : listRight F sort (0 : F.Tup sort → ℂ) = 0 := by
        ext z w; simp [listRight, rightMulM]
      rw [this, zero_kronecker]
  rw [Finset.sum_congr rfl fun a' _ => term a', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- **On `𝒩 ⊗ Z` the right action is the right multiplication of the first factor** when the
Hermitian `Z` is fixed or killed from the left by every entry of the passages of the codes of the
list: `r(η) (1 ⊗ Z) = R_η ⊗ Z`. -/
theorem adjRight_flip {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (Z : Matrix Y Y ℂ) (hZh : Zᴴ = Z)
    (hleft : ∀ i (a b : F.X (sort i)), Z * passageBlock (P.pass (sort i)) a b = if a = b then Z else 0)
    (η : F.Tup sort → ℂ) :
    adjRight F sort P η * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Z) = listRight F sort η ⊗ₖ Z := by
  have hcab : ∀ b c : F.Tup sort,
      Z * SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => P.pass (sort i)) b c = if b = c then Z else 0 :=
    cableBlocks_leftFlip Z (fun i => P.pass (sort i)) hleft
  have hcab' : ∀ b c : F.Tup sort,
      (SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => P.pass (sort i)) b c)ᴴ * Z = if b = c then Z else 0 := by
    intro b c
    have e := congrArg conjTranspose (hcab b c)
    rw [conjTranspose_mul, hZh] at e
    rw [e]; split_ifs <;> simp [hZh]
  ext ⟨z, y⟩ ⟨u, y0⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, adjRight, rightActM, Matrix.of_apply, listRight, rightMulM]
  have inner : ∀ s : F.Tup sort,
      ∑ y', (∑ b, (F.framePassage P sort)ᴴ (s, y) (y', b) * η b) * Z y' y0 = η s * Z y y0 := by
    intro s
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ b, ∑ y', (F.framePassage P sort)ᴴ (s, y) (y', b) * η b * Z y' y0 =
        η b * ((SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => P.pass (sort i)) b s)ᴴ * Z) y y0 := by
      intro b
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Matrix.conjTranspose_apply, CodeFamily.framePassage,
        SymPlGH.Evaluation.Odd.Opened.cablePass]
      ring
    simp only [h2, hcab']
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_mul]
  conv_rhs => enter [2, s]; rw [mul_assoc, ← inner s]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Generic

section AssocPass

variable {D X Y Z X' Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype X'] [DecidableEq X']
  [Fintype Y'] [DecidableEq Y']

/-- **The associator commutes with the passages** through the products, passed letter by letter. -/
theorem commutesPass_assoc (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ)
    (C' : Matrix (Z × D) (D × Z) ℂ) :
    CommutesPass (successiveCarrierPassage A (successiveCarrierPassage B C'))
      (successiveCarrierPassage (successiveCarrierPassage A B) C') (Carrier.assocMat X Y Z) := by
  rw [commutesPass_iff_block]
  intro a b
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  rw [Carrier.mul_assocMat_apply, Carrier.assocMat_mul_apply]
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- A unitary map that commutes with the passages has an adjoint that commutes with them in the other
direction. -/
theorem CommutesPass.adjoint_of_unitary {cX : Matrix (X × D) (D × X) ℂ} {cY : Matrix (Y × D) (D × Y) ℂ}
    {M : Matrix Y X ℂ} (h : CommutesPass cX cY M) (iso : Mᴴ * M = 1) (coiso : M * Mᴴ = 1) :
    CommutesPass cY cX Mᴴ := by
  unfold CommutesPass at h ⊢
  have e : (Mᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (cY * ((1 : Matrix D D ℂ) ⊗ₖ M)) * ((1 : Matrix D D ℂ) ⊗ₖ Mᴴ) =
      (Mᴴ ⊗ₖ (1 : Matrix D D ℂ)) * ((M ⊗ₖ (1 : Matrix D D ℂ)) * cX) * ((1 : Matrix D D ℂ) ⊗ₖ Mᴴ) := by rw [h]
  have one1 : ((1 : Matrix D D ℂ) ⊗ₖ M) * ((1 : Matrix D D ℂ) ⊗ₖ Mᴴ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, coiso, Matrix.one_kronecker_one]
  have one2 : (Mᴴ ⊗ₖ (1 : Matrix D D ℂ)) * (M ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc cY, one1, Matrix.mul_one, ← Matrix.mul_assoc _ (M ⊗ₖ _), one2,
    Matrix.one_mul] at e
  exact e.symm

theorem assocMat_unitary :
    (Carrier.assocMat X Y Z)ᴴ * Carrier.assocMat X Y Z = 1 ∧
      Carrier.assocMat X Y Z * (Carrier.assocMat X Y Z)ᴴ = 1 := by
  constructor
  · ext ⟨x, ⟨y, z⟩⟩ ⟨x', ⟨y', z'⟩⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
    · simp [Carrier.assocMat, Matrix.one_apply, Prod.ext_iff, and_comm, and_left_comm, eq_comm]
    · rintro ⟨⟨a, b⟩, c⟩ _ hb
      simp only [Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [if_neg, star_zero, zero_mul]
      rintro ⟨rfl, rfl, rfl⟩; exact hb rfl
    · simp
  · ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (x, (y, z))]
    · simp only [Carrier.assocMat, Matrix.one_apply, Prod.ext_iff, and_assoc, Matrix.of_apply, mul_ite,
        mul_one, mul_zero, Matrix.conjTranspose_apply]
      by_cases hx : x = x' <;> by_cases hy : y = y' <;> by_cases hz : z = z' <;>
        simp [hx, hy, hz, Ne.symm, apply_ite (star : ℂ → ℂ)]
    · rintro ⟨a, ⟨b, c⟩⟩ _ hb
      simp only [Carrier.assocMat, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨rfl, rfl, rfl⟩; exact hb rfl
    · simp

end AssocPass

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The projection `Z₀ = U_m U_m^*` onto the corner wire `Y`. -/
abbrev cornerZ (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (Fin q) (Fin q) ℂ :=
  charts.right.maskedSource * charts.right.maskedSourceᴴ

include M in
/-- **The entries of the passage of `C_R` through `V` at the corner**: the entry at `(csup, csup)` is
`Z₀`, and every entry fixes or kills `Z₀` from either side; `Z₀` is a projection of trace `|S|`. -/
theorem cornerProj_block :
    passageBlock (M.L1.pass true) charts.right.referenceClass charts.right.referenceClass = cornerZ charts ∧
      cornerZ charts * cornerZ charts = cornerZ charts ∧ (cornerZ charts)ᴴ = cornerZ charts ∧
      (∀ a b, passageBlock (M.L1.pass true) a b * cornerZ charts = if a = b then cornerZ charts else 0) ∧
      (∀ a b, cornerZ charts * passageBlock (M.L1.pass true) a b = if a = b then cornerZ charts else 0) := by
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨hpt, hidem, hherm, -, blocks, -⟩ := pair.corner_of_cyclic C charts
  have hZ := charts.right.maskedSource_mul_conjTranspose
  have hB : ∀ a b, passageBlock (M.L1.pass true) a b =
      passageBlock (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
        charts.right.chargedPassage) a b := by
    intro a b; simp only [M.L1_true, lawsPL.power_one]; rfl
  have herm : ∀ a b, (passageBlock (M.L1.pass true) a b)ᴴ = passageBlock (M.L1.pass true) a b := by
    intro a b
    have := lawsPL.herm a b
    rw [M.L1_true]
    exact this
  have blocks' : ∀ a b, passageBlock (M.L1.pass true) a b * cornerZ charts =
      if a = b then cornerZ charts else 0 := by
    intro a b; rw [hB, cornerZ, hZ]; exact blocks a b
  have hZh : (cornerZ charts)ᴴ = cornerZ charts := by rw [cornerZ, hZ]; exact hherm
  refine ⟨(hB _ _).trans (by rw [cornerZ, hZ]; exact hpt), by rw [cornerZ, hZ]; exact hidem, hZh, blocks', fun a b => ?_⟩
  have e := congrArg conjTranspose (blocks' a b)
  rw [conjTranspose_mul, herm, hZh] at e
  rw [e]
  split_ifs <;> simp [hZh]

include M in
/-- **`V^p = p𝒩 ⊗ Y`** (Lemma 15.33): with lists of `C_R` adjoined to `V`, the projection of the string
of one letter returning to `p = γ_𝔯(e_{csup})` is `l(p) r(p) = L_p ⊗ Z₀`. -/
theorem returnProj_corner (k : ℕ) (r : Fin k) :
    returnProj (outerCodeFamily _ _ M.hL M.hR) (listR k) M.L1
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) =
      listLeft (outerCodeFamily _ _ M.hL M.hR) (listR k)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) ⊗ₖ cornerZ charts := by
  set F := outerCodeFamily _ _ M.hL M.hR with hF
  obtain ⟨hpt, -, hZh, -, -⟩ := cornerProj_block M
  set x : F.X (listR k r) := charts.right.referenceClass with hx
  have flips : F.PointFlips (listR k r) x := M.flipsR
  rw [returnProj, adjRight, FrameChain.rightActM_slotPoint F (listR k) M.L1 r x, adjLeft, Matrix.mul_sum]
  have term : ∀ a' : F.X (listR k r),
      (listLeft F (listR k) (placeOne F (listR k) r x) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (rightMulM (F.frameMul (listR k)) (slotPoint F (listR k) r a') ⊗ₖ
          (passageBlock (M.L1.pass (listR k r)) x a')ᴴ) =
      if a' = x then listLeft F (listR k) (placeOne F (listR k) r x) ⊗ₖ cornerZ charts else 0 := by
    intro a'
    rw [← mul_kronecker_mul, Matrix.one_mul, placeOne_central F (listR k) r _ flips]
    rw [show listRight F (listR k) (placeOne F (listR k) r x) *
        rightMulM (F.frameMul (listR k)) (slotPoint F (listR k) r a') =
        listRight F (listR k) (F.frameProd (listR k) (listGamma F (listR k) r a')
          (placeOne F (listR k) r x)) from (listRight_mul F (listR k) _ _).symm,
      frameProd_listGamma_placeOne F (listR k) r _ a' flips]
    by_cases h : a' = x
    · subst h
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ← placeOne_central F (listR k) r _ flips]
      congr 1
      exact (congrArg conjTranspose hpt).trans hZh
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      have : listRight F (listR k) (0 : F.Tup (listR k) → ℂ) = 0 := by
        ext z w; simp [listRight, rightMulM]
      rw [this, zero_kronecker]
  rw [Finset.sum_congr rfl fun a' _ => term a', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

include M in
/-- **On `𝒩 ⊗ Y` the right action is the right multiplication of the first factor**: every vector of
`Y` is transparent for the passage of `C_R`, so `r(η) (1 ⊗ Z₀) = R_η ⊗ Z₀`. -/
theorem adjRight_corner (k : ℕ) (η : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k) → ℂ) :
    adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) M.L1 η *
        ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listR k)) _ ℂ) ⊗ₖ cornerZ charts) =
      listRight (outerCodeFamily _ _ M.hL M.hR) (listR k) η ⊗ₖ cornerZ charts := by
  obtain ⟨-, -, hZh, -, hleft⟩ := cornerProj_block M
  have hcab : ∀ b c : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k),
      cornerZ charts * SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => M.L1.pass (listR k i)) b c =
        if b = c then cornerZ charts else 0 :=
    cableBlocks_leftFlip (cornerZ charts) (fun i => M.L1.pass (listR k i)) (fun i a b => hleft a b)
  have hcab' : ∀ b c : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k),
      (SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i => M.L1.pass (listR k i)) b c)ᴴ * cornerZ charts =
        if b = c then cornerZ charts else 0 := by
    intro b c
    have e := congrArg conjTranspose (hcab b c)
    rw [conjTranspose_mul, hZh] at e
    rw [e]; split_ifs <;> simp [hZh]
  set Z := cornerZ charts with hZdef
  ext ⟨z, y⟩ ⟨u, y0⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, adjRight, rightActM, Matrix.of_apply, listRight, rightMulM]
  have inner : ∀ s : (outerCodeFamily _ _ M.hL M.hR).Tup (listR k),
      ∑ y', (∑ b, ((outerCodeFamily _ _ M.hL M.hR).framePassage M.L1 (listR k))ᴴ (s, y) (y', b) * η b) *
        Z y' y0 = η s * Z y y0 := by
    intro s
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ b, ∑ y', ((outerCodeFamily _ _ M.hL M.hR).framePassage M.L1 (listR k))ᴴ (s, y) (y', b) *
        η b * Z y' y0 = η b * ((SymPlGH.Evaluation.Odd.Opened.cableBlocks
          (fun i => M.L1.pass (listR k i)) b s)ᴴ * Z) y y0 := by
      intro b
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Matrix.conjTranspose_apply, CodeFamily.framePassage,
        SymPlGH.Evaluation.Odd.Opened.cablePass]
      ring
    simp only [h2, hcab']
    rw [Finset.sum_eq_single s]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single u (fun x _ hx => by simp only [if_neg hx]; simp)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  rw [Finset.sum_mul]
  conv_rhs => enter [2, s]; rw [mul_assoc, ← inner s]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- **The passage `c` of the fine classes of rows through the corner wire**, in the coordinates `S` of
`Y`: the charged fine crossing at the seed state `f̄`, the transport by the diagonal of `f̄` of the
four-cycle of the Hadamard matrix `Ψ_{csup}` of the reference class. -/
abbrev cornerPass (M : pair.ShoreMatrices C finite charts) :
    Matrix (pair.rightSupport × pair.rightSupport) (pair.rightSupport × pair.rightSupport) ℂ :=
  charts.rightForm.chargedFineCrossing (star M.fieldRef)

/-- **The seed** `w̃` of the corner wire, in the coordinates `S` of `Y`. -/
abbrev cornerSeed (M : pair.ShoreMatrices C finite charts) : pair.rightSupport → ℂ := star M.fieldRef

include M in
theorem star_fieldRef_unit (s : pair.rightSupport) : star (star M.fieldRef s) * star M.fieldRef s = 1 := by
  simp only [Pi.star_apply, star_star]
  rw [mul_comm]; exact M.fieldRef_unit s

include M in
/-- The masked source `U_m` is an isometry and `Z₀ U_m = U_m`. -/
theorem maskedSource_laws :
    charts.right.maskedSourceᴴ * charts.right.maskedSource = 1 ∧
      cornerZ charts * charts.right.maskedSource = charts.right.maskedSource := by
  have iso := charts.right.maskedSource_isometry M.hadamard
  exact ⟨iso, by rw [cornerZ, Matrix.mul_assoc, iso, Matrix.mul_one]⟩

include M in
/-- **The coarse classes of columns pass the corner wire by the exchange**: the entries of their
passage through `Y` are `[a = b] · 1`. -/
theorem Ys_true_block (a b : (outerCodeFamily _ _ M.hL M.hR).X true) :
    passageBlock (M.Ys.pass true) a b = if a = b then 1 else 0 := by
  obtain ⟨-, -, -, hright, -⟩ := cornerProj_block M
  obtain ⟨iso, hZU⟩ := maskedSource_laws M
  change charts.right.maskedSourceᴴ * passageBlock (M.L1.pass true) a b * charts.right.maskedSource = _
  rw [Matrix.mul_assoc, ← hZU, ← Matrix.mul_assoc (passageBlock _ a b), hright]
  split_ifs
  · rw [hZU, iso]
  · simp

include M in
/-- **The corner passage is a passage**: its entries form a magic array of projections, it is
unitary, and the seed is transparent for it. -/
theorem cornerPass_laws :
    CheckerboardBlockProjections (cornerPass M) ∧
      (cornerPass M)ᴴ * cornerPass M = 1 ∧ cornerPass M * (cornerPass M)ᴴ = 1 ∧
      Transparent (cornerPass M) (cornerSeed M) ∧ cornerSeed M ≠ 0 := by
  have unit := star_fieldRef_unit M
  have blocks := charts.rightForm.chargedFineCrossing_blocks (star M.fieldRef) unit
  have pas := (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (cornerPass M)).2
    ⟨blocks.hermitian, blocks.idempotent, blocks.rowSum, blocks.columnSum⟩
  refine ⟨blocks, pas.1, pas.2.1, (charts.rightForm.chargedFineCrossing_units (star M.fieldRef) unit).1,
    fun h0 => ?_⟩
  obtain ⟨s⟩ := (inferInstance : Nonempty pair.rightSupport)
  have := unit s
  rw [show star M.fieldRef = 0 from h0] at this
  simp at this

include M in
/-- **The dual corner**: the entries of the passage of `C_R` through `Vᵛ` fix or kill `Z₀ᵀ`, the projection
onto `Ȳ`, from either side, and the entry at `(csup, csup)` is `Z₀ᵀ`. -/
theorem cornerProj_block_dual :
    passageBlock (M.Lv.pass true) charts.right.referenceClass charts.right.referenceClass = (cornerZ charts)ᵀ ∧
      ((cornerZ charts)ᵀ)ᴴ = (cornerZ charts)ᵀ ∧
      (∀ a b, (cornerZ charts)ᵀ * passageBlock (M.Lv.pass true) a b = if a = b then (cornerZ charts)ᵀ else 0) := by
  haveI := M.nonemptyT
  obtain ⟨hpt, -, hZh, hright, -⟩ := cornerProj_block M
  refine ⟨(M.Lv_mate true _ _).trans (congrArg transpose hpt), ?_, fun a b => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A j i) hZh
    simpa [Matrix.conjTranspose_apply] using this
  · rw [M.Lv_mate true, ← Matrix.transpose_mul, hright b a]
    by_cases h : a = b
    · subst h; repeat rw [if_pos rfl]
    · repeat rw [if_neg h]
      repeat rw [if_neg (Ne.symm h)]
      simp

/-- **Lemma 15.33 (7b), the corner wire.** At the matrices `M` of the left shore, with lists of the coarse
classes of columns adjoined and `p = γ_𝔯(e_{csup})`:
(1) `Y`, the range of the isometry `U_m` (the edge on the functions on the columns supported on `csup`),
has the projection `Z₀ = U 1_S U^*` of trace `|S|`, which fixes the image of every function supported on `S`;
(2) `V^p = p𝒩 ⊗ Y`: `l(p) r(p) = L_p ⊗ Z₀`, and on `𝒩 ⊗ Y` the two actions of `𝒩` are the two
multiplications of the first factor;
(3) the coarse classes of columns pass `Y` by the exchange, and the fine classes of rows pass `Y` by the
passage `c` (`cornerPass`), a unitary with a magic array of projections, so that they pass
`𝒩 ⊗ Y` by `1 ⊗ c` (`listPass`) commuting with both actions and with `l(p) r(p) = L_p ⊗ 1`;
(4) the seed `w̃ = f̄` is transparent for `c` and not zero, and the seed of the leg is `a U_m w̃`;
(5) likewise `(Vᵛ)^p = p𝒩 ⊗ Ȳ`, with `l(p) r(p) = L_p ⊗ Z₀ᵀ`, the two actions the multiplications of the first
factor, passed by the mate `c̄` with the transparent conjugate seed. -/
theorem corner_wire (k : ℕ) (r : Fin k) :
    let F := outerCodeFamily _ _ M.hL M.hR
    let p := placeOne F (listR k) r charts.right.referenceClass
    -- (1) the corner wire `Y`
    (charts.right.maskedSourceᴴ * charts.right.maskedSource = 1 ∧
      cornerZ charts = MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *
        MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) *
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ ∧
      cornerZ charts * cornerZ charts = cornerZ charts ∧ (cornerZ charts)ᴴ = cornerZ charts ∧
      (cornerZ charts).trace = pair.rightSupport.card ∧
      ∀ w : Fin q → ℂ, (∀ a, a ∉ pair.rightSupport → w a = 0) →
        cornerZ charts *ᵥ (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w) =
          MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w) ∧
    -- (2) `V^p = p𝒩 ⊗ Y`, and the two actions there
    (returnProj F (listR k) M.L1 p = listLeft F (listR k) p ⊗ₖ cornerZ charts ∧
      ∀ η, adjRight F (listR k) M.L1 η * ((1 : Matrix (F.Tup (listR k)) _ ℂ) ⊗ₖ cornerZ charts) =
          listRight F (listR k) η ⊗ₖ cornerZ charts ∧
        adjLeft F (listR k) η * ((1 : Matrix (F.Tup (listR k)) _ ℂ) ⊗ₖ cornerZ charts) =
          listLeft F (listR k) η ⊗ₖ cornerZ charts) ∧
    -- (3) the passages through `Y`
    ((∀ a b : F.X true, passageBlock (M.Ys.pass true) a b = if a = b then 1 else 0) ∧
      CheckerboardBlockProjections (cornerPass M) ∧
      (cornerPass M)ᴴ * cornerPass M = 1 ∧ cornerPass M * (cornerPass M)ᴴ = 1 ∧
      returnProj F (listR k) M.Ys p = listLeft F (listR k) p ⊗ₖ (1 : Matrix pair.rightSupport _ ℂ) ∧
      ∀ (a b : pair.rightSupport) η,
        passageBlock (listPass F (listR k) (cornerPass M)) a b * adjLeft F (listR k) η =
            adjLeft F (listR k) η * passageBlock (listPass F (listR k) (cornerPass M)) a b ∧
          passageBlock (listPass F (listR k) (cornerPass M)) a b * adjRight F (listR k) M.Ys η =
            adjRight F (listR k) M.Ys η * passageBlock (listPass F (listR k) (cornerPass M)) a b) ∧
    -- (4) the seed
    (Transparent (cornerPass M) (cornerSeed M) ∧ cornerSeed M ≠ 0 ∧
      ∃ a : ℂ, M.w = a • (charts.right.maskedSource * Matrix.of fun s (_ : Unit) => cornerSeed M s)) ∧
    -- (5) the dual corner wire
    (returnProj F (listR k) M.Lv p = listLeft F (listR k) p ⊗ₖ (cornerZ charts)ᵀ ∧
      (∀ η, adjRight F (listR k) M.Lv η * ((1 : Matrix (F.Tup (listR k)) _ ℂ) ⊗ₖ (cornerZ charts)ᵀ) =
        listRight F (listR k) η ⊗ₖ (cornerZ charts)ᵀ) ∧
      CheckerboardBlockProjections (SymPlGH.Paper.StepsDualYB.mate (cornerPass M)) ∧
      Transparent (SymPlGH.Paper.StepsDualYB.mate (cornerPass M)) (star (cornerSeed M))) := by
  intro F p
  obtain ⟨hpt, hidem, hZh, hright, hleft⟩ := cornerProj_block M
  obtain ⟨hptv, hZhv, hleftv⟩ := cornerProj_block_dual M
  obtain ⟨-, hidem', hherm', htr, -, hfix⟩ := pair.corner_of_cyclic C charts
  obtain ⟨hmagic, hu1, hu2, htrans, hne⟩ := cornerPass_laws M
  have hZ := charts.right.maskedSource_mul_conjTranspose
  have flips : F.PointFlips (listR k r) charts.right.referenceClass := M.flipsR
  have commYs : ∀ i (x y : F.X (listR k i)) (a b : pair.rightSupport),
      passageBlock (M.Ys.pass (listR k i)) x y * passageBlock (cornerPass M) a b =
        passageBlock (cornerPass M) a b * passageBlock (M.Ys.pass (listR k i)) x y := by
    intro i x y a b
    change passageBlock (M.Ys.pass true) x y * _ = _ * passageBlock (M.Ys.pass true) x y
    rw [Ys_true_block M]
    split_ifs <;> simp
  refine ⟨⟨(maskedSource_laws M).1, hZ, by rw [cornerZ, hZ]; exact hidem', hZh, by rw [cornerZ, hZ]; exact htr,
      fun w hw => by rw [cornerZ, hZ]; exact hfix w hw⟩,
    ⟨returnProj_corner M k r, fun η => ⟨adjRight_corner M k η, ?_⟩⟩,
    ⟨Ys_true_block M, hmagic, hu1, hu2, ?_, fun a b η => listPass_comm_of_blocks (listR k) M.Ys hmagic commYs a b η⟩,
    ⟨htrans, hne, ?_⟩, ⟨?_, fun η => adjRight_flip (listR k) M.Lv _ hZhv (fun i a b => hleftv a b) η, ?_, ?_⟩⟩
  · rw [adjLeft, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [returnProj_place (listR k) M.Ys r _ flips]
    congr 1
    refine (congrArg conjTranspose (Ys_true_block M charts.right.referenceClass charts.right.referenceClass)).trans ?_
    split_ifs with h
    · exact conjTranspose_one
    · exact absurd rfl h
  · obtain ⟨a, ha⟩ := M.seed_masked
    exact ⟨a, ha⟩
  · rw [returnProj_place (listR k) M.Lv r _ flips]
    congr 1
    exact (congrArg conjTranspose hptv).trans hZhv
  · exact (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (SymPlGH.Paper.StepsDualYB.mate_isPassage
      ((SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (cornerPass M)).2
        ⟨hmagic.hermitian, hmagic.idempotent, hmagic.rowSum, hmagic.columnSum⟩)))
  · exact htrans.star_mate

/-- **The action `ȷ(e_φ)` of a fine class of rows on the corner wire**, in the coordinates `S` of `Y`:
the compression `U_m^* P_φ U_m` of the diagonal projection of the fine class. -/
abbrev cornerJ (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (φ : pair.rightSupport) : Matrix pair.rightSupport pair.rightSupport ℂ :=
  charts.right.fineSourceCorner φ

/-- **The self-passage `σ` of the fine classes of rows** (Step 1). -/
abbrev fineSelf (M : pair.ShoreMatrices C finite charts) :
    Matrix (pair.rightSupport × pair.rightSupport) (pair.rightSupport × pair.rightSupport) ℂ :=
  (M.family.exchange false false).exchange

/-- **Lemma 15.34 (7c), the two squares.** The two actions `a(d ⊗ y) = ȷ(d) y` and `a'(y ⊗ d) = ȷ(d) y` of
the fine classes of rows on the corner wire `Y` commute with the passages (15.squares):
`c (1 ⊗ a) = (a ⊗ 1)(1 ⊗ c)(σ ⊗ 1)` and `c (1 ⊗ a') = (a' ⊗ 1)(1 ⊗ σ)(c ⊗ 1)`, written in entries
(`c = cornerPass`, `σ = fineSelf`). -/
theorem two_squares_core :
    (∀ x z d l t : pair.rightSupport, ∑ s, cornerPass M (x, z) (d, s) * cornerJ charts l s t =
      ∑ i, ∑ a, ∑ x', cornerJ charts i x x' * cornerPass M (x', z) (a, t) * fineSelf M (i, a) (d, l)) ∧
    (∀ x a d l t : pair.rightSupport, ∑ s, cornerPass M (x, a) (d, s) * cornerJ charts l s t =
      ∑ i, ∑ z, ∑ x', cornerJ charts i x x' * fineSelf M (i, a) (z, l) * cornerPass M (x', z) (d, t)) := by
  obtain ⟨hR, hL⟩ := M.X.transposedSquares charts.right charts.rightForm
  have hJ : ∀ l s t, cornerJ charts l s t =
      familyTranspose charts.rightForm.referenceSourceEndInclusion (s, t) l := by
    intro l s t
    rw [cornerJ, charts.rightForm.fineSourceCorner_eq_transpose M.hadamard l]
    rfl
  have hσ : fineSelf M = restrictProbePassage charts.rightForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing M.fieldRef))) :=
    M.family_RL
  simp only [hJ, hσ]
  exact ⟨fun x z d l t => hL x z d l t, fun x a d l t => hR x a d l t⟩

/-! ### Lemma 15.35 (7d): the host -/

/-- The chart of the host read on the corner in the coordinates of the masked source:
`K = (U_m ⊗ Ū_m)^* G_L`. -/
abbrev cornerSourceK (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (pair.rightSupport × pair.rightSupport) (pair.rightSupport × Fin q) ℂ :=
  (charts.right.maskedSource ⊗ₖ charts.right.maskedSource.map star)ᴴ *
    outerChartL (core D.presentation) (fineIncidence charts.right)

/-- **The chart of the host** `Z ⊆ End(V)`: `e_φ ⊗ e_y ↦ |csup|^{1/2} P_φ Ĉ E_yy Ĉ^*`, an isometry from
`D ⊗ L_{R,0}` (`G_L`). -/
abbrev hostZChart (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    Matrix (Fin q × Fin q) (pair.rightSupport × Fin q) ℂ :=
  outerChartL (core D.presentation) (fineIncidence charts.right)

/-- **The passage `c_Z = (1 ⊗ S)(σ ⊗ 1)` of the fine classes of rows through the host**, `S` the
compression of the four-cycle. -/
abbrev hostZPass (M : pair.ShoreMatrices C finite charts) :
    Matrix ((pair.rightSupport × Fin q) × pair.rightSupport) (pair.rightSupport × (pair.rightSupport × Fin q)) ℂ :=
  sHostMatrix (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard)

include M in
/-- **Lemma 15.35 (7d), the algebra and the passage.** The host `Z` is the range of the isometry `G_L` in
`End(V) = V ⊗ Vᵛ`; it is closed under the product of matrices and contains the identity: the
composition of two matrices of `Z` is `a^{-1/2}` times the image of their product in `D ⊗ L_{R,0}`, and
the image of `𝟙` is `a^{1/2}` times the identity. The passage `c_Z = (1 ⊗ S)(σ ⊗ 1)` is an isometry for
which the identity (the vector `𝟙 ⊗ 𝟙`) is transparent; on the matrices of the corner wire, read in
the coordinates of `U_m`, it is the passage `ĉ` through `End(Y)` made of `c` and its mate. With the
lists of `C_R` adjoined, `(V Vᵛ)^p = p𝒩 ⊗ Z`: in the coordinates of `Z` the projection of the string
returning to `p` is `L_p ⊗ 1`. -/
theorem host_algebra_core (k : ℕ) (r : Fin k) :
    let F := outerCodeFamily _ _ M.hL M.hR
    (hostZChart charts)ᴴ * hostZChart charts = 1 ∧
    hostZChart charts * hostMul charts.right charts.rightForm M.hadamard =
      (chartUnitScale (Fin q) pair.rightSupport)⁻¹ • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
            (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) *
        (hostZChart charts ⊗ₖ hostZChart charts)) ∧
    hostZChart charts * onesCol (pair.rightSupport × Fin q) =
      chartUnitScale (Fin q) pair.rightSupport • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) ∧
    (hostZPass M)ᴴ * hostZPass M = 1 ∧
    returnProj F (listR k) (M.DL.tensor M.AR) (placeOne F (listR k) r charts.right.referenceClass) =
      listLeft F (listR k) (placeOne F (listR k) r charts.right.referenceClass) ⊗ₖ
        (1 : Matrix (pair.rightSupport × Fin q) _ ℂ) ∧
    ((cornerSourceK charts ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * hostZPass M *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (cornerSourceK charts)ᴴ) =
        reverseEndPassage (checkerboardMatePassage (cornerPass M))) := by
  intro F
  have hσ : fineSelf M = restrictProbePassage charts.rightForm.referenceSourceEndInclusion
      (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing M.fieldRef))) :=
    M.family_RL
  refine ⟨M.chart_iso, outerChartL_mul_hostMul charts.right charts.rightForm M.hadamard,
    outerChartL_mul_onesCol charts.right M.hadamard,
    sHostMatrix_isometry _ _ M.shostLaws.r_iso M.shostLaws.s_iso, ?_, ?_⟩
  · have flips : F.PointFlips (listR k r) charts.right.referenceClass := M.flipsR
    rw [returnProj_place (listR k) (M.DL.tensor M.AR) r _ flips]
    congr 1
    refine (congrArg conjTranspose (M.host_point charts.right.referenceClass)).trans ?_
    split_ifs with h
    · exact conjTranspose_one
    · exact absurd rfl h
  · have h := M.X.hostCorner_eq_cable charts.right charts.rightForm
    simp only at h
    rw [hostZPass, hσ]
    exact h

/-- The entries of `c_Z` are the products of the entries of `σ` and of `S`: `c_Z` passes `D` and then
`L_{R,0}`. -/
theorem hostPass_eq_successive :
    hostZPass M = successiveCarrierPassage (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard) := by
  ext ⟨⟨a', y⟩, a⟩ ⟨d, ⟨l, z⟩⟩
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (fineSelf M)
    (fourCycleS charts.right charts.rightForm M.hadamard) a d) (a', y)) (l, z)
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [hostZPass, sHostMatrix, Matrix.of_apply, passageBlock]

include M in
/-- **The identity of the host is transparent for `c_Z`**: the unit `𝟙 ⊗ 𝟙` of `D ⊗ L_{R,0}`. -/
theorem hostPass_unit : Transparent (hostZPass M) (fun _ => 1) := by
  have hr := M.shostLaws.r_unitThrough
  have hs := M.shostLaws.s_unitThrough
  have er : ∀ e d (a' : pair.rightSupport), ∑ l, fineSelf M (a', e) (d, l) = if e = d then 1 else 0 := by
    intro e d a'
    have := congrFun (congrFun hr (a', e)) d
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  have es : ∀ a e (y : Fin q), ∑ z, fourCycleS charts.right charts.rightForm M.hadamard (y, a) (e, z) =
      if a = e then 1 else 0 := by
    intro a e y
    have := congrFun (congrFun hs (y, a)) e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  intro a d
  funext ⟨a', y⟩
  simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_prod_type, passageBlock, hostZPass, sHostMatrix,
    Matrix.of_apply]
  have key : ∀ e, ∑ l, ∑ z, fineSelf M (a', e) (d, l) *
      fourCycleS charts.right charts.rightForm M.hadamard (y, a) (e, z) =
      (if e = d then 1 else 0) * (if a = e then 1 else 0) := by
    intro e; rw [← er e d a', ← es a e y, Finset.sum_mul_sum]
  have e1 : ∀ l, ∑ z, ∑ e, fineSelf M (a', e) (d, l) *
      fourCycleS charts.right charts.rightForm M.hadamard (y, a) (e, z) =
      ∑ e, ∑ z, fineSelf M (a', e) (d, l) * fourCycleS charts.right charts.rightForm M.hadamard (y, a) (e, z) :=
    fun l => Finset.sum_comm
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_comm, Finset.sum_congr rfl fun e _ => key e]
  by_cases h : a = d
  · subst h; simp
  · simp [h, Ne.symm h]

set_option maxHeartbeats 1000000 in
include M in
/-- **The passage of the host respects its product** (Lemma 15.35): `c_Z (1 ⊗ m_Z) = (m_Z ⊗ 1) c_{Z ⊗ Z}`. -/
theorem hostPass_mul :
    CommutesPass (successiveCarrierPassage (hostZPass M) (hostZPass M)) (hostZPass M)
      (hostMul charts.right charts.rightForm M.hadamard) := by
  have L := M.shostLaws
  have hr : CommutesPass (successiveCarrierPassage (fineSelf M) (fineSelf M)) (fineSelf M)
      (coordinateCopy (C := pair.rightSupport))ᴴ := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat]
    have e := L.r_through
    simp only [Matrix.mul_assoc] at e ⊢
    exact e
  have hs : CommutesPass (successiveCarrierPassage (fourCycleS charts.right charts.rightForm M.hadamard)
      (fourCycleS charts.right charts.rightForm M.hadamard)) (fourCycleS charts.right charts.rightForm M.hadamard)
      (coordinateCopy (C := Fin q))ᴴ := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat]
    have e := L.s_through
    simp only [Matrix.mul_assoc] at e ⊢
    exact e
  have hu : CommutesPass (successiveCarrierPassage (fourCycleS charts.right charts.rightForm M.hadamard) (fineSelf M))
      (successiveCarrierPassage (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard))
      (transitS charts.right charts.rightForm M.hadamard)ᴴ := by
    unfold CommutesPass
    rw [Carrier.successiveCarrierPassage_eq_assocMat, Carrier.successiveCarrierPassage_eq_assocMat]
    have e := congrArg (fun T => Carrier.assocMat pair.rightSupport (Fin q) pair.rightSupport * T) L.braid
    simp only [Matrix.mul_assoc] at e ⊢
    rw [e, ← Matrix.mul_assoc (Carrier.assocMat pair.rightSupport (Fin q) pair.rightSupport),
      (assocMat_unitary).2, Matrix.one_mul]
  have c1 := (commutesPass_assoc (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard)
    (successiveCarrierPassage (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard))).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have c2 := (CommutesPass.passOne (cX := fineSelf M)).passKron (commutesPass_assoc
    (fourCycleS charts.right charts.rightForm M.hadamard) (fineSelf M) (fourCycleS charts.right charts.rightForm M.hadamard))
  have c3 := (CommutesPass.passOne (cX := fineSelf M)).passKron
    (hu.passKron (CommutesPass.passOne (cX := fourCycleS charts.right charts.rightForm M.hadamard)))
  have c4 := (CommutesPass.passOne (cX := fineSelf M)).passKron ((commutesPass_assoc (fineSelf M)
    (fourCycleS charts.right charts.rightForm M.hadamard) (fourCycleS charts.right charts.rightForm M.hadamard)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2)
  have c5 := commutesPass_assoc (fineSelf M) (fineSelf M)
    (successiveCarrierPassage (fourCycleS charts.right charts.rightForm M.hadamard)
      (fourCycleS charts.right charts.rightForm M.hadamard))
  have c6 := hr.passKron hs
  have chain := ((((c1.passComp c2).passComp c3).passComp c4).passComp c5).passComp c6
  have heq : hostMul charts.right charts.rightForm M.hadamard =
      ((coordinateCopy (C := pair.rightSupport))ᴴ ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) *
        (Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q × Fin q) *
          (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
              (Carrier.assocMat pair.rightSupport (Fin q) (Fin q))ᴴ) *
            (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
                ((transitS charts.right charts.rightForm M.hadamard)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
              (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
                  Carrier.assocMat (Fin q) pair.rightSupport (Fin q)) *
                (Carrier.assocMat pair.rightSupport (Fin q) (pair.rightSupport × Fin q))ᴴ)))) := by
    rw [hostMul, Fine.openedMul_copy_eq_chain]
    rw [show ((coordinateCopy (C := pair.rightSupport))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (pair.rightSupport × pair.rightSupport) _ ℂ) ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) =
        (coordinateCopy (C := pair.rightSupport))ᴴ ⊗ₖ (coordinateCopy (C := Fin q))ᴴ by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  rw [hostPass_eq_successive, heq]
  exact chain

end Corner

end SymPlGH.Paper.Section15Steps
