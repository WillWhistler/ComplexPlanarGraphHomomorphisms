module

public import SymPlGH.Paper.Section15SameKindCutLeft
public import SymPlGH.Paper.Section15SameKindCloseRight
public import SymPlGH.Paper.Section15T2eFullOfRuns
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesT3_1572ArcProduct

/-!
# Lemma 15.75 (T2e): the closures of an operator of the kind are operators of the same kind

For `T = T₁ T′` and an operator `K` of the kind of (T2e) on `eT`, the cut `(L_e ⊗ 1) T K₀ T` of a combination `K₀` of
maps of the lifts on the string:

* `stringLiftOp_closeRightStr`: **the closure of the last letters from the right of a map of the lifts is a map of the
  lifts**, the letters closed one after the other;
* `cutKindOp_closeRightStr`: **the closure of the letters of `T′` from the right of `K` is an operator of the kind on
  `eT₁`**: `L_e ⊗ 1` and the projection of `T₁` placed in front of `T′` pass the closure, and the projection of `T`
  absorbs that of `T₁`;
* `sameKindClosures_of_path`: **the closures of an operator of the kind from the left and from the right are operators
  of the same kind** (`SameKindClosures`), along every path from the cut `e` to the cut `ẽ = f` through `T₁`.

Paper: Lemma 15.75 (T2e), *closures in any order*, *the closure from the left*.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

variable {κ : Type}

/-- The closure of no letter from the right is the operator read along `T₁ ∅ = T₁`. -/
theorem closeRightStr_nil_eq (T₁ : List κ)
    (Y : Matrix (Fin k × (DWn) (T₁ ++ []).length) (Fin k × (DWn) (T₁ ++ []).length) ℂ)
    (hn : (T₁ ++ ([] : List κ)).length = T₁.length) :
    closeRightStr T₁ [] Y = Y.submatrix (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm)))
      (Prod.map id (Equiv.cast (congrArg (DWn) hn.symm))) := by
  have hs : ∀ a : (DWn) T₁.length, (dwSplit (q := q) T₁ ([] : List κ)).symm (a, ()) =
      Equiv.cast (congrArg (DWn) hn.symm) a := by
    intro a
    rw [Equiv.symm_apply_eq, dwSplit_nil_cast]
  rw [closeRightStr_eq_ptrR]
  ext ⟨i, a⟩ ⟨i', b⟩
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply, numSplit_symm_apply,
    Prod.map_apply, id]
  rw [← hs, ← hs]
  exact Fintype.sum_unique (ι := Unit)
    (fun x => Y (i, (dwSplit T₁ ([] : List κ)).symm (a, x)) (i', (dwSplit T₁ ([] : List κ)).symm (b, x)))

/-- **The closure of the last letters from the right of a map of the lifts on a string is a map of the lifts**
(Lemma 15.75 (T2e), *closures in any order*): the letters of `T′` closed one after the other, the last first. -/
theorem stringLiftOp_closeRightStr : ∀ (ys T₁ : List κ)
    (Y : Matrix (Fin k × (DWn) (T₁ ++ ys).length) (Fin k × (DWn) (T₁ ++ ys).length) ℂ),
    SLO (T₁ ++ ys).length Y → SLO T₁.length (closeRightStr T₁ ys Y)
  | [], T₁, Y, hY => by
    have hn : (T₁ ++ ([] : List κ)).length = T₁.length := by simp
    rw [closeRightStr_nil_eq T₁ Y hn]
    exact (stringLiftMap_iff M xfer roots conj keep positive d lxfer hpc hper R _ _).1
      (((stringLiftMap_iff M xfer roots conj keep positive d lxfer hpc hper R _ _).2 hY).cast
        M xfer roots conj keep positive d lxfer hpc hper R hn hn)
  | y :: ys, T₁, Y, hY => by
    rw [closeRightStr_cons]
    have hl : (T₁ ++ y :: ys).length = ((T₁ ++ [y]) ++ ys).length := by simp
    have hY' : SLO ((T₁ ++ [y]) ++ ys).length
        (Y.submatrix (Prod.map id (dwAssoc T₁ [y] ys)) (Prod.map id (dwAssoc T₁ [y] ys))) := by
      have h := ((stringLiftMap_iff M xfer roots conj keep positive d lxfer hpc hper R _ _).2 hY).cast
        M xfer roots conj keep positive d lxfer hpc hper R hl hl
      rw [dwAssoc_eq_cast]
      exact (stringLiftMap_iff M xfer roots conj keep positive d lxfer hpc hper R _ _).1 h
    exact stringLiftOp_closeRight_single M xfer roots conj keep positive d lxfer hpc hper R T₁ y
      (stringLiftOp_closeRightStr ys (T₁ ++ [y]) _ hY')

/-- **The closure of the last letters maps the combinations of maps of the lifts into the combinations of maps of
the lifts.** -/
theorem closeRight_mem_span (T₁ ys : List κ)
    {Y : Matrix (Fin k × (DWn) (T₁ ++ ys).length) (Fin k × (DWn) (T₁ ++ ys).length) ℂ}
    (hY : Y ∈ Submodule.span ℂ {X | SLO (T₁ ++ ys).length X}) :
    closeRightStr T₁ ys Y ∈ Submodule.span ℂ {X | SLO T₁.length X} := by
  induction hY using Submodule.span_induction with
  | mem X hX =>
    exact Submodule.subset_span (stringLiftOp_closeRightStr M xfer roots conj keep positive d lxfer hpc hper R ys T₁ X hX)
  | zero =>
    have h0 : closeRightStr T₁ ys
        (0 : Matrix (Fin k × (DWn) (T₁ ++ ys).length) (Fin k × (DWn) (T₁ ++ ys).length) ℂ) = 0 := by
      ext a b
      simp [closeRightStr]
    rw [h0]
    exact Submodule.zero_mem _
  | add X X' _ _ h h' =>
    have e : closeRightStr T₁ ys (X + X') = closeRightStr T₁ ys X + closeRightStr T₁ ys X' := by
      ext a b
      simp [closeRightStr, Finset.sum_add_distrib]
    rw [e]
    exact Submodule.add_mem _ h h'
  | smul c X _ h =>
    have e : closeRightStr T₁ ys (c • X) = c • closeRightStr T₁ ys X := by
      ext a b
      simp [closeRightStr, Finset.mul_sum]
    rw [e]
    exact Submodule.smul_mem _ c h

set_option maxHeartbeats 800000 in
/-- **The closure of the letters of `T′` from the right leaves an operator of the kind** (Lemma 15.75 (T2e)): for an
operator `(L_e ⊗ 1) T K₀ T` of the kind on `eT`, `T = T₁ T′`, its closure over `T′` is `(L_e ⊗ 1) T₁ K₁ T₁` with `K₁`
the closure of `T K₀ T`. -/
theorem cutKindOp_closeRightStr (O : OuterOpening (shoreFamily M)) (xs ys : List (Cs.X pieceSort))
    (e : Fin k → ℂ) (K : Matrix (Fin k × (DWn) (xs ++ ys).length) (Fin k × (DWn) (xs ++ ys).length) ℂ)
    (hK : CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K) :
    CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr xs ys K) := by
  obtain ⟨K₀, hK₀, rfl⟩ := hK
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set N := numSplit (k := k) (q := q) xs ys with hN
  set pad : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ →
      Matrix (Fin k × (DWn) (xs ++ ys).length) (Fin k × (DWn) (xs ++ ys).length) ℂ :=
    fun A => (A ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)).submatrix N N with hpad
  have hpm : ∀ A B, pad A * pad B = pad (A * B) := by
    intro A B
    simp only [hpad]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hL : pad (LA e ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) =
      LA e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ) :=
    (kron_one_numSplit xs ys (LA e)).symm
  have hmid : PS (xs ++ ys) * pad (PS xs) = PS (xs ++ ys) :=
    pieceString_mul_placeBetween_mid M xfer roots conj keep positive d lxfer hpc R [] xs ys
  have hmid' : pad (PS xs) * PS (xs ++ ys) = PS (xs ++ ys) := by
    have h := congrArg Matrix.conjTranspose hmid
    rw [Matrix.conjTranspose_mul, chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R] at h
    have hp : (pad (PS xs))ᴴ = pad (PS xs) := by
      simp only [hpad]
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R]
    rw [hp] at h
    exact h
  set Z := PS (xs ++ ys) * K₀ * PS (xs ++ ys) with hZ
  have hkey : (LA e ⊗ₖ (1 : Matrix ((DWn) (xs ++ ys).length) ((DWn) (xs ++ ys).length) ℂ)) * PS (xs ++ ys) * K₀ *
      PS (xs ++ ys) = pad ((LA e ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * PS xs) * Z * pad (PS xs) := by
    rw [← hpm, hL, hZ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pad (PS xs)) (PS (xs ++ ys)), hmid', hmid]
  have hPS : PS (xs ++ ys) ∈ Submodule.span ℂ {X | SLO (xs ++ ys).length X} :=
    Submodule.subset_span (stringLiftOp_pieceString M xfer roots conj keep positive d lxfer hpc hper R O (xs ++ ys))
  refine ⟨closeRightStr xs ys Z, closeRight_mem_span M xfer roots conj keep positive d lxfer hpc hper R xs ys
    (span_stringLiftOp_mul M xfer roots conj keep positive d lxfer hpc hper R
      (span_stringLiftOp_mul M xfer roots conj keep positive d lxfer hpc hper R hPS hK₀) hPS), ?_⟩
  rw [hkey]
  exact closeRightStr_pad_mul xs ys _ _ Z

/-- **Lemma 15.75 (T2e): the closures of an operator of the kind are operators of the same kind**, in the form
consumed by (T2e): for `T = T₁ T′`, the cuts `e` and `ẽ = f` under `k₀` and `k₁`, and a path from `e` to `f` through
the letters of `T₁`, the closure of an operator of the kind on `eT` from the left is of the kind on `ẽT′`, and from
the right of the kind on `eT₁` (`SameKindClosures`). -/
theorem sameKindClosures_of_path (O : OuterOpening (shoreFamily M)) :
    ∀ (xs ys : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ)
      (p : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O k₀ e →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O k₁ f →
      ChartClosePath M xfer roots conj keep positive d lxfer hpc R O xs e f p →
      SameKindClosures M xfer roots conj keep positive d lxfer hpc hper R xs ys e f :=
  fun xs ys _ _ e f p _ _ hp K hK =>
    ⟨cutKindOp_closeLeftStr M xfer roots conj keep positive d lxfer hpc hper R O ys xs e f p hp K hK,
      cutKindOp_closeRightStr M xfer roots conj keep positive d lxfer hpc hper R O xs ys e K hK⟩

end SymPlGH.Paper.Section15Steps
