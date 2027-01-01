module

public import SymPlGH.Paper.Section15PiecesT3_1572InsTail

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the slices of a word factor through the unit

For a string `A B` of pieces and the unit `u` of `𝖠₀`:

* `stringSlices_factor`: the slices of the word `a b` of `A B` are the product of those of `a u` and of `u b`, the
  unit `u` on the letters of `B`, then on those of `A`;
* `stringSlices_factor3`: for a string `P A B`, the slices of `p a b` are the product of those of `p a u` and of
  `u u b`.

Paper: Lemma 15.76, the proof; Lemma 15.75, *the algebra of a string*.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc u

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

/-! ### Regrouping a product of sums of Kronecker products -/

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The product of two sums of Kronecker products over the pairs of two groups of coordinates**, regrouped by the
first coordinate of the first factor and the second of the second. -/
theorem kron_sum_regroup {X Y m n : Type} [Fintype X] [Fintype Y] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (uX : X → ℂ) (uY : Y → ℂ) (A : X → Matrix m m ℂ) (C : Y → Matrix m m ℂ)
    (S : X × Y → Matrix n n ℂ) :
    (∑ q : X × Y, (uY q.2 • A q.1) ⊗ₖ S q) * (∑ r : X × Y, (uX r.1 • C r.2) ⊗ₖ S r) =
      ∑ x, ∑ y, (A x * C y) ⊗ₖ ((∑ y', uY y' • S (x, y')) * (∑ x', uX x' • S (x', y))) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_kronecker, smul_smul, Fintype.sum_prod_type, Matrix.kronecker_smul, gap_kron_finsum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x1 _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

/-! ### The step: a first letter in front of a factorised word -/

/-- **A factorisation of the slices of a word, through the unit, and its blocks** for a splitting `e` of the coordinates
of the word into two groups. -/
structure SliceSplit (n : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X × Y ≃ WL (zw n)) (uX : X → ℂ) (uY : Y → ℂ) : Prop where
  blocks : ∃ (PX : X → X → Matrix DW DW ℂ) (PY : Y → Y → Matrix DW DW ℂ),
    (∀ x x' y y', PBw (zw n) (e (x, y)) (e (x', y')) = PX x x' * PY y y') ∧
    (∀ x', ∑ x, uX x • PX x x' = uX x' • (1 : Matrix DW DW ℂ)) ∧
    (∀ y', ∑ y, uY y • PY y y' = uY y' • (1 : Matrix DW DW ℂ))
  factor : ∀ x y, Sl n (e (x, y)) = (∑ y', uY y' • Sl n (e (x, y'))) * (∑ x', uX x' • Sl n (e (x', y)))


/-- The slices of a word with a first letter, over a splitting of the rest. -/
theorem consSlice_split (n : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X × Y ≃ WL (zw n)) (l : (Z₀).L) (W : WL (zw n)) :
    consSlice M xfer roots conj keep positive d hpc n l W = ∑ q, (B₀ l * PBw (zw n) W (e q)) ⊗ₖ Sl n (e q) := by
  unfold consSlice
  exact (e.sum_comp _).symm

include hu hB in
/-- **The step of the factorisation of the slices**: a first letter in front of a factorised word. -/
theorem sliceSplit_cons (n : ℕ) {X Y X' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype X'] [DecidableEq X'] (e : X × Y ≃ WL (zw n)) (uX : X → ℂ) (uY : Y → ℂ)
    (h : SliceSplit M xfer roots conj keep positive d hpc n e uX uY)
    (eX : (Z₀).L × X ≃ X') (e' : X' × Y ≃ WL (zw (n + 1)))
    (he' : ∀ l x y, e' (eX (l, x), y) = zcons M xfer roots conj keep positive d hpc n (l, e (x, y)))
    (uX' : X' → ℂ) (huX' : ∀ l x, uX' (eX (l, x)) = u l * uX x) :
    SliceSplit M xfer roots conj keep positive d hpc (n + 1) e' uX' uY := by
  obtain ⟨PX, PY, hblk, hux, huy⟩ := h.blocks
  refine ⟨⟨fun p p' => bundleBlock M xfer roots conj keep positive d hpc (eX.symm p).1 (eX.symm p').1 *
      PX (eX.symm p).2 (eX.symm p').2, PY, ?_, ?_, huy⟩, ?_⟩
  · intro p p' y y'
    obtain ⟨⟨l, x⟩, rfl⟩ := eX.surjective p
    obtain ⟨⟨l', x'⟩, rfl⟩ := eX.surjective p'
    rw [he', he', passBlockDW_succ, hblk]
    simp only [Equiv.symm_apply_apply, Matrix.mul_assoc]
  · intro p'
    obtain ⟨⟨l', x'⟩, rfl⟩ := eX.surjective p'
    rw [← eX.sum_comp, Fintype.sum_prod_type, huX']
    simp only [Equiv.symm_apply_apply, huX']
    have e1 : ∀ l x, (u l * uX x) • (bundleBlock M xfer roots conj keep positive d hpc l l' * PX x x') =
        (u l • bundleBlock M xfer roots conj keep positive d hpc l l') * (uX x • PX x x') := by
      intro l x
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [e1, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [bundleBlock_unit M xfer roots conj keep positive d hpc hu, hux, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
  · intro p y
    obtain ⟨⟨l, x⟩, rfl⟩ := eX.surjective p
    have hF : ∑ y', uY y' • consSlice M xfer roots conj keep positive d hpc n l (e (x, y')) =
        ∑ q, (uY q.2 • (B₀ l * PX x q.1)) ⊗ₖ Sl n (e q) := by
      have h1 : ∀ y', uY y' • consSlice M xfer roots conj keep positive d hpc n l (e (x, y')) =
          ∑ q, (uY y' • (B₀ l * PBw (zw n) (e (x, y')) (e q))) ⊗ₖ Sl n (e q) := by
        intro y'
        rw [consSlice_split M xfer roots conj keep positive d hpc n e, Finset.smul_sum]
        simp only [Matrix.smul_kronecker]
      rw [Finset.sum_congr rfl fun y' _ => h1 y', Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← gap_finsum_kron]
      refine congrArg (· ⊗ₖ Sl n (e q)) ?_
      calc ∑ y', uY y' • (B₀ l * PBw (zw n) (e (x, y')) (e q))
          = (B₀ l * PX x q.1) * ∑ y', uY y' • PY y' q.2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [show e q = e (q.1, q.2) from rfl, hblk, Matrix.mul_smul, Matrix.mul_assoc]
        _ = uY q.2 • (B₀ l * PX x q.1) := by rw [huy, Matrix.mul_smul, Matrix.mul_one]
    have hG : ∑ l', ∑ x', (u l' * uX x') • consSlice M xfer roots conj keep positive d hpc n l' (e (x', y)) =
        ∑ q, (uX q.1 • PY y q.2) ⊗ₖ Sl n (e q) := by
      have h1 : ∀ l' x', (u l' * uX x') • consSlice M xfer roots conj keep positive d hpc n l' (e (x', y)) =
          ∑ q, ((u l' * uX x') • (B₀ l' * PBw (zw n) (e (x', y)) (e q))) ⊗ₖ Sl n (e q) := by
        intro l' x'
        rw [consSlice_split M xfer roots conj keep positive d hpc n e, Finset.smul_sum]
        simp only [Matrix.smul_kronecker]
      rw [Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun x' _ => h1 l' x']
      rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_congr rfl fun l' _ => (gap_finsum_kron _ _).symm, ← gap_finsum_kron]
      refine congrArg (· ⊗ₖ Sl n (e q)) ?_
      calc ∑ l', ∑ x', (u l' * uX x') • (B₀ l' * PBw (zw n) (e (x', y)) (e q))
          = (∑ l', u l' • B₀ l') * ((∑ x', uX x' • PX x' q.1) * PY y q.2) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [show e q = e (q.1, q.2) from rfl, hblk]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            rw [mul_comm (uX x') (u l')]
        _ = uX q.1 • PY y q.2 := by rw [hB, Matrix.one_mul, hux, Matrix.smul_mul, Matrix.one_mul]
    have hS : ∀ y'', Sl (n + 1) (e' (eX (l, x), y'')) =
        (consSlice M xfer roots conj keep positive d hpc n l (e (x, y''))).submatrix
          (strAppendEquiv [false, true] (doubledWord n)) (strAppendEquiv [false, true] (doubledWord n)) := by
      intro y''
      rw [he']
      rfl
    have hS' : ∀ p', uX' p' • Sl (n + 1) (e' (p', y)) =
        (uX' p' • consSlice M xfer roots conj keep positive d hpc n (eX.symm p').1 (e ((eX.symm p').2, y))).submatrix
          (strAppendEquiv [false, true] (doubledWord n)) (strAppendEquiv [false, true] (doubledWord n)) := by
      intro p'
      obtain ⟨⟨l', x'⟩, rfl⟩ := eX.surjective p'
      rw [he', Equiv.symm_apply_apply]
      rfl
    rw [hS, Finset.sum_congr rfl fun y'' _ => by rw [hS y''], Finset.sum_congr rfl fun p' _ => hS' p']
    simp only [← gap_submatrix_smul_sum, ← gap_submatrix_sum]
    rw [Matrix.submatrix_mul_equiv]
    refine congrArg (fun X : Matrix (DW × (Tn) n) (DW × (Tn) n) ℂ => X.submatrix (strAppendEquiv [false, true] (doubledWord n))
      (strAppendEquiv [false, true] (doubledWord n))) ?_
    rw [← eX.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, huX']
    have hreg := kron_sum_regroup uX uY (fun x'' => B₀ l * PX x x'') (fun y₄ => PY y y₄) (fun q => Sl n (e q))
    simp only at hreg
    rw [hF, hG, hreg, consSlice_split M xfer roots conj keep positive d hpc n e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun y₄ _ => ?_
    rw [← h.factor, hblk, Matrix.mul_assoc]

/-- The coordinates of the word of the empty string are a point. -/
instance wordL_zwNil_unique {ι : Type} : Unique (WL (zw ([] : List ι).length)) := inferInstanceAs (Unique Unit)

/-- A factorisation of the slices, read along a relabelling of the first group of coordinates. -/
theorem sliceSplit_reindex (n : ℕ) {X Y X' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype X'] [DecidableEq X'] (e : X × Y ≃ WL (zw n)) (uX : X → ℂ) (uY : Y → ℂ)
    (h : SliceSplit M xfer roots conj keep positive d hpc n e uX uY) (f : X' ≃ X) (e' : X' × Y ≃ WL (zw n))
    (he' : ∀ x y, e' (x, y) = e (f x, y)) (uX' : X' → ℂ) (hu' : ∀ x, uX' x = uX (f x)) :
    SliceSplit M xfer roots conj keep positive d hpc n e' uX' uY := by
  obtain ⟨PX, PY, hblk, hux, huy⟩ := h.blocks
  refine ⟨⟨fun x x' => PX (f x) (f x'), PY, fun x x' y y' => by rw [he', he', hblk], fun x' => ?_, huy⟩,
    fun x y => ?_⟩
  · simp only [hu']
    rw [f.sum_comp (fun x => uX x • PX x (f x')), hux]
  · simp only [he', hu']
    rw [h.factor, f.sum_comp (fun x => uX x • Sl n (e (x, y)))]

include hu hB in
/-- **The slices of a word of `A B` factor through the unit**: those of `a b` are the product of those of `a u` and of
`u b`, the unit `u` of `𝖠₀` on the letters of `B`, then on those of `A`. -/
theorem sliceSplit_append {ι : Type} (B : List ι) : ∀ A : List ι,
    SliceSplit M xfer roots conj keep positive d hpc (A ++ B).length (σw A B).symm (Su A.length) (Su B.length)
  | [] => by
    refine ⟨⟨fun _ _ => 1, fun y y' => PBw (zw B.length) y y', fun x x' y y' => ?_, fun x' => ?_,
      passBlockDW_unitWord M xfer roots conj keep positive d hpc hu B.length⟩, fun x y => ?_⟩
    · rw [Matrix.one_mul]
      rfl
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      rfl
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      change Sl B.length y = (∑ y', Su B.length y' • Sl B.length y') * ((1 : ℂ) • Sl B.length y)
      rw [stringSlices_unitWord M xfer roots conj keep positive d hpc hu hB, Matrix.one_mul, one_smul]
  | y :: A => sliceSplit_cons M xfer roots conj keep positive d hpc hu hB (A ++ B).length (σw A B).symm (Su A.length)
      (Su B.length) (sliceSplit_append B A) (zcons M xfer roots conj keep positive d hpc A.length) (σw (y :: A) B).symm
      (fun l x y' => wsplit_symm_zcons M xfer roots conj keep positive d hpc y A B l x y') (Su (y :: A).length)
      (fun l x => stringUnitVec_succ M xfer roots conj keep positive d hpc A.length l x)

/-- The coordinates of the word of `P (A B)` in three groups. -/
def wsplit3 {ι : Type} (P A B : List ι) :
    (WL (zw P.length) × WL (zw A.length)) × WL (zw B.length) ≃ WL (zw (P ++ (A ++ B)).length) :=
  ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (σw A B).symm)).trans (σw P (A ++ B)).symm

include hu hB in
/-- **The slices of a word of `P A B` factor through the unit**: those of `p a b` are the product of those of
`p a u` and of `u u b`. -/
theorem sliceSplit_append3 {ι : Type} (A B : List ι) : ∀ P : List ι,
    SliceSplit M xfer roots conj keep positive d hpc (P ++ (A ++ B)).length (wsplit3 M xfer roots conj keep positive d hpc P A B)
      (fun pa => Su P.length pa.1 * Su A.length pa.2) (Su B.length)
  | [] => sliceSplit_reindex M xfer roots conj keep positive d hpc (A ++ B).length (σw A B).symm (Su A.length)
      (Su B.length) (sliceSplit_append M xfer roots conj keep positive d hpc hu hB B A) (Equiv.uniqueProd _ _) _
      (fun x y => rfl) _ (fun x => by
        change Su 0 x.1 * Su A.length x.2 = Su A.length x.2
        rw [stringUnitVec_zero, one_mul])
  | y :: P => sliceSplit_cons M xfer roots conj keep positive d hpc hu hB (P ++ (A ++ B)).length
      (wsplit3 M xfer roots conj keep positive d hpc P A B) (fun pa => Su P.length pa.1 * Su A.length pa.2)
      (Su B.length) (sliceSplit_append3 A B P)
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (zcons M xfer roots conj keep positive d hpc P.length)
        (Equiv.refl _)))
      (wsplit3 M xfer roots conj keep positive d hpc (y :: P) A B) (fun l x b => rfl) _
      (fun l x => by
        change Su (P.length + 1) (zcons M xfer roots conj keep positive d hpc P.length (l, x.1)) * Su A.length x.2 = _
        rw [stringUnitVec_succ, mul_assoc])

end SymPlGH.Paper.Section15Steps
