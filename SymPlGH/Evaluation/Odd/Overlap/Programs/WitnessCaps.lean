module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CapSupport
public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestSteps
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity

/-!
# The compressed input of a label tuple and its cap order

The proof of Theorem 15.22: at specified `z` both product lists are updated from the tables
and the next level is invoked on their overlap; at `j=0` the support is the conjunction of bounded
nonzero-block relations; if two end corners differ they are disjoint for this site resolution, so the
pairing vanishes, and otherwise both are replaced by the smaller corner.

For an overlap input `x` and labels `z`, `compY x z` is the compressed pair over the corners chosen by
`z`; the record is its overlap. The test records are overlaps of the twisted compressed spinors on
the test words of `compY x z` (`CommutationStatement`: the compression of a test input at its
labels is the test input of the compression). Under the kernel identity and this commutation:
* the norm test at `j` is the squared norm `N_j` of the partial overlap (`normRecord_eq`);
* the first support `N_0 ≠ 0` is the conjunction of the live ket and bra blocks (`normSq_zero_iff`);
* the reduced operators on the site `j` (`capMat`) are positive, vanish exactly off `N_j ≠ 0`, have the
  kernel test as the trace of their products when the corners at `j` agree and zero otherwise
  (`trace_capMat`), and determine the next squared norm (`diag_capMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved CapBlocks
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The compressed spinors of a resolution step. -/
abbrev compSp (K : ResCorners.Corners C m r) (spinors : SpinorList L S) : SpinorList K.E K.S' :=
  Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)

/-- **The compressed pair at the labels `z`.** -/
def compY (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (z : Fin x.val.1.length → Fin (labelCount m)) :
    RawProductPair K.S' (compSp K spinors).size :=
  Compress.compressedRaw K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) x.val

/-- **The commutation of the tests with the compression** (Theorem 15.22: otherwise both are replaced
by the smaller corner, using the common isometric identification): the test record of the norm
test at labels `z` is the norm test of the compressed pair, and the test record of the kernel test at
labels `z, z′` whose corners at `j` agree is the kernel test of the two compressed pairs. -/
def CommutationStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {m : Fin S.types → ℕ} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
    (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)),
    (∀ (j : ℕ), j ≤ x.val.1.length →
      ∀ (valid : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j))
        (z : Fin x.val.1.length → Fin (labelCount m)),
        normRecord K spinors c0 x j valid z =
          overlapValue (twistSpinors (compSp K spinors)) K.conjE
            (normRaw (compSp K spinors) (compY K spinors c0 x z) j)) ∧
    (∀ (j : ℕ), j < x.val.1.length →
      ∀ (valid : OverlapValid ((twistSpinors spinors).map K.ι) (kernRaw spinors x.val x.val j))
        (z z' : Fin x.val.1.length → Fin (labelCount m)),
        cornerAt K x.val.1 c0 z j = cornerAt K x.val.1 c0 z' j →
        kernRecord K spinors c0 x j valid z z' =
          overlapValue (twistSpinors (compSp K spinors)) K.conjE
            (kernRaw (compSp K spinors) (compY K spinors c0 x z) (compY K spinors c0 x z') j))

variable (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-- The record at the labels `z` is the overlap value of the compressed input. -/
theorem record_eq_compY (z : Fin x.val.1.length → Fin (labelCount m)) :
    record K spinors c0 x z = overlapValue (compSp K spinors) K.conjE (compY K spinors c0 x z) := rfl

/-- The compressed input is valid. -/
theorem compY_valid (z : Fin x.val.1.length → Fin (labelCount m)) :
    OverlapValid (compSp K spinors) (compY K spinors c0 x z) :=
  Compress.compressedRaw_valid _ x.val x.2

/-- The compressed input has the length of the word. -/
theorem compY_length (z : Fin x.val.1.length → Fin (labelCount m)) :
    (compY K spinors c0 x z).1.length = x.val.1.length := by
  simp [compY, Compress.compressedRaw]

/-- The compressed input reads the corner sites. -/
theorem compY_get (z : Fin x.val.1.length → Fin (labelCount m)) (j : ℕ)
    (h : j < (compY K spinors c0 x z).1.length) :
    (compY K spinors c0 x z).1[j] = cornerAt K x.val.1 c0 z j := by
  simp [compY, Compress.compressedRaw]

/-- The ket blocks of the compressed input are the compressed ket blocks. -/
theorem compY_ket (z : Fin x.val.1.length → Fin (labelCount m)) :
    (compY K spinors c0 x z).2.1 =
      x.val.2.1.map (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z)) := rfl

/-- The bra blocks of the compressed input are the compressed bra blocks. -/
theorem compY_bra (z : Fin x.val.1.length → Fin (labelCount m)) :
    (compY K spinors c0 x z).2.2 =
      x.val.2.2.map (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z)) := rfl

/-- The conjugation of the corner field has order two. -/
theorem conjE_conjE (z : K.E.K) : K.conjE (K.conjE z) = z := by
  apply K.E.complexEmbedding.injective
  rw [K.hconjE, K.hconjE]
  simp

/-- **The compressed spinors are homogeneous.** -/
theorem compSp_homogeneous (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hsp : C.SpinorsActual spinors) : Doubling.Homogeneous (compSp K spinors) :=
  Doubling.homogeneous_of_spinorsActual _ _
    (Compress.compressed_spinorsActual _ K.laws (ResCorners.projActual K hres hpin) _
      (ActualCollection.spinorsActual_map C spinors hsp K.ι K.conjE K.hι K.hconjE))

/-! ### Valid letters of a nonzero compressed coordinate -/

/-- A nonzero compressed coefficient is read at a valid list. -/
theorem chi_ne_zero_valid {E : ExactFieldPresentation} {S' : SiteAlphabet} (D : Corner.CornerData E S S')
    (σ : E.K →+* E.K) (sp : SpinorList E S) (k : Fin sp.size) (ζ : Fin (sp.sites k).length → Fin S'.types) (ℓ' : List ℕ)
    (h : Compress.chi D σ sp k ζ ℓ' ≠ 0) :
    (List.ofFn fun j : Fin (sp.sites k).length => ℓ'.getD j 0) ∈ Factor.validLists (List.ofFn ζ) ∧
      Compress.chi D σ sp k ζ (List.ofFn fun j : Fin (sp.sites k).length => ℓ'.getD j 0) =
        Compress.chi D σ sp k ζ ℓ' := by
  have heq : Compress.chi D σ sp k ζ (List.ofFn fun j : Fin (sp.sites k).length => ℓ'.getD j 0) =
      Compress.chi D σ sp k ζ ℓ' := by
    unfold Compress.chi
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    simp [List.getD_eq_getElem?_getD]
  refine ⟨?_, heq⟩
  rw [Factor.mem_validLists]
  refine ⟨by simp, fun j hj ht => ?_⟩
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hj' : j < (sp.sites k).length := by simpa using hj
  have hprod := left_ne_zero_of_mul hℓ
  have hfac := Finset.prod_ne_zero_iff.mp hprod ⟨j, hj'⟩ (Finset.mem_univ _)
  have hV : Compress.Vn D (ζ ⟨j, hj'⟩) (ℓ.getD j 0) (ℓ'.getD j 0) ≠ 0 := by
    intro h0; apply hfac; rw [h0, map_zero]
  unfold Compress.Vn at hV
  split_ifs at hV with hc
  · simp only [List.getElem_ofFn]
    exact hc.2
  · exact absurd rfl hV

/-- **A nonzero compressed spinor has a nonzero coordinate at valid letters.** -/
theorem exists_valid_of_coeff_ne_zero (n : Fin (compSp K spinors).size) (ℓ' : List ℕ)
    (h : (compSp K spinors).coeff n ℓ' ≠ 0) :
    ∃ ℓ ∈ Factor.validLists ((compSp K spinors).sites n), (compSp K spinors).coeff n ℓ ≠ 0 := by
  classical
  revert h
  unfold compSp Compress.compressedSpinors
  dsimp only
  intro h
  split_ifs at h with hc
  · obtain ⟨hv, he⟩ := chi_ne_zero_valid K.data K.conjE (spinors.map K.ι) _ _ ℓ' h
    refine ⟨_, hv, ?_⟩
    rw [ite_eq_left hc, he]
    exact h
  · exact absurd rfl h

/-- **A block survives its corners** exactly when its compressed spinor has a nonzero coordinate at
valid letters. -/
theorem blockLive_iff_valid (β : Block spinors.size) (z : Fin x.val.1.length → Fin (labelCount m)) :
    BlockLive K spinors c0 x β z ↔
      ∃ ℓ ∈ Factor.validLists ((compSp K spinors).sites
          (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β).1),
        (compSp K spinors).coeff
          (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β).1 ℓ ≠ 0 := by
  unfold BlockLive
  constructor
  · rintro ⟨ℓ', h⟩
    exact exists_valid_of_coeff_ne_zero K spinors _ ℓ' h
  · rintro ⟨ℓ, _, h⟩
    exact ⟨ℓ, h⟩

/-- **The first support** is the conjunction of the live ket and bra blocks. -/
theorem normSq_zero_iff (z : Fin x.val.1.length → Fin (labelCount m)) :
    normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) 0 ≠ 0 ↔
      KetLive K spinors c0 x z ∧ ∀ β ∈ x.val.2.2, BlockLive K spinors c0 x β z := by
  rw [normSq_zero_ne_zero_iff (compSp K spinors) K.hconjE,
    exists_productValueL_ne_zero_iff _ (compY_valid K spinors c0 x z).1,
    exists_productValueL_ne_zero_iff _ (compY_valid K spinors c0 x z).2, compY_ket, compY_bra]
  simp only [List.forall_mem_map, KetLive, blockLive_iff_valid]

/-! ### The norm test and the reduced operators under the two identities -/

/-- **The norm test is the squared norm of the compressed partial overlap.** -/
theorem normRecord_eq (hC : CommutationStatement) (homog : Doubling.Homogeneous (compSp K spinors))
    {j : ℕ} (hj : j ≤ x.val.1.length)
    (valid : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j))
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    normRecord K spinors c0 x j valid z = normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) j := by
  rw [(hC K spinors c0 x).1 j hj valid z]
  exact overlapValue_normRaw _ K.conjE (conjE_conjE K) homog (compY_valid K spinors c0 x z)
    (by rw [compY_length]; exact hj)

/-- Under the commutation statement, the norm at cut `j` is live exactly when the squared norm of
    the compressed input there is nonzero. -/
theorem normLive_iff (hC : CommutationStatement) (homog : Doubling.Homogeneous (compSp K spinors))
    {j : ℕ} (hj : j ≤ x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    NormLive K spinors c0 x j z ↔ normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) j ≠ 0 := by
  unfold NormLive
  constructor
  · rintro ⟨valid, h⟩
    rwa [normRecord_eq K spinors c0 x hC homog hj] at h
  · intro h
    exact ⟨norm_valid spinors K.ι x j hj, by rwa [normRecord_eq K spinors c0 x hC homog hj]⟩

/-- **The reduced operator on the site `j`** at the labels `z`, on the block of the corner at `j`. -/
def capMat (j : ℕ) (z : Fin x.val.1.length → Fin (labelCount m)) :
    Matrix (BIdx K.S'.spin) (BIdx K.S'.spin) ℂ :=
  blockMat K.E.complexEmbedding K.S'.spin (cornerAt K x.val.1 c0 z j)
    (kernM (compSp K spinors) K.conjE (compY K spinors c0 x z) j)

/-- The cap matrices are Gram matrices. -/
theorem capMat_isGram (j : ℕ) (z : Fin x.val.1.length → Fin (labelCount m)) :
    IsGram (capMat K spinors c0 x j z) :=
  isGram_blockMat_gramE (hσ := fun w => K.hconjE w) ..

/-- The cap matrix at cut `j` is nonzero exactly when the squared norm of the compressed input
    there is nonzero. -/
theorem capMat_ne_zero_iff {j : ℕ} (hj : j < x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    capMat K spinors c0 x j z ≠ 0 ↔ normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) j ≠ 0 := by
  have hj' : j < (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hj
  unfold capMat kernM
  rw [Ne, blockMat_gramE_eq_zero_iff (hσ := fun w => K.hconjE w) (hinj := K.E.complexEmbedding.injective),
    normSq, normSq_split _ _ _ hj', compY_get K spinors c0 x z j hj',
    sum_sum_mul_conj_ne_zero_iff (hconj := fun w => K.hconjE w)]
  push Not
  rfl

/-- **The kernel test is the trace of the product of the reduced operators** when the corners at `j`
agree; otherwise the two operators live on different blocks. -/
theorem trace_capMat (hK : KernelIdentityStatement) (hC : CommutationStatement)
    (homog : Doubling.Homogeneous (compSp K spinors)) {j : ℕ} (hj : j < x.val.1.length)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (capMat K spinors c0 x j a * capMat K spinors c0 x j b).trace =
      if cornerAt K x.val.1 c0 a j = cornerAt K x.val.1 c0 b j then
        K.E.complexEmbedding (kernRecord K spinors c0 x j (kern_valid spinors K.ι x j hj) a b)
      else 0 := by
  have hja : j < (compY K spinors c0 x a).1.length := by rw [compY_length]; exact hj
  unfold capMat
  rw [trace_blockMat_mul]
  by_cases hab : cornerAt K x.val.1 c0 a j = cornerAt K x.val.1 c0 b j
  · simp only [hab, ↓reduceIte]
    have hget : (compY K spinors c0 x b).1[j]? = (compY K spinors c0 x a).1[j]? := by
      rw [List.getElem?_eq_getElem (by rw [compY_length]; exact hj), List.getElem?_eq_getElem hja,
        compY_get, compY_get, hab]
    have e1 := (hC K spinors c0 x).2 j hj (kern_valid spinors K.ι x j hj) a b hab
    rw [hK _ K.conjE (conjE_conjE K) homog (compY_valid K spinors c0 x a) (compY_valid K spinors c0 x b) hja
      (by rw [compY_length, compY_length]) hget, compY_get K spinors c0 x a j hja, hab] at e1
    rw [e1]
  · simp only [hab, ↓reduceIte]

/-- **The next squared norm is read from the reduced operator** (the cap test of Lemmas 12.7 and 12.8:
`X = b^* b` tests the next support). -/
theorem diag_capMat {j : ℕ} (hj : j < x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    ∑ a : Fin K.S'.types, ∑ e : Fin (K.S'.spin a), ∑ e' : Fin (K.S'.spin a),
      capMat K spinors c0 x j z ⟨a, (e, e)⟩ ⟨a, (e', e')⟩ =
      K.E.complexEmbedding (normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) (j + 1)) := by
  have hj' : j < (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hj
  unfold capMat kernM
  rw [diagSum_blockMat_gramE, normSq, normSq_succ _ _ _ hj', compY_get K spinors c0 x z j hj']

end Tests

end SymPlGH.Evaluation.Odd.Overlap
