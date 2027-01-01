module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessCaps
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessFamily
public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordEval

/-!
# The test records as pin evaluations

Theorem 15.22 (the norm, the Gram kernel and the next squared norm are code tensors, by
taking two independently controlled copies for the kernel and the positive pairing for every
closure; so the code closure of the finite list for this level has the hypotheses of the table lemma,
also for the auxiliary supports below), Lemma 12.1.

Every test record is the record of a test input at labels that copy the labels of the original
positions, so its products with conjugate entries are pin evaluations
(`Resolved.record_mul_conj_eq_eval`, reindexed). This gives pin evaluations whose supports are
* the norm test at `j` (`normRecord_mem`);
* the kernel test at `j` times the equality of the corners at `j` (`kernFn_mem`), a function of the
  two label tuples side by side;
* the survival of one block (`blockFn_mem`), through the input with that block alone on its sites.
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
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-! ### Corners at a position -/

/-- The corner site at position `p`, from the site of the word there. -/
theorem cornerAt_of_get (word : List (Fin S.types)) (z : Fin word.length → Fin (labelCount m)) (p : ℕ)
    (hp : p < word.length) (t : Fin S.types) (ht : word[p] = t) :
    cornerAt K word c0 z p = if h : 0 < m t then K.corner t (pointOf m (z ⟨p, hp⟩) t h) else c0 := by
  subst ht
  simp [cornerAt, hp]

/-- **Equal corners at `j` are agreeing points.** -/
theorem cornerAt_eq_iff_pointAgree {j : ℕ} (hj : j < x.val.1.length) (z z' : Fin x.val.1.length → Fin (labelCount m)) :
    cornerAt K x.val.1 c0 z j = cornerAt K x.val.1 c0 z' j ↔ PointAgree x.val.1 ⟨j, hj⟩ rfl z z' := by
  rw [cornerAt_of_get K c0 _ z j hj _ rfl, cornerAt_of_get K c0 _ z' j hj _ rfl]
  unfold PointAgree
  by_cases h : 0 < m x.val.1[j]
  · simp only [h, ↓reduceDIte, forall_true_left]
    constructor
    · intro e
      have := K.corner_inj _ _ _ _ e
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
    · intro e; rw [e]
  · simp only [h, ↓reduceDIte, IsEmpty.forall_iff]

/-! ### The norm test -/

/-- The original position in a norm test word is in range. -/
theorem origN_lt {j n q : ℕ} (hj : j ≤ n) (hq : q < 2 * n) : origN j n q < n := by
  unfold origN; split_ifs <;> omega

/-- The original position of a position of the norm test word. -/
def idxN {j : ℕ} (hj : j ≤ x.val.1.length) : Fin (normRaw spinors x.val j).1.length → Fin x.val.1.length :=
  fun q => ⟨origN j x.val.1.length q, origN_lt hj (by
    have h := q.isLt
    have e : (normRaw spinors x.val j).1.length = 2 * x.val.1.length := length_normWord x.val.1 hj
    omega)⟩

/-- The labels of the norm test word are the labels at the original positions. -/
theorem normLabels_eq {j : ℕ} (hj : j ≤ x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    normLabels j z (normRaw spinors x.val j).1.length = z ∘ idxN K spinors x hj := by
  funext q
  have h := (idxN K spinors x hj q).isLt
  simp only [idxN] at h
  simp only [normLabels, Function.comp, idxN, h, ↓reduceDIte]

/-- **The norm test is a pin evaluation** up to a conjugate entry. -/
theorem normRecord_mem (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors) {j : ℕ} (hj : j ≤ x.val.1.length)
    (valid : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j))
    (z₀ : Fin x.val.1.length → Fin (labelCount m)) :
    (fun z => normRecord K spinors c0 x j valid z * K.conjE (normRecord K spinors c0 x j valid z₀)) ∈
      pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι) x.val.1.length := by
  have h := record_mul_conj_eq_eval K hres hpin (twistSpinors spinors) (spinorsActual_twist C spinors hsp) c0
    ⟨normRaw spinors x.val j, valid⟩ (z₀ ∘ idxN K spinors x hj)
  have h2 := pinFunctions_reindex hq h (idxN K spinors x hj)
  have e : (fun z => normRecord K spinors c0 x j valid z * K.conjE (normRecord K spinors c0 x j valid z₀)) =
      fun a => record K (twistSpinors spinors) c0 ⟨normRaw spinors x.val j, valid⟩ (a ∘ idxN K spinors x hj) *
        K.conjE (record K (twistSpinors spinors) c0 ⟨normRaw spinors x.val j, valid⟩ (z₀ ∘ idxN K spinors x hj)) := by
    funext z
    simp only [normRecord, normLabels_eq K spinors x hj]
  rw [e]
  exact h2

/-! ### The kernel test -/

/-- The original position in a kernel test word is in range. -/
theorem origK_lt {j n q : ℕ} (hj : j < n) (hq : q < 4 * n) : (origK j n q).1 < n := by
  unfold origK
  split_ifs with h1 h2
  · have : q % j < j := Nat.mod_lt _ (by omega)
    simp only; omega
  · simp only; omega
  · have : (q - 4 * j - 4) % (n - j - 1) < n - j - 1 := Nat.mod_lt _ (by omega)
    simp only; omega

/-- The label of a position of the kernel test word, among the two label tuples side by side. -/
def idxK {j : ℕ} (hj : j < x.val.1.length) :
    Fin (kernRaw spinors x.val x.val j).1.length → Fin (x.val.1.length + x.val.1.length) :=
  fun q =>
    have lt : (origK j x.val.1.length q).1 < x.val.1.length := origK_lt hj (by
      have h := q.isLt
      have e : (kernRaw spinors x.val x.val j).1.length = 4 * x.val.1.length := length_kernWord x.val.1 hj
      omega)
    if (origK j x.val.1.length q).1 = j ∨ (origK j x.val.1.length q).2 < 2 then
      Fin.castAdd x.val.1.length ⟨_, lt⟩
    else Fin.natAdd x.val.1.length ⟨_, lt⟩

/-- The labels of the kernel test word are the labels at the original positions. -/
theorem kernLabels_eq {j : ℕ} (hj : j < x.val.1.length)
    (v : Fin (x.val.1.length + x.val.1.length) → Fin (labelCount m)) :
    kernLabels j (v ∘ Fin.castAdd x.val.1.length) (v ∘ Fin.natAdd x.val.1.length)
      (kernRaw spinors x.val x.val j).1.length = v ∘ idxK K spinors x hj := by
  funext q
  have lt : (origK j x.val.1.length q).1 < x.val.1.length := origK_lt hj (by
    have h := q.isLt
    have e : (kernRaw spinors x.val x.val j).1.length = 4 * x.val.1.length := length_kernWord x.val.1 hj
    omega)
  simp only [kernLabels, Function.comp, idxK, lt, ↓reduceDIte]
  split_ifs <;> rfl

/-- The equality of the corners at `j` of two label tuples side by side. -/
def indFn {j : ℕ} (_hj : j < x.val.1.length) (v : Fin (x.val.1.length + x.val.1.length) → Fin (labelCount m)) :
    K.E.K :=
  if cornerAt K x.val.1 c0 (v ∘ Fin.castAdd x.val.1.length) j =
      cornerAt K x.val.1 c0 (v ∘ Fin.natAdd x.val.1.length) j then 1 else 0

/-- **The kernel test with equal corners**, a function of the two label tuples side by side. -/
def kernFn {j : ℕ} (hj : j < x.val.1.length) (v : Fin (x.val.1.length + x.val.1.length) → Fin (labelCount m)) :
    K.E.K :=
  kernRecord K spinors c0 x j (kern_valid spinors K.ι x j hj) (v ∘ Fin.castAdd x.val.1.length)
      (v ∘ Fin.natAdd x.val.1.length) * indFn K spinors c0 x hj v

/-- The kernel function at an appended label pair is the kernel record when the corner sites at `j`
    agree, and zero otherwise. -/
theorem kernFn_append {j : ℕ} (hj : j < x.val.1.length) (a b : Fin x.val.1.length → Fin (labelCount m)) :
    kernFn K spinors c0 x hj (Fin.append a b) =
      if cornerAt K x.val.1 c0 a j = cornerAt K x.val.1 c0 b j then
        kernRecord K spinors c0 x j (kern_valid spinors K.ι x j hj) a b else 0 := by
  have e1 : (Fin.append a b) ∘ Fin.castAdd x.val.1.length = a := by funext i; exact Fin.append_left a b i
  have e2 : (Fin.append a b) ∘ Fin.natAdd x.val.1.length = b := by funext i; exact Fin.append_right a b i
  unfold kernFn indFn
  rw [e1, e2]
  split_ifs <;> simp

/-- The indicator function of a step is a pin function. -/
theorem indFn_mem (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    {j : ℕ} (hj : j < x.val.1.length) :
    indFn K spinors c0 x hj ∈ pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι)
      (x.val.1.length + x.val.1.length) := by
  classical
  by_cases ht : 0 < m x.val.1[j]
  · have e : indFn K spinors c0 x hj = fun v =>
        if pointOf m (v (Fin.castAdd x.val.1.length ⟨j, hj⟩)) x.val.1[j] ht =
          pointOf m (v (Fin.natAdd x.val.1.length ⟨j, hj⟩)) x.val.1[j] ht then (1 : K.E.K) else 0 := by
      funext v
      unfold indFn
      rw [cornerAt_of_get K c0 _ _ j hj _ rfl, cornerAt_of_get K c0 _ _ j hj _ rfl]
      simp only [ht, ↓reduceDIte, Function.comp]
      by_cases hc : pointOf m (v (Fin.castAdd x.val.1.length ⟨j, hj⟩)) x.val.1[j] ht =
          pointOf m (v (Fin.natAdd x.val.1.length ⟨j, hj⟩)) x.val.1[j] ht
      · rw [ite_eq_left (by rw [hc]), ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right fun e => hc (eq_of_heq (Sigma.mk.inj_iff.mp (K.corner_inj _ _ _ _ e)).2)]
    rw [e]
    exact pointEq_mem hq ht _ _
  · have e : indFn K spinors c0 x hj = fun _ => (1 : K.E.K) := by
      funext v
      unfold indFn
      rw [cornerAt_of_get K c0 _ _ j hj _ rfl, cornerAt_of_get K c0 _ _ j hj _ rfl]
      simp [ht]
    rw [e]
    exact (recordFamily hq).one _

/-- **The kernel test with equal corners is a pin evaluation** up to a conjugate entry. -/
theorem kernFn_mem (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors) {j : ℕ} (hj : j < x.val.1.length)
    (v₀ : Fin (x.val.1.length + x.val.1.length) → Fin (labelCount m)) :
    (fun v => kernFn K spinors c0 x hj v * K.conjE (kernFn K spinors c0 x hj v₀)) ∈
      pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι)
        (x.val.1.length + x.val.1.length) := by
  set x' : OverlapInstance ((twistSpinors spinors).map K.ι) := ⟨kernRaw spinors x.val x.val j, kern_valid spinors K.ι x j hj⟩
  have h := record_mul_conj_eq_eval K hres hpin (twistSpinors spinors) (spinorsActual_twist C spinors hsp) c0
    x' (v₀ ∘ idxK K spinors x hj)
  have h2 := pinFunctions_reindex hq h (idxK K spinors x hj)
  have hind := pinFunctions_smul (indFn_mem K spinors c0 x hq hj) (K.conjE (indFn K spinors c0 x hj v₀))
  have h3 := pinFunctions_mul hq h2 hind
  have e : (fun v => kernFn K spinors c0 x hj v * K.conjE (kernFn K spinors c0 x hj v₀)) =
      fun v => record K (twistSpinors spinors) c0 x' (v ∘ idxK K spinors x hj) *
          K.conjE (record K (twistSpinors spinors) c0 x' (v₀ ∘ idxK K spinors x hj)) *
        (K.conjE (indFn K spinors c0 x hj v₀) * indFn K spinors c0 x hj v) := by
    funext v
    simp only [kernFn, kernRecord, kernLabels_eq K spinors x hj, map_mul]
    ring
  rw [e]
  exact h3

/-! ### One block alone -/

/-- The input with one block of the spinor `k` alone on its sites, as ket and as bra. -/
def blockRaw (k : Fin spinors.size) : RawProductPair S (spinors.map K.ι).size :=
  (spinors.sites k, ([(k, List.range (spinors.sites k).length)], [(k, List.range (spinors.sites k).length)]))

/-- The test product pair of one block is a valid overlap instance. -/
theorem blockRaw_valid (k : Fin spinors.size) : OverlapValid (spinors.map K.ι) (blockRaw K spinors k) := by
  have cover : BlocksCover (spinors.map K.ι) (spinors.sites k) [(k, List.range (spinors.sites k).length)] := by
    refine ⟨⟨by simp [positions, List.nodup_range], fun block hb => ?_⟩, fun p => by simp [positions]⟩
    rw [List.mem_singleton.mp hb]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  exact ⟨cover, cover⟩

/-- The input with one block alone. -/
def blockInst (k : Fin spinors.size) : OverlapInstance (spinors.map K.ι) :=
  ⟨blockRaw K spinors k, blockRaw_valid K spinors k⟩

/-- The positions of a fitting block. -/
def posB (β : Block spinors.size) (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some) :
    Fin (spinors.sites β.1).length → Fin x.val.1.length :=
  fun i => ⟨β.2[i.val]'(lt_of_lt_of_eq i.isLt (fit_get hfit).1.symm),
    ((fit_get hfit).2 i.val (lt_of_lt_of_eq i.isLt (fit_get hfit).1.symm)).1⟩

/-- **The survival of a block** as a record: the overlap of the block alone with itself. -/
def blockFn (β : Block spinors.size) (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some)
    (z : Fin x.val.1.length → Fin (labelCount m)) : K.E.K :=
  record K spinors c0 (blockInst K spinors β.1) (z ∘ posB K spinors x β hfit)

/-- The record of a block test is nonzero exactly when the compressed block coefficient is nonzero
    somewhere. -/
theorem record_blockInst_ne_zero_iff (k : Fin spinors.size)
    (w : Fin (blockInst K spinors k).val.1.length → Fin (labelCount m)) :
    record K spinors c0 (blockInst K spinors k) w ≠ 0 ↔
      ∃ ℓ ∈ Factor.validLists ((compSp K spinors).sites (Compress.cBlock K.data K.conjE (spinors.map K.ι)
          (cornerAt K (blockInst K spinors k).val.1 c0 w) (k, List.range (spinors.sites k).length)).1),
        (compSp K spinors).coeff (Compress.cBlock K.data K.conjE (spinors.map K.ι)
          (cornerAt K (blockInst K spinors k).val.1 c0 w) (k, List.range (spinors.sites k).length)).1 ℓ ≠ 0 := by
  rw [record_eq_compY, overlapValue_eq_sum_lists]
  have hsame : (compY K spinors c0 (blockInst K spinors k) w).2.2 =
      (compY K spinors c0 (blockInst K spinors k) w).2.1 := rfl
  rw [hsame]
  simp_rw [mul_comm (K.conjE _)]
  rw [sum_mul_conj_ne_zero_iff (hconj := fun w => K.hconjE w),
    exists_productValueL_ne_zero_iff _ (compY_valid K spinors c0 (blockInst K spinors k) w).1, compY_ket]
  simp only [blockInst, blockRaw, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]

/-- A block is live at the labels `z` exactly when its block function is nonzero there. -/
theorem blockLive_iff_blockFn (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some)
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    BlockLive K spinors c0 x β z ↔ blockFn K spinors c0 x β hfit z ≠ 0 := by
  have hidx : (Compress.cBlock K.data K.conjE (spinors.map K.ι)
        (cornerAt K (blockInst K spinors β.1).val.1 c0 (z ∘ posB K spinors x β hfit))
          (β.1, List.range (spinors.sites β.1).length)).1 =
      (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β).1 := by
    unfold Compress.cBlock
    dsimp only
    congr 1
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    obtain ⟨hlen, hget⟩ := fit_get hfit
    have hi : i.val < β.2.length := lt_of_lt_of_eq i.isLt hlen.symm
    obtain ⟨hp, ht⟩ := hget i.val hi
    simp only
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ hi, List.getElem_range,
      cornerAt_of_get K c0 (blockInst K spinors β.1).val.1 _ i.val (by exact i.isLt) _ rfl,
      cornerAt_of_get K c0 x.val.1 z _ hp _ ht]
    rfl
  rw [blockLive_iff_valid, blockFn, record_blockInst_ne_zero_iff, hidx]

/-- **The survival of a block is a pin evaluation** up to a conjugate entry. -/
theorem blockFn_mem (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors) (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some)
    (z₀ : Fin x.val.1.length → Fin (labelCount m)) :
    (fun z => blockFn K spinors c0 x β hfit z * K.conjE (blockFn K spinors c0 x β hfit z₀)) ∈
      pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι) x.val.1.length := by
  have h := record_mul_conj_eq_eval K hres hpin spinors hsp c0 (blockInst K spinors β.1)
    (z₀ ∘ posB K spinors x β hfit)
  exact pinFunctions_reindex hq h (posB K spinors x β hfit)

end Tests

end SymPlGH.Evaluation.Odd.Overlap
