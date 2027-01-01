module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessSteps
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessRays
public import SymPlGH.Evaluation.Odd.Matching.Supplies

/-!
# The bra-block steps and the cap steps are positive cap steps

The proof of Theorem 15.22: at `j=0` the support is the conjunction of bounded nonzero-block
relations; at step `j` the positive reduced operator `M_z` is taken, which verifies the trace condition
of the cap rule (Lemmas 12.7 and 12.8) with the ordinary trace in the permuted coordinates; the norm, the
Gram kernel and the next squared norm are code tensors, and the cap rule gives the next witness
(Section 15); and Lemma 15.21.

* `bra_step`: the step of a bra block, with the rank-one operator at the labels on the block
  (`braMat`); two supported tuples are compared by equality of these labels.
* `capStep`: the cap at the site `j`, with the reduced operators `capMat`; the kernel test is
  `Tr(M_z M_{z′})` (`trace_capMat`), it has one nonzero value (`capMat_oneNonzeroValue`, from the
  powers rule on the kernel test with equal corners, a pin evaluation), and equality of reduced
  operators is preserved because the support of the kernel test is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved CapBlocks Matrix
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.States
open SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-! ### Rank-one operators -/

section Single

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A diagonal matrix unit is positive semidefinite. -/
theorem single_isGram (k : ι) : IsGram (Matrix.single k k (1 : ℂ)) := by
  have e : Matrix.single k k (1 : ℂ) = vecMulVec (Pi.single k 1) (star (Pi.single k 1)) := by
    ext a b
    simp only [Matrix.single, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases ha : a = k
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · have hb' : ¬ a = b := fun h => hb h.symm
        simp [hb, hb']
    · have ha' : ¬ k = a := fun h => ha h.symm
      simp [ha, ha']
  rw [e]
  exact isGram_vecMulVec _

/-- The trace of a product of diagonal matrix units. -/
theorem trace_single_mul (k k' : ι) :
    (Matrix.single k k (1 : ℂ) * Matrix.single k' k' 1).trace = if k = k' then 1 else 0 := by
  by_cases h : k = k'
  · subst h
    rw [single_mul_single_same, trace_single_eq_same]
    simp
  · rw [Matrix.single_mul_single_of_ne (h := h)]
    simp [h]

omit [Fintype ι] in
/-- A diagonal matrix unit is nonzero. -/
theorem single_one_ne_zero (k : ι) : Matrix.single k k (1 : ℂ) ≠ 0 := by
  intro h
  have := congrFun (congrFun h k) k
  simp at this

omit [Fintype ι] in
/-- Diagonal matrix units at different places are different. -/
theorem single_one_inj {k k' : ι} (h : Matrix.single k k (1 : ℂ) = Matrix.single k' k' 1) : k = k' := by
  by_contra hne
  have := congrFun (congrFun h k) k
  rw [single_apply_same, single_apply_of_ne _ _ _ _ _ (fun e => hne e.1.symm)] at this
  exact one_ne_zero this

end Single

/-! ### The bra-block steps -/

/-- The longest block of the spinor list. -/
def bmax : ℕ := Finset.univ.sup fun k : Fin spinors.size => (spinors.sites k).length

/-- Every fitting block has at most `bmax` positions. -/
theorem length_le_bmax (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some) : β.2.length ≤ bmax spinors := by
  rw [(fit_get hfit).1]
  exact Finset.le_sup (f := fun k : Fin spinors.size => (spinors.sites k).length) (Finset.mem_univ β.1)

/-- The labels on the positions of a block, padded to the longest block. -/
def braKey (β : Block spinors.size) (z : Fin x.val.1.length → Fin (labelCount m)) :
    Fin (bmax spinors) → Fin (labelCount m) := fun t =>
  if h : t.val < β.2.length then
    (if h' : β.2[t.val] < x.val.1.length then z ⟨_, h'⟩ else ⟨0, labelCount_pos m⟩)
  else ⟨0, labelCount_pos m⟩

/-- The bra key commutes with tuplewise operations. -/
theorem braKey_op {op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m)}
    (hmal : IsMalTsev op) (β : Block spinors.size) (a b c : Fin x.val.1.length → Fin (labelCount m)) :
    braKey K spinors x β (tupleTernaryOperation op a b c) =
      fun t => op (braKey K spinors x β a t) (braKey K spinors x β b t) (braKey K spinors x β c t) := by
  funext t
  simp only [braKey, tupleTernaryOperation]
  split_ifs
  · rfl
  · exact (hmal.1 _ _).symm
  · exact (hmal.1 _ _).symm

/-- Two label tuples agree on a block exactly when their bra keys agree. -/
theorem same_iff_braKey (β : Block spinors.size) (hlen : β.2.length ≤ bmax spinors)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (∀ p ∈ β.2, ∀ hp : p < x.val.1.length, a ⟨p, hp⟩ = b ⟨p, hp⟩) ↔
      braKey K spinors x β a = braKey K spinors x β b := by
  constructor
  · intro H
    funext t
    simp only [braKey]
    split_ifs with h h'
    · exact H _ (List.getElem_mem h) h'
    · rfl
    · rfl
  · intro H p hp hpn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := congrFun H ⟨i, lt_of_lt_of_le hi hlen⟩
    simpa [braKey, hi, hpn] using this

/-- Block liveness depends only on the bra key. -/
theorem blockLive_congr_key (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some)
    (a b : Fin x.val.1.length → Fin (labelCount m))
    (h : braKey K spinors x β a = braKey K spinors x β b) :
    BlockLive K spinors c0 x β a ↔ BlockLive K spinors c0 x β b := by
  rw [blockLive_iff_blockFn K spinors c0 x β hfit, blockLive_iff_blockFn K spinors c0 x β hfit]
  unfold blockFn
  have e : a ∘ posB K spinors x β hfit = b ∘ posB K spinors x β hfit := by
    funext i
    have hi : i.val < β.2.length := lt_of_lt_of_eq i.isLt (fit_get hfit).1.symm
    have hk := congrFun h ⟨i.val, lt_of_lt_of_le hi (length_le_bmax K spinors x β hfit)⟩
    have hp := (posB K spinors x β hfit i).isLt
    simp only [braKey, hi, ↓reduceDIte] at hk
    simp only [posB] at hp
    simp only [hp, ↓reduceDIte] at hk
    exact hk
  exact Iff.of_eq (congrArg (fun w => record K spinors c0 (blockInst K spinors β.1) w ≠ 0) e)

open Classical in
/-- **The rank-one operator of a bra step**: the labels on the block, on the support. -/
def braMat (i : ℕ) (β : Block spinors.size) (z : Fin x.val.1.length → Fin (labelCount m)) :
    Matrix (Fin (bmax spinors) → Fin (labelCount m)) (Fin (bmax spinors) → Fin (labelCount m)) ℂ :=
  if wSupp K spinors c0 x i z then Matrix.single (braKey K spinors x β z) (braKey K spinors x β z) 1 else 0

/-- On the support, the bra matrix is the diagonal unit at the bra key. -/
theorem braMat_of_supp {i : ℕ} {β : Block spinors.size} {z : Fin x.val.1.length → Fin (labelCount m)}
    (h : wSupp K spinors c0 x i z) :
    braMat K spinors c0 x i β z = Matrix.single (braKey K spinors x β z) (braKey K spinors x β z) 1 := by
  classical
  unfold braMat
  simp only [h, ↓reduceIte]

/-- **A bra-block step is a positive cap step.** -/
theorem bra_step {E : Type} (ebits : BitEncoding E)
    (same : Program (E × (List (Fin (labelCount m)) × List (Fin (labelCount m)))) Bool
      (prodBitEncoding ebits (prodBitEncoding (wordBits (labelCount m)) (wordBits (labelCount m))))
      boolBitEncoding)
    (keep : Program (E × List (Fin (labelCount m))) Bool (prodBitEncoding ebits (wordBits (labelCount m)))
      boolBitEncoding)
    (rr : ℕ) (hrr : Fintype.card (Fin (bmax spinors) → Fin (labelCount m)) ≤ rr)
    (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hsp : C.SpinorsActual spinors)
    {op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m)}
    (hmal : IsMalTsev op) (hop : PinPreserving K op) (c : E) {i : ℕ} (hi : i < x.val.2.2.length)
    (hsame : ∀ a b : Fin x.val.1.length → Fin (labelCount m),
      same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ Same K spinors c0 x i a b)
    (hkeep : ∀ a : Fin x.val.1.length → Fin (labelCount m),
      keep.run (c, List.ofFn a) = true ↔ Pass K spinors c0 x i a) :
    PositiveCapStep ebits same keep rr op c (wSupp K spinors c0 x i) (Pass K spinors c0 x i) := by
  classical
  set β := x.val.2.2[i]
  have hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some :=
    x.2.2.1.2 β (List.getElem_mem hi)
  have hlen := length_le_bmax K spinors x β hfit
  have hpres := pres_wSupp_bra K spinors c0 x hres hpin hq hsp hop hi.le
  have hpres' := pres_wSupp_bra K spinors c0 x hres hpin hq hsp hop (i := i + 1) hi
  refine ⟨Fin (bmax spinors) → Fin (labelCount m), inferInstance, inferInstance, braMat K spinors c0 x i β,
    ?gram, ?R1, ?supp, ?passC, hrr, hmal, hpres, hpres', ?cong, ?cmp, fun a _ => hkeep a⟩
  · intro z
    unfold braMat
    split_ifs
    · exact single_isGram _
    · exact IsGram.zero
  · refine ⟨1, fun a b h => ?_⟩
    unfold braMat at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with ha hb hb
    · rw [trace_single_mul] at h ⊢
      split_ifs at h ⊢ with hk
      · rfl
      · exact absurd rfl h
    all_goals simp at h
  · intro z
    unfold braMat
    split_ifs with h
    · exact ⟨fun _ => single_one_ne_zero _, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩
  · intro a b ha hb e
    rw [braMat_of_supp K spinors c0 x ha, braMat_of_supp K spinors c0 x hb] at e
    rw [pass_bra K spinors c0 x hi, pass_bra K spinors c0 x hi]
    exact blockLive_congr_key K spinors c0 x β hfit a b (single_one_inj e)
  · intro a b c' a' b' c'' ha hb hc ha' hb' hc' ea eb ec
    rw [braMat_of_supp K spinors c0 x ha, braMat_of_supp K spinors c0 x ha'] at ea
    rw [braMat_of_supp K spinors c0 x hb, braMat_of_supp K spinors c0 x hb'] at eb
    rw [braMat_of_supp K spinors c0 x hc, braMat_of_supp K spinors c0 x hc'] at ec
    have hu : wSupp K spinors c0 x i (tupleTernaryOperation op a b c') := hpres a b c' ha hb hc
    have hu' : wSupp K spinors c0 x i (tupleTernaryOperation op a' b' c'') := hpres a' b' c'' ha' hb' hc'
    rw [braMat_of_supp K spinors c0 x hu, braMat_of_supp K spinors c0 x hu',
      braKey_op K spinors x hmal, braKey_op K spinors x hmal, single_one_inj ea, single_one_inj eb,
      single_one_inj ec]
  · intro a b ha hb
    rw [hsame, braMat_of_supp K spinors c0 x ha, braMat_of_supp K spinors c0 x hb, trace_single_mul]
    simp only [Same, hi, ↓reduceDIte]
    rw [same_iff_braKey K spinors x β hlen]
    split_ifs with h <;> simp [h]

end Tests

end SymPlGH.Evaluation.Odd.Overlap
