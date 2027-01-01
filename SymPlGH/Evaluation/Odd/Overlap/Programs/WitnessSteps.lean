module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessPins
public import SymPlGH.Evaluation.Odd.States.CapSteps

/-!
# The steps of the support witness

The proof of Theorem 15.22: at `j=0` the support is the conjunction of bounded nonzero-block
relations, so its witness is built using variable identifications (Section 12); at step `j` the next two
legs are permuted to the front and the positive reduced operator `M_z` is taken there; the cap rule
then gives the next witness, and at the end one has a witness for `supp f` (Section 12).

The supports of the witness (`wSupp`) start from the live ket blocks, add one bra block per step and
then one cap per position. Under the commutation of the tests with the compression they are the live
blocks (`wSupp_bra`) and then the supports `N_j ≠ 0` of the squared norms of the partial overlaps
(`wSupp_cap`). An operation preserving the supports of all pin evaluations preserves the survival of
every block, every `N_j ≠ 0` and the kernel test with equal corners (`pres_blockLive`,
`pres_normSq`, `pres_kernFn`). One bra-block step is a positive cap step with the rank-one operators
of the labels on the block (`bra_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved CapBlocks Matrix
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-! ### Relations preserved by one operation -/

section Preserve

variable {D : Type} {n : ℕ} {op : D → D → D → D}

/-- Preserved relations are closed under conjunction. -/
theorem preserves_and {R₁ R₂ : (Fin n → D) → Prop} (h₁ : PreservesRelation op R₁)
    (h₂ : PreservesRelation op R₂) : PreservesRelation op (fun a => R₁ a ∧ R₂ a) :=
  fun a b c ha hb hc => ⟨h₁ a b c ha.1 hb.1 hc.1, h₂ a b c ha.2 hb.2 hc.2⟩

/-- Preserved relations are closed under universal quantification. -/
theorem preserves_forall {ι : Sort*} {R : ι → (Fin n → D) → Prop} (h : ∀ i, PreservesRelation op (R i)) :
    PreservesRelation op (fun a => ∀ i, R i a) :=
  fun a b c ha hb hc i => h i a b c (ha i) (hb i) (hc i)

/-- Preservation of a relation transfers to an equivalent relation. -/
theorem preserves_congr {R R' : (Fin n → D) → Prop} (h : ∀ a, R a ↔ R' a) (hR : PreservesRelation op R) :
    PreservesRelation op R' :=
  fun a b c ha hb hc => (h _).mp (hR a b c ((h a).mpr ha) ((h b).mpr hb) ((h c).mpr hc))

end Preserve

/-- An operation preserving the supports of all pin evaluations of a resolution step. -/
def PinPreserving (op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m)) :
    Prop :=
  ∀ n (f : (Fin n → Fin (labelCount m)) → K.E.K),
    f ∈ pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι) n →
      PreservesRelation op (fun a => f a ≠ 0)

/-! ### The supports -/

/-- **The support before step `i`** of the witness. -/
def wSupp : ℕ → (Fin x.val.1.length → Fin (labelCount m)) → Prop
  | 0 => KetLive K spinors c0 x
  | i + 1 => fun z => wSupp i z ∧ Pass K spinors c0 x i z

/-- The support after `i + 1` steps is the support after `i` steps and the pass at `i`. -/
theorem wSupp_succ (i : ℕ) :
    wSupp K spinors c0 x (i + 1) = fun z => wSupp K spinors c0 x i z ∧ Pass K spinors c0 x i z := rfl

/-- Passing a bra step is liveness of that bra block. -/
theorem pass_bra {i : ℕ} (hi : i < x.val.2.2.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    Pass K spinors c0 x i z ↔ BlockLive K spinors c0 x x.val.2.2[i] z := by
  simp only [Pass, hi, ↓reduceDIte]

/-- Passing a cap step is liveness of the next norm. -/
theorem pass_cap (j : ℕ) (z : Fin x.val.1.length → Fin (labelCount m)) :
    Pass K spinors c0 x (x.val.2.2.length + j) z ↔ NormLive K spinors c0 x (j + 1) z := by
  have h : ¬ (x.val.2.2.length + j < x.val.2.2.length) := by omega
  simp only [Pass, h, ↓reduceDIte, show x.val.2.2.length + j - x.val.2.2.length + 1 = j + 1 by omega]

/-- **The supports of the bra steps**: the live ket blocks and the first bra blocks. -/
theorem wSupp_bra {i : ℕ} (hi : i ≤ x.val.2.2.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    wSupp K spinors c0 x i z ↔ KetLive K spinors c0 x z ∧
      ∀ (i' : ℕ) (h : i' < i), BlockLive K spinors c0 x (x.val.2.2[i']'(by omega)) z := by
  induction i with
  | zero => simp [wSupp]
  | succ i ih =>
    rw [wSupp_succ]
    dsimp only
    rw [ih (by omega), pass_bra K spinors c0 x (by omega)]
    constructor
    · rintro ⟨⟨hk, hb⟩, hl⟩
      refine ⟨hk, fun i' h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact hb i' h
      · exact hl
    · rintro ⟨hk, hb⟩
      exact ⟨⟨hk, fun i' h => hb i' (by omega)⟩, hb i (by omega)⟩

/-- **The supports of the cap steps** are the supports of the squared norms of the partial overlaps. -/
theorem wSupp_cap (hC : CommutationStatement) (homog : Doubling.Homogeneous (compSp K spinors)) {j : ℕ}
    (hj : j ≤ x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    wSupp K spinors c0 x (x.val.2.2.length + j) z ↔
      normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) j ≠ 0 := by
  induction j with
  | zero =>
    rw [Nat.add_zero, wSupp_bra K spinors c0 x le_rfl, normSq_zero_iff]
    refine and_congr Iff.rfl ⟨fun h β hβ => ?_, fun h i' hi' => h _ (List.getElem_mem _)⟩
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hβ
    exact h i' hi'
  | succ j ih =>
    rw [← Nat.add_assoc, wSupp_succ]
    dsimp only
    rw [ih (by omega), pass_cap, normLive_iff K spinors c0 x hC homog hj]
    have hl : j < (compY K spinors c0 x z).1.length := by rw [compY_length]; omega
    exact ⟨fun h => h.2, fun h => ⟨normSq_of_succ _ (fun w => K.hconjE w) _ hl h, h⟩⟩

/-! ### Preservation -/

variable (hres : ∀ t, IsResolution C t (m t) (r t)) (hpin : ∀ t d, r t d ∈ C.actual [] [t])
  (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
  (hsp : C.SpinorsActual spinors)
  {op : Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m) → Fin (labelCount m)}

include hres hpin hq hsp in
/-- Block liveness is preserved by pin-preserving operations. -/
theorem pres_blockLive (hop : PinPreserving K op) (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some) :
    PreservesRelation op (BlockLive K spinors c0 x β) :=
  preserves_congr (fun z => (blockLive_iff_blockFn K spinors c0 x β hfit z).symm)
    (preserves_of_mulConj op hop _ (blockFn_mem K spinors c0 x hres hpin hq hsp β hfit))

include hres hpin hq hsp in
/-- Pin-preserving operations preserve the nonvanishing of the compressed squared norms. -/
theorem pres_normSq (hC : CommutationStatement) (homog : Doubling.Homogeneous (compSp K spinors))
    (hop : PinPreserving K op) {j : ℕ} (hj : j ≤ x.val.1.length) :
    PreservesRelation op (fun z => normSq (compSp K spinors) K.conjE (compY K spinors c0 x z) j ≠ 0) :=
  preserves_congr (fun z => by rw [normRecord_eq K spinors c0 x hC homog hj])
    (preserves_of_mulConj op hop _
      (normRecord_mem K spinors c0 x hres hpin hq hsp hj (norm_valid spinors K.ι x j hj)))

include hres hpin hq hsp in
/-- Pin-preserving operations preserve the nonvanishing of the kernel functions. -/
theorem pres_kernFn (hop : PinPreserving K op) {j : ℕ} (hj : j < x.val.1.length) :
    PreservesRelation op (fun v => kernFn K spinors c0 x hj v ≠ 0) :=
  preserves_of_mulConj op hop _ (kernFn_mem K spinors c0 x hres hpin hq hsp hj)

include hres hpin hq hsp in
/-- Ket liveness is preserved by pin-preserving operations. -/
theorem pres_ketLive (hop : PinPreserving K op) : PreservesRelation op (KetLive K spinors c0 x) := by
  have h := preserves_forall (op := op) (R := fun (β : {β // β ∈ x.val.2.1}) => BlockLive K spinors c0 x β.1)
    fun (β : {β // β ∈ x.val.2.1}) => pres_blockLive K spinors c0 x hres hpin hq hsp hop β.1 (x.2.1.1.2 β.1 β.2)
  refine preserves_congr (fun z => ?_) h
  unfold KetLive
  exact ⟨fun h β hβ => h ⟨β, hβ⟩, fun h β => h β.1 β.2⟩

include hres hpin hq hsp in
/-- Pin-preserving operations preserve the witness supports of the bra steps. -/
theorem pres_wSupp_bra (hop : PinPreserving K op) {i : ℕ} (hi : i ≤ x.val.2.2.length) :
    PreservesRelation op (wSupp K spinors c0 x i) := by
  have h := preserves_and (pres_ketLive K spinors c0 x hres hpin hq hsp hop)
    (preserves_forall (op := op) (R := fun (i' : {i' // i' < i}) =>
      BlockLive K spinors c0 x (x.val.2.2[i'.1]'(by omega))) fun i' =>
        pres_blockLive K spinors c0 x hres hpin hq hsp hop _ (x.2.2.1.2 _ (List.getElem_mem _)))
  exact preserves_congr (fun z => by
    rw [wSupp_bra K spinors c0 x hi]
    exact and_congr Iff.rfl ⟨fun h i' hi' => h ⟨i', hi'⟩, fun h i' => h i'.1 i'.2⟩) h

end Tests

end SymPlGH.Evaluation.Odd.Overlap
