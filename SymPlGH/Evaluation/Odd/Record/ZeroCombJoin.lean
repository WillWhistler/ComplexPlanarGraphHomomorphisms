module

public import SymPlGH.Evaluation.Odd.Record.ZeroJoin
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombCols
public import SymPlGH.Evaluation.Odd.Record.ElemCombStep
public import SymPlGH.Evaluation.Odd.Record.CombNodeBounds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The join of a comb with a child of zero tables

Lemma 15.24 (the join of the corner families, projected to the parent); a dead boundary of the comb has zero
physical span.

* `JoinProg.blkAt_eq_zero`, `zeroTab_semTabC`: **the tables of a family of zero vectors vanish**.
* `semTabC_of_isEmpty`, `vTab_of_isEmpty`, `CombExt.opSel_of_isEmpty`: the tables and vector tables of the empty
  family are empty blocks, and no operator is flagged on it.
* `CombExt.length_combSchemes`: a join of the comb has `1 + (n d + nPi d p)` extra schemes for `n` flagged members of
  the left child; `CombExt.semTabC_nodeList_of_isEmpty`: the tables of the empty family at two layouts `nodeList` of
  the same shape agree.
* `CombExt.joinValX_combX_zero`: **the join with the extension `combX` of a child with zero tables is the node of the
  empty family**: its tables are those of the empty family at the keys of the node in the layout `nodeList`, it has
  no labels, and its record is the record of the post-join step on the empty family; for static schemes, vector
  schemes, test codes and a Gram code in the shape of the static keys and vectors of the node.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace JoinProg

/-- The entry of a list at an index, with a default, satisfies a property that every member and the default
satisfy. -/
theorem getD_getElem?_of_forall {α : Type} (l : List α) (j : ℕ) (x : α) (P : α → Prop) (hl : ∀ y ∈ l, P y)
    (hx : P x) : P (l[j]?.getD x) := by
  cases h : l[j]? with
  | none => exact hx
  | some y => exact hl y (List.mem_of_getElem? h)

/-- **The entries of a nested block list of zeros vanish.** -/
theorem blkAt_eq_zero {K : Type} [Zero K] (B : Blk K) (hB : ∀ x ∈ B, ∀ y ∈ x, ∀ z ∈ y, ∀ w ∈ z, w = (0 : K))
    (j t j' t' : ℕ) : blkAt B j t j' t' = 0 := by
  unfold blkAt
  refine getD_getElem?_of_forall _ t' 0 (fun w => w = 0) ?_ rfl
  refine getD_getElem?_of_forall _ j' [] (fun z => ∀ w ∈ z, w = (0 : K)) ?_ fun w hw => absurd hw List.not_mem_nil
  refine getD_getElem?_of_forall _ t [] (fun y => ∀ z ∈ y, ∀ w ∈ z, w = (0 : K)) ?_ fun z hz =>
    absurd hz List.not_mem_nil
  exact getD_getElem?_of_forall _ j [] (fun x => ∀ y ∈ x, ∀ z ∈ y, ∀ w ∈ z, w = (0 : K)) hB fun y hy =>
    absurd hy List.not_mem_nil

/-- The entries of the encoding of blocks are the entries of the blocks. -/
theorem forall_mem_encBlk {K : Type} {c n : ℕ} (B : Blocks K c n) {P : K → Prop} (hB : ∀ j j' t t', P (B j j' t t')) :
    ∀ x ∈ encBlk B, ∀ y ∈ x, ∀ z ∈ y, ∀ w ∈ z, P w := by
  intro x hx y hy z hz w hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
  obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hz
  obtain ⟨t', rfl⟩ := List.mem_ofFn.mp hw
  exact hB j j' t t'

end JoinProg

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The tables of a family of zero vectors vanish.** -/
theorem zeroTab_semTabC {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (hf : ∀ j, f j = 0) (Ks : List (ColKey R m)) : ZeroTab (semTabC R f Ks) := by
  intro o j t j' t'
  refine getD_getElem?_of_forall (semTabC R f Ks) o [] (fun B => blkAt B j t j' t' = 0) ?_ ?_
  · intro B hB
    obtain ⟨K, -, rfl⟩ := List.mem_map.mp hB
    refine blkAt_eq_zero _ (forall_mem_encBlk _ fun j₁ j₂ t₁ t₂ => ?_) j t j' t'
    simp only [blocksOfC, hf, map_zero, Matrix.mul_zero, Matrix.zero_apply]
  · exact blkAt_eq_zero [] (fun x hx => absurd hx List.not_mem_nil) j t j' t'

/-- **The tables of the empty family are empty blocks**, one for every key. -/
theorem semTabC_of_isEmpty {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (hn : n = 0)
    (Ks : List (ColKey R m)) : semTabC R f Ks = List.replicate Ks.length [] := by
  subst hn
  unfold semTabC encBlk
  simp only [List.ofFn_zero]
  exact List.map_const'

/-- **The vector tables of the empty family are empty blocks**, one for every vector. -/
theorem vTab_of_isEmpty {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (hn : n = 0)
    (vs : List (Matrix m (R.Reg × Unit) L.K)) : vTab R f vs = List.replicate vs.length [] := by
  subst hn
  unfold vTab vBlk
  simp only [List.ofFn_zero]
  exact List.map_const'

end Tables

namespace CombExt

/-- **The extra schemes of a join of the comb** number `1 + (n₁ d + nPi d p)`: the identity, the candidates of the
`n₁` flagged members of the left child and the passage keys. -/
theorem length_combSchemes (c d p s₁ N₁ n₁ s₂ N₂ n₂ b : ℕ) :
    (combSchemes c d p s₁ N₁ n₁ s₂ N₂ n₂ b).length = 1 + (n₁ * d + nPi d p) := by
  unfold combSchemes
  rw [List.length_append, List.length_append, List.length_singleton,
    length_flatMap_uniform _ _ d fun e => by simp, List.length_range,
    length_flatMap_uniform _ _ (d * d) fun a => by
      rw [length_flatMap_uniform _ _ d fun k'' => by simp, List.length_range],
    List.length_range, nPi, Nat.mul_assoc]

/-- **The tables of the empty family at two layouts `nodeList`** with as many candidate keys, flagged members and
trailing keys agree. -/
theorem semTabC_nodeList_of_isEmpty {L : ExactFieldPresentation} {R : RecordDatum L} {m : Type} [Fintype m] {n : ℕ}
    (f : Fin n → Matrix m (R.Reg × Unit) L.K) (hn : n = 0) {p d n₁ n₂ : ℕ} (S C C' : List (ColKey R m))
    (Pi Pi' : Fin p → Fin d → Fin d → ColKey R m) (Dr : Fin n₁ → Fin p → Fin d → Fin d → ColKey R m)
    (Dr' : Fin n₂ → Fin p → Fin d → Fin d → ColKey R m) (Ls Ls' : List (ColKey R m)) (hC : C.length = C'.length)
    (h₁₂ : n₁ = n₂) (hL : Ls.length = Ls'.length) :
    semTabC R f (nodeList S C Pi Dr Ls) = semTabC R f (nodeList S C' Pi' Dr' Ls') := by
  rw [semTabC_of_isEmpty f hn, semTabC_of_isEmpty f hn, Height.length_nodeList, Height.length_nodeList, hC, h₁₂,
    hL]

section Zero

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

include laws in
/-- **On the empty family no operator is flagged.** -/
theorem opSel_of_isEmpty {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hn : n = 0)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)) : opSel f ops = [] := by
  subst hn
  have hB : ∀ X ∈ ops, ∀ v ∈ Submodule.span L.K (Set.range f), X * v ∈ Submodule.span L.K (Set.range f) := by
    intro X _ v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
    rw [Fin.sum_univ_zero, Matrix.mul_zero]
    exact Submodule.zero_mem _
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((VerificationData.opSel_length_le laws f ops hB).trans
    (Nat.mul_le_mul (VerificationData.length_sel₁_le f) (VerificationData.length_sel₁_le f))))

include laws in
/-- **The join of the comb with a child of zero tables is the node of the empty family** (Lemma 15.24; a dead
boundary has zero physical span). When the tables of one child vanish, for static schemes `schS` with one scheme per
static key `opsS`, vector schemes `vsch` with one scheme per vector of `vops`, and test codes and a Gram code among the
static keys: the value of the join with the extension `combX` has the tables of the empty family `f` (a corner family
of a self-adjoint `𝔇`) at the keys `nodeList opsS (candList Cand) PiM Dr []`, `Dr` the products of the keys flagged on
`f` with the passage keys, the vector tables of `f` at `vops`, no labels, and the record of the post-join step on
`f`. -/
theorem joinValX_combX_zero {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hn : n = 0) (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) (h𝔇 : R.adj 𝔇 = 𝔇)
    (hf : IsCornerFamily laws 𝔇 f) (v₁ v₂ : NodeVal L.K × CombE L.K) (hz : ZeroTab v₁.1.1 ∨ ZeroTab v₂.1.1)
    {d p n₁ : ℕ} (hn₁ : v₁.2.2.1.length = n₁)
    (opsS : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (schS : List (List Term)) (hlenS : schS.length = opsS.length)
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)) (vsch : List (List (VTerm L.K)))
    (hlenV : vsch.length = vops.length) (tests : List ℕ) (gram : ℕ) (htests : ∀ q ∈ tests, q < opsS.length)
    (hgram : gram < opsS.length)
    (Cand : Fin n₁ → Fin d → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (PiM : Fin p → Fin d → Fin d → ColKey R (R.Reg × WordIdx R.letterDim w))
    (hCand : ∀ e g v, R.RightLinVec laws v → R.RightLinVec laws (Cand e g * v)) :
    JoinProg.joinValX R.conj c₀ (combX (recPres L) R.conj c₀ d p) schS vsch tests gram v₁ v₂ =
      ((semTabC R f (nodeList (opsS.map (mkey R)) (candList fun e g => mkey R (Cand e g)) PiM
          (fun c a k' g => mkey R ((1 :: candList fun e g => 𝔇 * Cand e g * 𝔇).get
            ((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).get c)) * PiM a k' g) []),
        vTab R f vops, []),
        ((opsS.length, n₁ * d, v₂.2.1.2.2), ((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
          v₁.2.2.2 ++ [((opSel f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇)).map Fin.val,
            opCoordL f (1 :: candList fun e g => 𝔇 * Cand e g * 𝔇))]))) := by
  subst hn
  have hlenX : ((combX (recPres L) R.conj c₀ d p).schP.run (v₁.2, v₂.2)).length = 1 + (n₁ * d + nPi d p) := by
    rw [combX_schP_run, length_combSchemes, hn₁]
  have hv : JoinProg.joinValXv R.conj c₀ (combX (recPres L) R.conj c₀ d p) schS vsch tests gram v₁ v₂ =
      ((schS ++ (combX (recPres L) R.conj c₀ d p).schP.run (v₁.2, v₂.2)).map fun _ => [],
        vsch.map fun _ => [], []) := by
    unfold JoinProg.joinValXv
    rw [combX_testsP_run, List.append_nil]
    refine joinVal_zero (recPres L) R.conj c₀ vsch hz (fun q hq => ?_) ?_
    · rw [List.length_append, hlenS]
      exact Nat.lt_add_right _ (htests q hq)
    · rw [List.length_append, hlenS]
      exact Nat.lt_add_right _ hgram
  have hK : (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM))).length =
      (schS ++ (combX (recPres L) R.conj c₀ d p).schP.run (v₁.2, v₂.2)).length := by
    rw [List.length_append, List.length_append, hlenX, List.length_map, List.length_cons, List.length_append,
      length_candList, length_piList, hlenS]
    omega
  have hin : ((schS ++ (combX (recPres L) R.conj c₀ d p).schP.run (v₁.2, v₂.2)).map
      fun _ => ([] : Blk (recPres L).K)).drop schS.length =
      (semTabC R f (opsS.map (mkey R) ++ (1 :: (candList (fun e g => mkey R (Cand e g)) ++ piList PiM)))).drop
        opsS.length := by
    rw [semTabC_of_isEmpty f rfl, List.map_const', List.drop_replicate, List.drop_replicate, hK, hlenS]
  have hpost := combPost_joinC laws f 𝔇 h𝔇 hf v₁.2 v₂.2 hn₁ opsS Cand PiM hCand (fun _ _ _ j => j.elim0) _
    (fun c v _ => rfl)
  unfold JoinProg.joinValX JoinProg.joinValXp
  rw [hv, combX_postP_run]
  dsimp only
  rw [hin, hlenS, hpost]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · dsimp only
    rw [nodeList, List.append_nil, semTabC_append]
    simp only [semTabC_of_isEmpty f rfl, List.map_const', hK]
  · dsimp only
    rw [vTab_of_isEmpty f rfl, List.map_const', hlenV]

end Zero

end CombExt

end SymPlGH.Evaluation.Odd.Record
