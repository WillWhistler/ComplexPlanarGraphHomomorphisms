module

public import SymPlGH.Evaluation.Odd.Record.NodeKernelAt
public import SymPlGH.Evaluation.Odd.Record.NodeFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The join of the families of two nodes at a member, either of them possibly on the empty word

Lemma 15.24 (for a matrix `B` of independent spanning columns of `V`, the projection of `B` onto the common
fixed space is `BK(K^*GK)^{-1}K^*G`; in a join with an empty side the multiplication is absorbed into the neighbouring
value, using `X_1 ⋆ X_2 = (X_1 X_2) ⋆ 1` when the second word is empty and `Y = 1 ⋆ Y` when the first is empty).

At a member `C` of the phase calculation over an abstract action, on a word of read pieces:

* `PhaseComp.node_family_of_mem`: the kernel vectors of the compressed tests give the combinations of the candidates
  fixed by the corner (Lemma 15.24, the kernels intersected).
* `PhaseComp.join_projected_of_span`: the projected candidates of a join from one spanning fact, the corner applied to
  the vectors it has to reach lying in the span of the candidates.
* `PhaseComp.blockState_eq_corner_of_nil`: on the empty word the joined corner state is the corner.
* `PhaseComp.isNodeFamily_labelFamily_nil`: the family of the empty label is the family of the node of the empty
  word.
* `PhaseComp.stateMat_block_mem_span`, `PhaseComp.join_nodeFamily`: for the families of the nodes of a tree of
  intervals (`IsNodeFamily`), the joined corner state maps the vectors of the node into the span of the chain
  composites of the families of the halves (both halves nonempty, or one or both on the empty word), and the flagged
  projected candidates are the family of the node.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum RightLinVec JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (selFam kerFam span_selFam testArr_mulVec_eq_zero_iff testMatrix_mulVec_eq_zero_iff gam_eq rhs_eq
  isUnit_gam classThreeCycles rightLinVec_mul_nil rightLinVec_sum gtr_sel)
open VerShared (classAverageOp_eq_one chainOn_nil_right chainOn_nil_left)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp rightLinVec_chainOn candFam
  classAverageOp_mul_average blockGroup blockGroup_subset blockGroup_nonempty blockAverage_idem)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The kernel step and the projected candidates from one spanning fact -/

/-- **The kernel family spans the fixed combinations of the candidates** (Lemma 15.24, the kernels intersected) at a
member, on a word of read pieces: with the candidates right-linear and fixed by the unit state, the combinations of
the kernel vectors are right-linear and fixed by `𝔇`, and every combination of the candidates fixed by `𝔇` is one of
them. -/
theorem node_family_of_mem (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hcRL : ∀ j, R.RightLinVec laws (c j))
    (h1 : ∀ x : Fin n → L.K, ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 →
      stateMat U S₁ * ∑ j, x j • c j = ∑ j, x j • c j)
    {m : ℕ} (K : Fin m → Fin n → L.K) (hKsol : ∀ k, C.NodeTests U cls c (K k))
    (hKspan : ∀ x, C.NodeTests U cls c x → x ∈ Submodule.span L.K (Set.range K)) :
    (∀ k, R.RightLinVec laws (∑ j, K k j • c j) ∧
      stateMat U D * ∑ j, K k j • c j = ∑ j, K k j • c j) ∧
    ∀ Y, Y ∈ Submodule.span L.K (Set.range c) → stateMat U D * Y = Y →
      Y ∈ Submodule.span L.K (Set.range fun k => ∑ j, K k j • c j) := by
  have hiff := fun x => nodeTests_iff hAL U hU cls hcls D hD c x (h1 x)
  refine ⟨fun k => ⟨rightLinVec_sum _ _ _ fun j _ => hcRL j, (hiff (K k)).mp (hKsol k)⟩, fun Y hYc hDY => ?_⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hYc
  have ht : C.NodeTests U cls c x := (hiff x).mpr (by rw [hx]; exact hDY)
  have hmem := Submodule.mem_map_of_mem (f := Fintype.linearCombination L.K c) (hKspan x ht)
  rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply] at hmem
  rw [← hx]
  convert hmem using 3
  funext k
  simp [Fintype.linearCombination_apply]

/-- **The projected candidates from one spanning fact** (Section 15) at a member: at a node `A₁ ++ B₁`
of a word of read pieces with right-linear candidates `c` fixed by the joined corner state `y`, and a set `P` of
vectors containing the candidates whose images under `𝔇` lie in the span of the candidates, the projection `𝔇 c_α` of
every candidate is the combination of the flagged candidates with the coefficients `coef α`, and the flagged projected
candidates are right-linear, fixed by `𝔇`, and span `𝔇 X` for every `X ∈ P`. -/
theorem join_projected_of_span (hA : A.Laws) (hAL : C.ActionLaws) (A₁ B₁ : List (Fin V.pieces))
    (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hcRL : ∀ j, R.RightLinVec laws (c j)) (hQc : ∀ j, stateMat (A₁ ++ B₁) y * c j = c j)
    (P : Set (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K))
    (hcP : ∀ j, c j ∈ P) (hP : ∀ X ∈ P, stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    (∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j) ∧
    (∀ s, R.RightLinVec laws (stateMat (A₁ ++ B₁) D *
        c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) ∧
      stateMat (A₁ ++ B₁) D * (stateMat (A₁ ++ B₁) D *
        c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) =
      stateMat (A₁ ++ B₁) D * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) ∧
    ∀ X ∈ P, stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range fun s => stateMat (A₁ ++ B₁) D *
      c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) := by
  have hadj : R.adj (stateMat (A₁ ++ B₁) D) = stateMat (A₁ ++ B₁) D := stateMat_corner_adj hAL cls hcls D hD
  have hidem : stateMat (A₁ ++ B₁) D * stateMat (A₁ ++ B₁) D = stateMat (A₁ ++ B₁) D :=
    stateMat_corner_idem hAL hU cls hcls D hD
  -- the flagged candidates are fixed by the unit state
  have h1 : ∀ x : Fin (sel₁ (blocksOf R c 1)).length → L.K, ∀ S₁ : C.NMor [] (A₁ ++ B₁),
      S₁.ω = opCoords (A₁ ++ B₁) 1 →
        stateMat (A₁ ++ B₁) S₁ * ∑ j, x j • selFam c j = ∑ j, x j • selFam c j := by
    intro x S₁ hS₁
    refine stateMat_mul_fix hAL hU hS₁ hy (blockAverage_idem A₁ B₁ cls) ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, hQc]
  -- the kernel family of the flagged candidates
  have hnode := node_family_of_mem hAL (A₁ ++ B₁) hU cls hcls D hD (selFam c) (fun j => hcRL _) h1
    (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)))
    (fun k => (nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 _).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W _).mpr ((testArr_mulVec_eq_zero_iff c W _).mp
        (testArr_mulVec_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k))))
    (fun x hx => mem_span_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) x
      ((testArr_mulVec_eq_zero_iff c W x).mpr ((testMatrix_mulVec_eq_zero_iff (selFam c) W x).mp
        ((nodeTests_iff_list (A₁ ++ B₁) cls (selFam c) W hW1 hW2 x).mp hx))))
  obtain ⟨hgfix, hgmem⟩ := hnode
  have hgspan : ∀ X ∈ P, stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K
      (Set.range fun k => ∑ j, kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k j • selFam c j) :=
    fun X hX => hgmem _ (by rw [span_selFam (laws := laws) c]; exact hP X hX)
      (by rw [← Matrix.mul_assoc, hidem])
  -- the projection of each candidate
  have hproj : ∀ α, stateMat (A₁ ++ B₁) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := by
    intro α
    have hsolve : gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ
        lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α =
        rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α := by
      simp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gam (laws := laws) c W), Matrix.one_mulVec]
    have hp := eq_proj_of_gram laws (stateMat (A₁ ++ B₁) D) hadj (kerFam c W) (fun k => (hgfix k).2) (c α)
      (hgspan _ (hcP α)) (lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) (fun i => by
        have := congrFun hsolve i
        rw [gam_eq] at this
        rw [← rhs_eq c W α i, ← this]
        rfl)
    rw [← hp]
    simp only [kerFam, coef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨hproj, fun s => ⟨rightLinVec_stateMat_mul hA D (hcRL _), by rw [← Matrix.mul_assoc, hidem]⟩, ?_⟩
  -- spanning
  have hgram : hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      gramMat R (fun α => stateMat (A₁ ++ B₁) D * c α) := by
    ext α β
    simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
  intro X hX
  have hspan := span_flagSel laws (fun α => stateMat (A₁ ++ B₁) D * c α) _ hgram
  change stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range fun s =>
    (fun α => stateMat (A₁ ++ B₁) D * c α)
      ((flagSel (JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))).get s))
  rw [hspan]
  refine (Submodule.span_le.mpr ?_) (hgspan X hX)
  rintro _ ⟨k, rfl⟩
  change kerFam c W k ∈ _
  rw [show kerFam c W k = stateMat (A₁ ++ B₁) D * kerFam c W k from ((hgfix k).2).symm]
  simp only [kerFam, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-! ## The empty word -/

/-- **On the empty word the joined corner state is the corner** at a member: there is no class three-cycle, so the
class average is the identity and absorbs the block average. -/
theorem blockState_eq_corner_of_nil (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (h0 : (A₁ ++ B₁).length = 0)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls)) : y = D := by
  have hno : ∀ g, g ∉ classThreeCycles cls := fun g hg => by
    have h3 := hg.1.card_supportFinset
    have hle : g.supportFinset.card ≤ (A₁ ++ B₁).length := by simpa using Finset.card_le_univ g.supportFinset
    omega
  have h1 : V.classAverageOp (A₁ ++ B₁) cls = 1 := classAverageOp_eq_one (A₁ ++ B₁) cls hno
  have hav := (classAverageOp_mul_average (A₁ ++ B₁) cls hcls (blockGroup A₁ B₁ cls) (blockGroup_subset A₁ B₁ cls)
    (blockGroup_nonempty A₁ B₁ cls)).1
  rw [h1, Matrix.one_mul] at hav
  apply NMor.ω_injective
  rw [hy, hD, h1]
  exact congrArg (opCoords (A₁ ++ B₁)) hav

/-- **The family of the empty label is the family of the node of the empty word** at a member (the multiplier slots
and the nullary nodes of a tree of intervals). -/
theorem isNodeFamily_labelFamily_nil (hA : A.Laws) (hAL : C.ActionLaws) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin ([] : List (Fin V.pieces)).length → Cl)
    (hcls : ∀ i j, cls i = cls j → ([] : List (Fin V.pieces)).get i = ([] : List (Fin V.pieces)).get j)
    (D : C.NMor [] []) (hD : D.ω = opCoords [] (V.classAverageOp [] cls)) :
    IsNodeFamily laws (stateMat [] D) (labelFamily [] D [[]]) := by
  refine ⟨fun _ => ⟨rightLinVec_stateMat_mul hA D (rightLinVec_ambVec laws _ _), ?_⟩, fun X _ hX0 => ?_⟩
  · change stateMat [] D * (stateMat [] D * _) = stateMat [] D * _
    rw [← Matrix.mul_assoc, stateMat_corner_idem hAL C.liveWord_nil cls hcls D hD]
  · rw [hX0 rfl]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩

/-! ## The join of two node families -/

section Join

variable (A₁ B₁ : List (Fin V.pieces)) (y : C.NMor [] (A₁ ++ B₁))
  (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
  (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
  (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
  {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K)
  (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K)
  (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)

include hjoin hf₁ hf₂ in
/-- **The joined corner state maps the vectors of a node into the span of the chain composites of the families of the
halves** at a member (Lemma 15.24: inside the tensor product of the two child bases): every right-linear `Y`, the
unit when the word of the node is empty. -/
theorem stateMat_block_mem_span (Y : Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K)
    (hY : R.RightLinVec laws Y) (hY0 : (A₁ ++ B₁).map V.base = [] → Y = ambVec laws ((A₁ ++ B₁).map V.base) []) :
    stateMat (A₁ ++ B₁) y * Y ∈
      Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A₁ B₁ g₁ g₂) (Set.range f₁) (Set.range f₂)) := by
  have hmem : ∀ Z₁ Z₂, Z₁ ∈ Submodule.span L.K (Set.range f₁) → Z₂ ∈ Submodule.span L.K (Set.range f₂) →
      chainOn A₁ B₁ Z₁ Z₂ ∈
        Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A₁ B₁ g₁ g₂) (Set.range f₁) (Set.range f₂)) := by
    intro Z₁ Z₂ h₁ h₂
    have hm := Submodule.apply_mem_map₂ (chainBil R (V.mapAppend A₁ B₁)) h₁ h₂
    rw [Submodule.map₂_span_span] at hm
    exact hm
  rcases A₁ with _ | ⟨a, A₁⟩ <;> rcases B₁ with _ | ⟨b, B₁⟩
  · -- both halves empty: `Y` is the unit
    rw [hY0 rfl]
    have e : chainOn [] [] (ambVec laws (([] : List (Fin V.pieces)).map V.base) [])
        (ambVec laws (([] : List (Fin V.pieces)).map V.base) []) =
        ambVec laws ((([] : List (Fin V.pieces)) ++ []).map V.base) [] :=
      chainOn_nil_left (laws := laws) (V := V) [] _
    rw [← e, hjoin _ _ (rightLinVec_ambVec laws _ _) (rightLinVec_ambVec laws _ _)]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
      (hf₂.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
  · -- the left half empty: `Y = 1 ⋆ Y`
    rw [← chainOn_nil_left (laws := laws) (V := V) (b :: B₁) Y, hjoin _ _ (rightLinVec_ambVec laws _ _) hY]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
      (hf₂.2 _ hY fun h => absurd h (List.cons_ne_nil _ _))
  · -- the right half empty: decompose `Y` into chain composites `X₁ ⋆ X₂ = (X₁ X₂) ⋆ 1`
    have hspan := mem_span_chainComp_cast laws ((a :: A₁).map V.base) (([] : List (Fin V.pieces)).map V.base) _
      (V.mapAppend (a :: A₁) []) Y hY
    let T : Matrix (R.Reg × WordIdx R.letterDim (((a :: A₁) ++ []).map V.base)) (R.Reg × Unit) L.K →ₗ[L.K]
        Matrix (R.Reg × WordIdx R.letterDim (((a :: A₁) ++ []).map V.base)) (R.Reg × Unit) L.K :=
      { toFun := fun M => stateMat ((a :: A₁) ++ []) y * M, map_add' := fun M N => Matrix.mul_add _ _ _,
        map_smul' := fun k M => Matrix.mul_smul _ _ _ }
    have hT := Submodule.mem_map_of_mem (f := T) hspan
    rw [Submodule.map_span] at hT
    refine (Submodule.span_le.mpr ?_) hT
    rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
    change stateMat ((a :: A₁) ++ []) y * chainOn (a :: A₁) [] X₁ X₂ ∈ _
    rw [chainOn_nil_right (laws := laws) (a :: A₁) X₁ X₂,
      hjoin _ _ (rightLinVec_mul_nil h₁ h₂) (rightLinVec_ambVec laws _ _)]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_mul_nil h₁ h₂) fun h => absurd h (List.cons_ne_nil _ _))
      (hf₂.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
  · -- both halves nonempty
    exact tensor_span_join (a :: A₁) (b :: B₁) y 𝔇₁ 𝔇₂ hjoin (Set.range f₁) (Set.range f₂)
      (fun X hX => hf₁.2 X hX fun h => absurd h (List.cons_ne_nil _ _))
      (fun X hX => hf₂.2 X hX fun h => absurd h (List.cons_ne_nil _ _)) Y hY

include hjoin hf₁ hf₂ in
/-- **The join of two node families** at a member (Lemma 15.24), on a word of read pieces: with the
families of the halves the families of their nodes (`IsNodeFamily`), the projection of every candidate is the
combination of the flagged candidates with the coefficients `coef α`, and the flagged projected candidates are the
family of the node. -/
theorem join_nodeFamily (hA : A.Laws) (hAL : C.ActionLaws) (hU : C.LiveWord (A₁ ++ B₁)) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin (A₁ ++ B₁).length → Cl)
    (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base))
      (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) → ∃ r, stateMat (A₁ ++ B₁) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A₁ ++ B₁),
      S.ω = opCoords (A₁ ++ B₁) (V.permOp (A₁ ++ B₁) g) ∧ stateMat (A₁ ++ B₁) S = W r) :
    (∀ α, stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂ α =
      ∑ j, coef R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1) (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r)) α j •
        selFam (candFam A₁ B₁ f₁ f₂) j) ∧
    IsNodeFamily laws (stateMat (A₁ ++ B₁) D) (fun s => stateMat (A₁ ++ B₁) D * candFam A₁ B₁ f₁ f₂
      ((sel₂ R.conj (blocksOf R (candFam A₁ B₁ f₁ f₂) 1)
        (fun r => blocksOf R (candFam A₁ B₁ f₁ f₂) (W r))).get s)) := by
  set c := candFam A₁ B₁ f₁ f₂ with hcdef
  have hcRL : ∀ α, R.RightLinVec laws (c α) := fun α =>
    rightLinVec_chainOn A₁ B₁ (hf₁.1 _).1 (hf₂.1 _).1
  have hQc : ∀ α, stateMat (A₁ ++ B₁) y * c α = c α := fun α => by
    simp only [hcdef, candFam]
    rw [hjoin _ _ (hf₁.1 _).1 (hf₂.1 _).1, (hf₁.1 _).2, (hf₂.1 _).2]
  have himg : Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A₁ B₁ g₁ g₂) (Set.range f₁) (Set.range f₂)) ≤
      Submodule.span L.K (Set.range c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
    simp [hcdef, candFam]
  set P : Set (Matrix (R.Reg × WordIdx R.letterDim ((A₁ ++ B₁).map V.base)) (R.Reg × Unit) L.K) :=
    {X | (R.RightLinVec laws X ∧ ((A₁ ++ B₁).map V.base = [] → X = ambVec laws ((A₁ ++ B₁).map V.base) [])) ∨
      X ∈ Set.range c} with hPdef
  have hP : ∀ X ∈ P, stateMat (A₁ ++ B₁) D * X ∈ Submodule.span L.K (Set.range c) := by
    intro X hX
    by_cases hw : (A₁ ++ B₁).map V.base = []
    · -- the node on the empty word: its corner is the joined corner state
      have h0 : (A₁ ++ B₁).length = 0 := by rw [← List.length_map V.base, hw, List.length_nil]
      rw [← blockState_eq_corner_of_nil A₁ B₁ cls hcls h0 D hD y hy]
      rcases hX with ⟨hXRL, hX0⟩ | ⟨α, rfl⟩
      · exact himg (stateMat_block_mem_span A₁ B₁ y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ X hXRL hX0)
      · rw [hQc]
        exact Submodule.subset_span ⟨α, rfl⟩
    · -- a nonempty node: `𝔇 X = y (𝔇 X)` with `𝔇 X` right-linear
      have hXRL : R.RightLinVec laws X := by
        rcases hX with ⟨hXRL, -⟩ | ⟨α, rfl⟩
        · exact hXRL
        · exact hcRL α
      have hQ : stateMat (A₁ ++ B₁) y * (stateMat (A₁ ++ B₁) D * X) = stateMat (A₁ ++ B₁) D * X := by
        rw [← Matrix.mul_assoc, ← stateMat_wordProd hAL, (wordProd_corner_block A₁ B₁ hU cls hcls D hD y hy).2]
      rw [← hQ]
      exact himg (stateMat_block_mem_span A₁ B₁ y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ _
        (rightLinVec_stateMat_mul hA D hXRL) fun h => absurd h hw)
  obtain ⟨hproj, hfix, hspan⟩ := join_projected_of_span hA hAL A₁ B₁ hU cls hcls D hD y hy c hcRL hQc P
    (fun α => Or.inr ⟨α, rfl⟩) hP W hW1 hW2
  exact ⟨hproj, hfix, fun X hX hX0 => hspan X (Or.inl ⟨hX, hX0⟩)⟩

end Join

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
