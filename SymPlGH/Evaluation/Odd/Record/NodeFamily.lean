module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerColumns
public import SymPlGH.Evaluation.Odd.Record.HeightFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The join of the families of two nodes, either of them possibly on the empty word

See Section 15.

The projected candidates of a join (`join_projected`) are computed from one spanning fact: the corner applied to the
vectors it has to reach lies in the span of the candidates (`join_projected_of_span`, with `node_family_of_mem` the
kernel step). For the families of the nodes of a tree of intervals (`IsNodeFamily`: a corner family on a nonempty
word, the corner applied to the unit on the empty word) this fact holds at every join (`join_nodeFamily`), and the
join is again the family of a node:

* both halves nonempty: `tensor_span_join`;
* the right half empty: every chain composite `X₁ ⋆ X₂` with `X₂` on the empty word is `(X₁ X₂) ⋆ 1`
  (`chainOn_nil_right`), and `𝔇₂ 1` is in the family of the right half;
* the left half empty: every `Y` is `1 ⋆ Y` (`chainOn_nil_left`);
* both halves empty: there is no class three-cycle on the empty word, so the corner of the node is the joined corner
  state (`blockState_eq_corner_of_nil`), and it maps the unit to `𝔇₁ 1 ⋆ 𝔇₂ 1`.

The tables of the join are those of the projected candidates once the projections are known (`joinTables_of_proj`).

* `node_family_of_mem`, `join_projected_of_span`, `stateMat_block_mem_span`, `join_nodeFamily`,
  `joinTables_of_proj`.
* `chainOn_nil_right`, `chainOn_nil_left`, `rightLinVec_mul_nil`, `blockState_eq_corner_of_nil`.
* `isNodeFamily_labelFamily_nil`: the family of the empty label on the empty word is the family of its node.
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

namespace VerificationData
open VerShared (blockAverageOp blockAverage_idem blockGroup blockGroup_nonempty blockGroup_subset candBlocks_eq candFam
  chainOn classAverageOp classAverageOp_mul_average opCoords permOp rightLinVec_chainOn)

variable {V : VerificationData R laws}

/-! ## The kernel step and the projected candidates from one spanning fact -/

/-- **The kernel family spans the fixed combinations of the candidates** (Lemma 15.24, the kernels intersected):
with the candidates right-linear and fixed by the unit state, the combinations of the kernel vectors are right-linear
and fixed by `𝔇`, and every combination of the candidates fixed by `𝔇` is one of them. -/
theorem node_family_of_mem (hM : V.ActMul) (hA : V.ActAdj) (U : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : V.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hcRL : ∀ j, R.RightLinVec laws (c j))
    (h1 : ∀ x : Fin n → L.K, ∀ S₁ : V.NMor [] U, S₁.ω = opCoords U 1 →
      V.stateMat U S₁ * ∑ j, x j • c j = ∑ j, x j • c j)
    {m : ℕ} (K : Fin m → Fin n → L.K) (hKsol : ∀ k, V.NodeTests U cls c (K k))
    (hKspan : ∀ x, V.NodeTests U cls c x → x ∈ Submodule.span L.K (Set.range K)) :
    (∀ k, R.RightLinVec laws (∑ j, K k j • c j) ∧
      V.stateMat U D * ∑ j, K k j • c j = ∑ j, K k j • c j) ∧
    ∀ Y, Y ∈ Submodule.span L.K (Set.range c) → V.stateMat U D * Y = Y →
      Y ∈ Submodule.span L.K (Set.range fun k => ∑ j, K k j • c j) := by
  have hiff := fun x => nodeTests_iff hM hA U cls hcls D hD c x (h1 x)
  refine ⟨fun k => ⟨rightLinVec_sum _ _ _ fun j _ => hcRL j, (hiff (K k)).mp (hKsol k)⟩, fun Y hYc hDY => ?_⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hYc
  have ht : V.NodeTests U cls c x := (hiff x).mpr (by rw [hx]; exact hDY)
  have hmem := Submodule.mem_map_of_mem (f := Fintype.linearCombination L.K c) (hKspan x ht)
  rw [Submodule.map_span, ← Set.range_comp, Fintype.linearCombination_apply] at hmem
  rw [← hx]
  convert hmem using 3
  funext k
  simp [Fintype.linearCombination_apply]

/-- **The projected candidates from one spanning fact** (Section 15): at a node `A ++ B` with
right-linear candidates `c` fixed by the joined corner state `y`, and a set `P` of vectors containing the candidates
whose images under `𝔇` lie in the span of the candidates, the projection `𝔇 c_α` of every candidate is the
combination of the flagged candidates with the coefficients `coef α`, and the flagged projected candidates are
right-linear, fixed by `𝔇`, and span `𝔇 X` for every `X ∈ P`. -/
theorem join_projected_of_span (hM : V.ActMul) (hA : V.ActAdj) (A B : List (Fin V.pieces)) {C : Type} [Fintype C]
    [DecidableEq C] (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls)) {n : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hcRL : ∀ j, R.RightLinVec laws (c j)) (hQc : ∀ j, V.stateMat (A ++ B) y * c j = c j)
    (P : Set (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K))
    (hcP : ∀ j, c j ∈ P) (hP : ∀ X ∈ P, V.stateMat (A ++ B) D * X ∈ Submodule.span L.K (Set.range c)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ r, V.stateMat (A ++ B) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) ∧ V.stateMat (A ++ B) S = W r) :
    (∀ α, V.stateMat (A ++ B) D * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j) ∧
    (∀ s, R.RightLinVec laws (V.stateMat (A ++ B) D *
        c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) ∧
      V.stateMat (A ++ B) D * (V.stateMat (A ++ B) D *
        c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) =
      V.stateMat (A ++ B) D * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) ∧
    ∀ X ∈ P, V.stateMat (A ++ B) D * X ∈ Submodule.span L.K (Set.range fun s => V.stateMat (A ++ B) D *
      c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s)) := by
  have hadj : R.adj (V.stateMat (A ++ B) D) = (V.stateMat (A ++ B) D) := stateMat_corner_adj hA cls hcls D hD
  have hidem : (V.stateMat (A ++ B) D) * (V.stateMat (A ++ B) D) = (V.stateMat (A ++ B) D) :=
    stateMat_corner_idem hM cls hcls D hD
  -- the flagged candidates are fixed by the unit state
  have h1 : ∀ x : Fin (sel₁ (blocksOf R c 1)).length → L.K, ∀ S₁ : V.NMor [] (A ++ B),
      S₁.ω = opCoords (A ++ B) 1 → V.stateMat (A ++ B) S₁ * ∑ j, x j • selFam c j = ∑ j, x j • selFam c j := by
    intro x S₁ hS₁
    refine stateMat_mul_fix hM hS₁ hy (blockAverage_idem A B cls) ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, hQc]
  -- the kernel family of the flagged candidates
  have hnode := node_family_of_mem hM hA (A ++ B) cls hcls D hD (selFam c) (fun j => hcRL _) h1
    (kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)))
    (fun k => (nodeTests_iff_list (A ++ B) cls (selFam c) W hW1 hW2 _).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W _).mpr ((testArr_mulVec_eq_zero_iff c W _).mp
        (testArr_mulVec_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k))))
    (fun x hx => mem_span_kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) x ((testArr_mulVec_eq_zero_iff c W x).mpr
      ((testMatrix_mulVec_eq_zero_iff (selFam c) W x).mp
        ((nodeTests_iff_list (A ++ B) cls (selFam c) W hW1 hW2 x).mp hx))))
  obtain ⟨hgfix, hgmem⟩ := hnode
  have hgspan : ∀ X ∈ P, V.stateMat (A ++ B) D * X ∈
      Submodule.span L.K (Set.range fun k => ∑ j, kvec (blocksOf R c 1) (fun r => blocksOf R c (W r)) k j • selFam c j) :=
    fun X hX => hgmem _ (by rw [span_selFam (laws := laws) c]; exact hP X hX)
      (by rw [← Matrix.mul_assoc, hidem])
  -- the projection of each candidate
  have hproj : ∀ α, (V.stateMat (A ++ B) D) * c α =
      ∑ j, coef R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α j • selFam c j := by
    intro α
    have hsolve : gam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) *ᵥ
        lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α =
        rhs R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α := by
      simp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gam (laws := laws) c W), Matrix.one_mulVec]
    have hp := eq_proj_of_gram laws (V.stateMat (A ++ B) D) hadj (kerFam c W) (fun k => (hgfix k).2) (c α)
      (hgspan _ (hcP α)) (lam R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) α) (fun i => by
        have := congrFun hsolve i
        rw [gam_eq] at this
        rw [← rhs_eq c W α i, ← this]
        rfl)
    rw [← hp]
    simp only [kerFam, coef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨hproj, fun s => ⟨rightLinVec_stateMat_mul D (hcRL _), by rw [← Matrix.mul_assoc, hidem]⟩, ?_⟩
  -- spanning
  have hgram : hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) =
      gramMat R (fun α => (V.stateMat (A ++ B) D) * c α) := by
    ext α β
    simp only [JoinCore.hgram, gramMat, Matrix.of_apply, hproj, trForm_sum_sum, gtr_sel]
  intro X hX
  have hspan := span_flagSel laws (fun α => (V.stateMat (A ++ B) D) * c α) _ hgram
  change (V.stateMat (A ++ B) D) * X ∈ Submodule.span L.K (Set.range fun s =>
    (fun α => (V.stateMat (A ++ B) D) * c α)
      ((flagSel (JoinCore.hgram R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)))).get s))
  rw [hspan]
  refine (Submodule.span_le.mpr ?_) (hgspan X hX)
  rintro _ ⟨k, rfl⟩
  change kerFam c W k ∈ _
  rw [show kerFam c W k = V.stateMat (A ++ B) D * kerFam c W k from ((hgfix k).2).symm]
  simp only [kerFam, Matrix.mul_sum, Matrix.mul_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-! ## Chain composites with a half on the empty word -/

end VerificationData

namespace VerShared

variable {V : VerShared R laws}

/-- **A chain composite with a right factor on the empty word** is the chain composite of the product with the unit. -/
theorem chainOn_nil_right (A : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    chainOn A [] X₁ X₂ = chainOn A [] (X₁ * X₂) (ambVec laws (([] : List (Fin V.pieces)).map V.base) []) := by
  ext ⟨r, u⟩ ⟨s, ⟨⟩⟩
  simp only [chainOn, Matrix.submatrix_apply, chainComp, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.univ_punit, Finset.sum_singleton]
  change _ = ∑ t, (∑ x, X₁ _ (x, ()) * X₂ (x, ()) (t, ())) * (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (t, ()) (s, ())
  simp [Matrix.one_apply]
  rfl

/-- **A chain composite with the unit on the empty word as left factor** is the right factor. -/
theorem chainOn_nil_left (B : List (Fin V.pieces))
    (Y : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn [] B (ambVec laws (([] : List (Fin V.pieces)).map V.base) []) Y = Y := by
  ext ⟨r, u⟩ q
  change (R.chainComp (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) Y) (r, _) q = Y (r, u) q
  rw [chainComp_one_left]

end VerShared

namespace VerificationData
open VerShared (chainOn_nil_left chainOn_nil_right classAverageOp_eq_one)

open VerShared (blockAverageOp blockAverage_idem blockGroup blockGroup_nonempty blockGroup_subset candBlocks_eq candFam
  chainOn classAverageOp classAverageOp_mul_average opCoords permOp rightLinVec_chainOn)
variable {V : VerificationData R laws}

/-- **A right-linear map followed by a right-linear map of the empty word is right-linear.** -/
theorem rightLinVec_mul_nil {w : List (Fin R.letters)}
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} {X₂ : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws (w := []) X₂) : R.RightLinVec laws (X₁ * X₂) :=
  RightLin.mul h₁ h₂

/-- **On the empty word the joined corner state is the corner**: there is no class three-cycle, so the class average
is the identity and absorbs the block average. -/
theorem blockState_eq_corner_of_nil (A B : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (h0 : (A ++ B).length = 0)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls)) : y = D := by
  have hno : ∀ g, g ∉ classThreeCycles cls := fun g hg => by
    have h3 := hg.1.card_supportFinset
    have hle : g.supportFinset.card ≤ (A ++ B).length := by simpa using Finset.card_le_univ g.supportFinset
    omega
  have h1 : V.classAverageOp (A ++ B) cls = 1 := classAverageOp_eq_one (A ++ B) cls hno
  have hav := (classAverageOp_mul_average (A ++ B) cls hcls (blockGroup A B cls) (blockGroup_subset A B cls)
    (blockGroup_nonempty A B cls)).1
  rw [h1, Matrix.one_mul] at hav
  apply NMor.ω_injective
  rw [hy, hD, h1]
  exact congrArg (opCoords (A ++ B)) hav

/-- **The family of the empty label is the family of the node of the empty word** (the multiplier slots and the
nullary nodes of a tree of intervals). -/
theorem isNodeFamily_labelFamily_nil (hM : V.ActMul) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin ([] : List (Fin V.pieces)).length → C)
    (hcls : ∀ i j, cls i = cls j → ([] : List (Fin V.pieces)).get i = ([] : List (Fin V.pieces)).get j)
    (D : V.NMor [] []) (hD : D.ω = opCoords [] (V.classAverageOp [] cls)) :
    IsNodeFamily laws (V.stateMat [] D) (V.labelFamily [] D [[]]) := by
  refine ⟨fun _ => ⟨rightLinVec_stateMat_mul D (rightLinVec_ambVec laws _ _), ?_⟩, fun X _ hX0 => ?_⟩
  · change V.stateMat [] D * (V.stateMat [] D * _) = V.stateMat [] D * _
    rw [← Matrix.mul_assoc, stateMat_corner_idem hM cls hcls D hD]
  · rw [hX0 rfl]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩

/-! ## The join of two node families -/

section Join

variable (A B : List (Fin V.pieces)) (y : V.NMor [] (A ++ B))
  (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
  (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
  (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
  {n₁ n₂ : ℕ} (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
  (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
  (hf₁ : IsNodeFamily laws 𝔇₁ f₁) (hf₂ : IsNodeFamily laws 𝔇₂ f₂)

include hjoin hf₁ hf₂ in
/-- **The joined corner state maps the vectors of a node into the span of the chain composites of the families of the
halves** (Lemma 15.24: inside the tensor product of the two child bases): every right-linear `Y`, the unit when
the word of the node is empty. -/
theorem stateMat_block_mem_span (Y : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K)
    (hY : R.RightLinVec laws Y) (hY0 : (A ++ B).map V.base = [] → Y = ambVec laws ((A ++ B).map V.base) []) :
    V.stateMat (A ++ B) y * Y ∈
      Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A B g₁ g₂) (Set.range f₁) (Set.range f₂)) := by
  -- the chain composite of members of the two spans
  have hmem : ∀ Z₁ Z₂, Z₁ ∈ Submodule.span L.K (Set.range f₁) → Z₂ ∈ Submodule.span L.K (Set.range f₂) →
      chainOn A B Z₁ Z₂ ∈
        Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A B g₁ g₂) (Set.range f₁) (Set.range f₂)) := by
    intro Z₁ Z₂ h₁ h₂
    have hm := Submodule.apply_mem_map₂ (chainBil R (V.mapAppend A B)) h₁ h₂
    rw [Submodule.map₂_span_span] at hm
    exact hm
  rcases A with _ | ⟨a, A⟩ <;> rcases B with _ | ⟨b, B⟩
  · -- both halves empty: `Y` is the unit
    rw [hY0 rfl]
    have e : chainOn [] [] (ambVec laws (([] : List (Fin V.pieces)).map V.base) [])
        (ambVec laws (([] : List (Fin V.pieces)).map V.base) []) =
        ambVec laws ((([] : List (Fin V.pieces)) ++ []).map V.base) [] :=
      chainOn_nil_left (laws := laws) (V := V.toShared) [] _
    rw [← e, hjoin _ _ (rightLinVec_ambVec laws _ _) (rightLinVec_ambVec laws _ _)]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
      (hf₂.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
  · -- the left half empty: `Y = 1 ⋆ Y`
    rw [← chainOn_nil_left (laws := laws) (V := V.toShared) (b :: B) Y, hjoin _ _ (rightLinVec_ambVec laws _ _) hY]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
      (hf₂.2 _ hY fun h => absurd h (List.cons_ne_nil _ _))
  · -- the right half empty: decompose `Y` into chain composites `X₁ ⋆ X₂ = (X₁ X₂) ⋆ 1`
    have hspan := mem_span_chainComp_cast laws ((a :: A).map V.base) (([] : List (Fin V.pieces)).map V.base) _
      (V.mapAppend (a :: A) []) Y hY
    let T : Matrix (R.Reg × WordIdx R.letterDim (((a :: A) ++ []).map V.base)) (R.Reg × Unit) L.K →ₗ[L.K]
        Matrix (R.Reg × WordIdx R.letterDim (((a :: A) ++ []).map V.base)) (R.Reg × Unit) L.K :=
      { toFun := fun M => V.stateMat ((a :: A) ++ []) y * M, map_add' := fun M N => Matrix.mul_add _ _ _,
        map_smul' := fun k M => Matrix.mul_smul _ _ _ }
    have hT := Submodule.mem_map_of_mem (f := T) hspan
    rw [Submodule.map_span] at hT
    refine (Submodule.span_le.mpr ?_) hT
    rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
    change V.stateMat ((a :: A) ++ []) y * chainOn (a :: A) [] X₁ X₂ ∈ _
    rw [chainOn_nil_right (laws := laws) (a :: A) X₁ X₂,
      hjoin _ _ (rightLinVec_mul_nil h₁ h₂) (rightLinVec_ambVec laws _ _)]
    exact hmem _ _ (hf₁.2 _ (rightLinVec_mul_nil h₁ h₂) fun h => absurd h (List.cons_ne_nil _ _))
      (hf₂.2 _ (rightLinVec_ambVec laws _ _) fun _ => rfl)
  · -- both halves nonempty
    exact tensor_span_join (a :: A) (b :: B) y 𝔇₁ 𝔇₂ hjoin (Set.range f₁) (Set.range f₂)
      (fun X hX => hf₁.2 X hX fun h => absurd h (List.cons_ne_nil _ _))
      (fun X hX => hf₂.2 X hX fun h => absurd h (List.cons_ne_nil _ _)) Y hY

include hjoin hf₁ hf₂ in
/-- **The join of two node families** (Section 15): with the families of the halves the families of
their nodes (`IsNodeFamily`), the projection of every candidate is the combination of the flagged candidates with
the coefficients `coef α`, and the flagged projected candidates are the family of the node. -/
theorem join_nodeFamily (hM : V.ActMul) (hA : V.ActAdj) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls)) {q : ℕ}
    (W : Fin q → Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ r, V.stateMat (A ++ B) S = W r)
    (hW2 : ∀ r, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] (A ++ B),
      S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) ∧ V.stateMat (A ++ B) S = W r) :
    (∀ α, V.stateMat (A ++ B) D * candFam A B f₁ f₂ α =
      ∑ j, coef R.conj (blocksOf R (candFam A B f₁ f₂) 1) (fun r => blocksOf R (candFam A B f₁ f₂) (W r)) α j •
        selFam (candFam A B f₁ f₂) j) ∧
    IsNodeFamily laws (V.stateMat (A ++ B) D) (fun s => V.stateMat (A ++ B) D * candFam A B f₁ f₂
      ((sel₂ R.conj (blocksOf R (candFam A B f₁ f₂) 1)
        (fun r => blocksOf R (candFam A B f₁ f₂) (W r))).get s)) := by
  set c := candFam A B f₁ f₂ with hcdef
  have hcRL : ∀ α, R.RightLinVec laws (c α) := fun α =>
    rightLinVec_chainOn A B (hf₁.1 _).1 (hf₂.1 _).1
  have hQc : ∀ α, V.stateMat (A ++ B) y * c α = c α := fun α => by
    simp only [hcdef, candFam]
    rw [hjoin _ _ (hf₁.1 _).1 (hf₂.1 _).1, (hf₁.1 _).2, (hf₂.1 _).2]
  have himg : Submodule.span L.K (Set.image2 (fun g₁ g₂ => chainOn A B g₁ g₂) (Set.range f₁) (Set.range f₂)) ≤
      Submodule.span L.K (Set.range c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨finProdFinEquiv (a, b), ?_⟩
    simp [hcdef, candFam]
  set P : Set (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K) :=
    {X | (R.RightLinVec laws X ∧ ((A ++ B).map V.base = [] → X = ambVec laws ((A ++ B).map V.base) [])) ∨
      X ∈ Set.range c} with hPdef
  have hP : ∀ X ∈ P, V.stateMat (A ++ B) D * X ∈ Submodule.span L.K (Set.range c) := by
    intro X hX
    by_cases hw : (A ++ B).map V.base = []
    · -- the node on the empty word: its corner is the joined corner state
      have h0 : (A ++ B).length = 0 := by rw [← List.length_map V.base, hw, List.length_nil]
      rw [← blockState_eq_corner_of_nil A B cls hcls h0 D hD y hy]
      rcases hX with ⟨hXRL, hX0⟩ | ⟨α, rfl⟩
      · exact himg (stateMat_block_mem_span A B y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ X hXRL hX0)
      · rw [hQc]
        exact Submodule.subset_span ⟨α, rfl⟩
    · -- a nonempty node: `𝔇 X = y (𝔇 X)` with `𝔇 X` right-linear
      have hXRL : R.RightLinVec laws X := by
        rcases hX with ⟨hXRL, -⟩ | ⟨α, rfl⟩
        · exact hXRL
        · exact hcRL α
      have hQ : V.stateMat (A ++ B) y * (V.stateMat (A ++ B) D * X) = V.stateMat (A ++ B) D * X := by
        rw [← Matrix.mul_assoc, ← stateMat_wordProd hM, (wordProd_corner_block A B cls hcls D hD y hy).2]
      rw [← hQ]
      exact himg (stateMat_block_mem_span A B y 𝔇₁ 𝔇₂ hjoin f₁ f₂ hf₁ hf₂ _ (rightLinVec_stateMat_mul D hXRL)
        fun h => absurd h hw)
  obtain ⟨hproj, hfix, hspan⟩ := join_projected_of_span hM hA A B cls hcls D hD y hy c hcRL hQc P
    (fun α => Or.inr ⟨α, rfl⟩) hP W hW1 hW2
  exact ⟨hproj, hfix, fun X hX hX0 => hspan X (Or.inl ⟨hX, hX0⟩)⟩

end Join

/-! ## The tables of a join from the projections -/

end VerificationData

namespace VerShared

variable {V : VerShared R laws}
open VerificationData (blocksOf_join isUnit_gam memCount_semTab selFam)

/-- **The step of the fold at a join prints the tables of the flagged projected candidates**
(Section 15) once the projections of the candidates are the combinations of the flagged candidates with the coefficients
`coef α`: the halves carry right-linear families with their tables at nonempty operator lists, the scheme splits the
operators of the node, and the Gram key is `1`. -/
theorem joinTables_of_proj (A B : List (Fin V.pieces)) {n₁ n₂ : ℕ}
    (f₁ : Fin n₁ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (f₂ : Fin n₂ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hcRL₁ : ∀ a, R.RightLinVec laws (f₁ a)) (hcRL₂ : ∀ b, R.RightLinVec laws (f₂ b))
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (hne₁ : ops₁ ≠ []) (hne₂ : ops₂ ≠ []) (sch : List (List Term)) (hs : V.SchemeSplits A B ops ops₁ ops₂ sch)
    (tests : List (Fin ops.length)) (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hproj : ∀ α, 𝔇 * candFam A B f₁ f₂ α =
      ∑ j, coef R.conj (blocksOf R (candFam A B f₁ f₂) 1)
        (fun r => blocksOf R (candFam A B f₁ f₂) (ops.get (tests.get r))) α j • selFam (candFam A B f₁ f₂) j) :
    joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
        (semTab R f₁ ops₁) (semTab R f₂ ops₂) =
      semTab R (fun s => 𝔇 * candFam A B f₁ f₂ ((sel₂ R.conj (blocksOf R (candFam A B f₁ f₂) 1)
        (fun r => blocksOf R (candFam A B f₁ f₂) (ops.get (tests.get r)))).get s)) ops := by
  set c := candFam A B f₁ f₂ with hcdef
  set W : Fin tests.length → _ := fun r => ops.get (tests.get r) with hWdef
  let Bs : Fin ops.length → Blocks L.K (Fintype.card R.Reg) (n₁ * n₂) := fun o => blocksOf R c (ops.get o)
  have hct : (candProgram (recPres L) (Fintype.card R.Reg)).run (sch, semTab R f₁ ops₁, semTab R f₂ ops₂) =
      List.ofFn fun o => encBlk (Bs o) := by
    have hc := candProgram_correct (recPres L) (Fintype.card R.Reg) sch (semTab R f₁ ops₁)
      (semTab R f₂ ops₂)
    rw [hc]
    have hm₁ : memCount (K := (recPres L).K) (semTab R f₁ ops₁) = n₁ := memCount_semTab f₁ ops₁ hne₁
    have hm₂ : memCount (K := (recPres L).K) (semTab R f₂ ops₂) = n₂ := memCount_semTab f₂ ops₂ hne₂
    rw [hm₁, hm₂]
    apply List.ext_get (by rw [List.length_map, List.length_ofFn, hs.1])
    intro o h1 h2
    have ho : o < sch.length := by simpa using h1
    have ho' : o < ops.length := hs.1 ▸ ho
    have h := candBlocks_eq A B f₁ f₂ hcRL₁ hcRL₂ ops ops₁ ops₂ sch hs o
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho', Option.getD_some] at h
    simp only [List.get_eq_getElem, List.getElem_map]
    rw [List.getElem_ofFn]
    exact congrArg encBlk h
  have hBg : Bs gram = blocksOf R c 1 := by simp only [Bs, hgram]
  have hT : testsOf (recPres L) (Fintype.card R.Reg) Bs tests = fun r => blocksOf R c (W r) := rfl
  have hΓ : IsUnit (gam R.conj (Bs gram) (testsOf (recPres L) (Fintype.card R.Reg) Bs tests)).det := by
    rw [hBg, hT]
    exact isUnit_gam (laws := laws) c W
  have hcore := coreProgram_correct (recPres L) R.conj (Fintype.card R.Reg) Bs tests gram hΓ
  rw [hBg, hT] at hcore
  have hj : joinTables (recPres L) R.conj (Fintype.card R.Reg) sch (tests.map Fin.val) gram.val
      (semTab R f₁ ops₁) (semTab R f₂ ops₂) =
      (coreProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        (coreIn (recPres L) (Fintype.card R.Reg) Bs tests gram) := by
    simp only [joinTables]
    rw [hct]
  rw [hj, hcore]
  have hout : ∀ o : Fin ops.length, outBlocks R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r)) (Bs o) =
      blocksOf R (fun s => 𝔇 * c ((sel₂ R.conj (blocksOf R c 1) (fun r => blocksOf R c (W r))).get s))
        (ops.get o) := fun o =>
    (blocksOf_join c W 𝔇 hproj (ops.get o)).symm
  simp only [hout]
  apply List.ext_get (by simp [semTab])
  intro o h1 h2
  simp [semTab, hWdef]
  rfl

end VerShared

end SymPlGH.Evaluation.Odd.Record
