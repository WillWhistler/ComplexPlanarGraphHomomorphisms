module

public import SymPlGH.Core.GaussianEdgeMajorRankOrder
public import SymPlGH.Core.GaussianLocalModeInterleaving

/-!
# Occupied Fock-mode blocks on whole wires

Each source dart expands into its occupied odd mode letters in mode
order. Their physical destination rank uses edge-major interleaving;
their public rank treats an entire state as one graded letter. The
blockwise lemmas identify same-wire and distinct-wire crossings.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement.OddInversions

variable {α : Type}

/-- The cross phase depends only on the induced order. -/
theorem listCrossPhase_rank_congr
    (odd : α → Bool) (rank₁ rank₂ : α → ℕ)
    (first second : List α)
    (hcmp : ∀ a ∈ first, ∀ b ∈ second,
      (rank₁ a > rank₁ b ↔ rank₂ a > rank₂ b)) :
    listCrossPhase odd rank₁ first second =
      listCrossPhase odd rank₂ first second := by
  unfold listCrossPhase
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := hcmp (first.get i) (List.get_mem first i)
    (second.get j) (List.get_mem second j)
  simp only [List.get_eq_getElem] at *
  by_cases hi : odd first[i.val]
  · by_cases hj : odd second[j.val]
    · by_cases hr : rank₁ first[i.val] > rank₁ second[j.val]
      · have hr₂ := h.mp hr
        simp [hi, hj, hr, hr₂]
      · have hr₂ : ¬rank₂ first[i.val] > rank₂ second[j.val] :=
          fun x => hr (h.mpr x)
        simp [hi, hj, hr, hr₂]
    · simp [hj]
  · simp [hi]

/-- The cross phase is additive over blocks on the left. -/
theorem listCrossPhase_flatMap_left
    {γ : Type} (odd : α → Bool) (rank : α → ℕ)
    (block : γ → List α) (xs : List γ) (ys : List α) :
    listCrossPhase odd rank (xs.flatMap block) ys =
      (xs.map fun x => listCrossPhase odd rank (block x) ys).sum := by
  induction xs with
  | nil =>
      change listCrossPhase odd rank [] ys = 0
      unfold listCrossPhase
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
        ext i
        exact Fin.elim0 i
      simp only [List.length_nil, hempty, Finset.sum_empty]
  | cons x rest ih =>
      simp [List.flatMap_cons, listCrossPhase_append_left, ih]

/-- The cross phase is additive over blocks on the right. -/
theorem listCrossPhase_flatMap_right
    {γ : Type} (odd : α → Bool) (rank : α → ℕ)
    (xs : List α) (block : γ → List α) (ys : List γ) :
    listCrossPhase odd rank xs (ys.flatMap block) =
      (ys.map fun y => listCrossPhase odd rank xs (block y)).sum := by
  induction ys with
  | nil =>
      change listCrossPhase odd rank xs [] = 0
      unfold listCrossPhase
      conv_lhs => rw [Finset.sum_comm]
      simp
  | cons y rest ih =>
      simp [List.flatMap_cons, listCrossPhase_append_right, ih]

/-- One occupied mode letter carries its wire, mode number, and shore. -/
abbrev EdgeModeLetter (e : ℕ) := Fin e × ℕ × Bool

/-- The modes of one shore of a wire, in order. -/
def wireModeBlock {e : ℕ}
    (width : Fin e → ℕ) (edge : Fin e) (right : Bool) :
    List (EdgeModeLetter e) :=
  List.ofFn fun mode : Fin (width edge) =>
    (edge, mode.val, right)

/-- The modes of the left shore of a wire. -/
def leftWireModeBlock {e : ℕ}
    (width : Fin e → ℕ) (edge : Fin e) :
    List (EdgeModeLetter e) :=
  wireModeBlock width edge false

/-- The modes of the right shore of a wire. -/
def rightWireModeBlock {e : ℕ}
    (width : Fin e → ℕ) (edge : Fin e) :
    List (EdgeModeLetter e) :=
  wireModeBlock width edge true

/-- The edge-major physical rank of a mode letter. -/
def edgeModePhysicalRank {e : ℕ}
    (width : Fin e → ℕ) (letter : EdgeModeLetter e) : ℕ :=
  edgeMajorPhysicalRank (edgeBlockPrefixOffset width)
    letter.1 letter.2.1 letter.2.2

/-- The public paired rank of a mode letter. -/
def edgeModePublicRank {e : ℕ}
    (letter : EdgeModeLetter e) : ℕ :=
  publicPairedEdgeRank letter.1 letter.2.2

/-- Every letter of the mode block of a wire belongs to that wire. -/
theorem mem_wireModeBlock
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool)
    (letter : EdgeModeLetter e)
    (hmem : letter ∈ wireModeBlock width edge right) :
    letter.1 = edge ∧ letter.2.2 = right ∧
      letter.2.1 < width edge := by
  obtain ⟨mode, hmode⟩ := List.mem_ofFn.mp hmem
  cases hmode.symm
  exact ⟨rfl, rfl, mode.isLt⟩

/-- Entry `i` of the wire mode block of `edge` on a side is `(edge, i, right)`. -/
theorem wireModeBlock_get
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool)
    (i : Fin (wireModeBlock width edge right).length) :
    (wireModeBlock width edge right).get i =
      (edge, i.val, right) := by
  unfold wireModeBlock at i ⊢
  rw [List.get_ofFn]
  simp

/-- A wire mode block has zero internal phase in the physical order. -/
theorem listOddPhase_wireModeBlock_physical_zero
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool) :
    listOddPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (wireModeBlock width edge right) = 0 := by
  unfold listOddPhase
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i < j
  · have hnot : ¬edgeModePhysicalRank width
        ((wireModeBlock width edge right).get i) >
        edgeModePhysicalRank width
          ((wireModeBlock width edge right).get j) := by
      rw [wireModeBlock_get, wireModeBlock_get]
      cases right <;>
        simp only [edgeModePhysicalRank,
          edgeMajorPhysicalRank, Bool.false_eq_true,
          ↓reduceIte] <;> omega
    simp only [List.get_eq_getElem] at hnot ⊢
    simp [hij, hnot]
  · simp [hij]

/-- A wire mode block has zero internal phase in the public order. -/
theorem listOddPhase_wireModeBlock_public_zero
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool) :
    listOddPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (wireModeBlock width edge right) = 0 := by
  unfold listOddPhase
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [wireModeBlock_get, wireModeBlock_get]
  simp [edgeModePublicRank]

/-- Two whole occupied-mode blocks on distinct wires have identical
physical and public cross phases, regardless of their shores. -/
theorem listCrossPhase_wireModeBlocks_distinct
    {e : ℕ} (width : Fin e → ℕ)
    (a b : Fin e) (hne : a ≠ b)
    (rightA rightB : Bool) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (wireModeBlock width a rightA)
        (wireModeBlock width b rightB) =
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (wireModeBlock width a rightA)
        (wireModeBlock width b rightB) := by
  apply listCrossPhase_rank_congr
  intro x hx y hy
  obtain ⟨hxedge, hxside, hxmode⟩ :=
    mem_wireModeBlock width a rightA x hx
  obtain ⟨hyedge, hyside, hymode⟩ :=
    mem_wireModeBlock width b rightB y hy
  rcases x with ⟨xe, xm, xs⟩
  rcases y with ⟨ye, ym, ys⟩
  simp only at hxedge hxside hxmode hyedge hyside hymode
  subst xe
  subst ye
  subst xs
  subst ys
  exact edgeMajorPrefixRank_gt_iff_publicPairedEdgeRank_gt
    width a b hne xm ym hxmode hymode rightA rightB

/-- A whole right state block precedes its whole left partner in the
public paired-dart rank, so every odd-mode pair crosses. -/
theorem listCrossPhase_wireModeBlock_same_public
    {e : ℕ} (width : Fin e → ℕ) (edge : Fin e) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeBlock width edge)
        (rightWireModeBlock width edge) =
      publicSameEdgePhase (width edge) := by
  have hgt : ∀ x ∈ leftWireModeBlock width edge,
      ∀ y ∈ rightWireModeBlock width edge,
        edgeModePublicRank x > edgeModePublicRank y := by
    intro x hx y hy
    obtain ⟨hxedge, hxside, _⟩ :=
      mem_wireModeBlock width edge false x hx
    obtain ⟨hyedge, hyside, _⟩ :=
      mem_wireModeBlock width edge true y hy
    rcases x with ⟨xe, xm, xs⟩
    rcases y with ⟨ye, ym, ys⟩
    simp only at hxedge hxside hyedge hyside
    subst xe
    subst ye
    subst xs
    subst ys
    simp [edgeModePublicRank, publicPairedEdgeRank]
  rw [listCrossPhase_const_true_of_all_rank_gt
    edgeModePublicRank (leftWireModeBlock width edge)
    (rightWireModeBlock width edge) hgt]
  simp [leftWireModeBlock, rightWireModeBlock,
    wireModeBlock, publicSameEdgePhase]

/-- Physical left/right endpoint modes of one wire are interleaved.
Their cross phase is the triangular mode-reversal count. -/
theorem listCrossPhase_wireModeBlock_same_physical
    {e : ℕ} (width : Fin e → ℕ) (edge : Fin e) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeBlock width edge)
        (rightWireModeBlock width edge) =
      physicalSameEdgePhase (width edge) := by
  let eL : Fin (leftWireModeBlock width edge).length ≃
      Fin (width edge) :=
    finCongr (by simp [leftWireModeBlock, wireModeBlock])
  let eR : Fin (rightWireModeBlock width edge).length ≃
      Fin (width edge) :=
    finCongr (by simp [rightWireModeBlock, wireModeBlock])
  have hL (i : Fin (width edge)) :
      (leftWireModeBlock width edge).get (eL.symm i) =
        (edge, i.val, false) := by
    simp [leftWireModeBlock, wireModeBlock, eL, finCongr]
    rfl
  have hR (j : Fin (width edge)) :
      (rightWireModeBlock width edge).get (eR.symm j) =
        (edge, j.val, true) := by
    simp [rightWireModeBlock, wireModeBlock, eR, finCongr]
    rfl
  unfold listCrossPhase physicalSameEdgePhase
  calc
    (∑ left : Fin (leftWireModeBlock width edge).length,
      ∑ right : Fin (rightWireModeBlock width edge).length,
        if true ∧ true ∧
          edgeModePhysicalRank width
              ((leftWireModeBlock width edge).get left) >
            edgeModePhysicalRank width
              ((rightWireModeBlock width edge).get right)
        then (1 : ZMod 2) else 0) =
      ∑ i : Fin (width edge), ∑ j : Fin (width edge),
        if true ∧ true ∧
          edgeModePhysicalRank width
              ((leftWireModeBlock width edge).get (eL.symm i)) >
            edgeModePhysicalRank width
              ((rightWireModeBlock width edge).get (eR.symm j))
        then 1 else 0 := by
      apply Fintype.sum_equiv eL
      intro left
      apply Fintype.sum_equiv eR
      intro right
      simp
    _ = ∑ i : Fin (width edge), ∑ j : Fin (width edge),
        if j < i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hL, hR]
      simp only [true_and, edgeModePhysicalRank,
        edgeMajorPhysicalRank, Bool.false_eq_true, ↓reduceIte]
      by_cases h : j < i
      · have hlt :
          2 * (edgeBlockPrefixOffset width edge + i.val) >
            2 * (edgeBlockPrefixOffset width edge + j.val) + 1 := by
          omega
        simp [h, hlt]
      · have hnot :
          ¬2 * (edgeBlockPrefixOffset width edge + i.val) >
            2 * (edgeBlockPrefixOffset width edge + j.val) + 1 := by
          omega
        simp [h, hnot]

/-- The sum of the physical-rank and public-rank cross phases between the left and right blocks of
    the same wire is `choose (width edge) 2 + width edge` modulo `2`. -/
theorem listCrossPhase_wireModeBlock_same_correction
    {e : ℕ} (width : Fin e → ℕ) (edge : Fin e) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeBlock width edge)
        (rightWireModeBlock width edge) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeBlock width edge)
        (rightWireModeBlock width edge) =
      (((width edge).choose 2 + width edge : ℕ) : ZMod 2) := by
  rw [listCrossPhase_wireModeBlock_same_physical,
    listCrossPhase_wireModeBlock_same_public,
    physical_add_public_sameEdgePhase]

/-- The left-shore modes of a list of wires. -/
def leftWireModeWord {e : ℕ}
    (width : Fin e → ℕ) (edges : List (Fin e)) :
    List (EdgeModeLetter e) :=
  edges.flatMap (leftWireModeBlock width)

/-- The right-shore modes of a list of wires. -/
def rightWireModeWord {e : ℕ}
    (width : Fin e → ℕ) (edges : List (Fin e)) :
    List (EdgeModeLetter e) :=
  edges.flatMap (rightWireModeBlock width)

/-- The modes of one shore of a list of wires. -/
def shoreWireModeWord {e : ℕ}
    (width : Fin e → ℕ) (right : Bool)
    (edges : List (Fin e)) : List (EdgeModeLetter e) :=
  edges.flatMap fun edge => wireModeBlock width edge right

private theorem listCrossPhase_wireBlock_shoreWord_distinct
    {e : ℕ} (width : Fin e → ℕ)
    (a : Fin e) (rest : List (Fin e))
    (right : Bool)
    (hne : ∀ b ∈ rest, a ≠ b) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (wireModeBlock width a right)
        (shoreWireModeWord width right rest) =
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (wireModeBlock width a right)
        (shoreWireModeWord width right rest) := by
  induction rest with
  | nil =>
      change listCrossPhase (fun _ : EdgeModeLetter e => true)
          (edgeModePhysicalRank width) (wireModeBlock width a right) [] =
        listCrossPhase (fun _ : EdgeModeLetter e => true)
          edgeModePublicRank (wireModeBlock width a right) []
      simp [listCrossPhase]
  | cons b tail ih =>
      have hab : a ≠ b := hne b (by simp)
      have htail : ∀ c ∈ tail, a ≠ c := by
        intro c hc
        exact hne c (by simp [hc])
      calc
        listCrossPhase (fun _ : EdgeModeLetter e => true)
            (edgeModePhysicalRank width)
            (wireModeBlock width a right)
            (shoreWireModeWord width right (b :: tail)) =
          listCrossPhase (fun _ : EdgeModeLetter e => true)
              (edgeModePhysicalRank width)
              (wireModeBlock width a right)
              (wireModeBlock width b right) +
            listCrossPhase (fun _ : EdgeModeLetter e => true)
              (edgeModePhysicalRank width)
              (wireModeBlock width a right)
              (shoreWireModeWord width right tail) := by
          change listCrossPhase (fun _ : EdgeModeLetter e => true)
              (edgeModePhysicalRank width)
              (wireModeBlock width a right)
              (wireModeBlock width b right ++
                shoreWireModeWord width right tail) = _
          rw [listCrossPhase_append_right]
        _ = listCrossPhase (fun _ : EdgeModeLetter e => true)
              edgeModePublicRank
              (wireModeBlock width a right)
              (wireModeBlock width b right) +
            listCrossPhase (fun _ : EdgeModeLetter e => true)
              edgeModePublicRank
              (wireModeBlock width a right)
              (shoreWireModeWord width right tail) := by
          rw [listCrossPhase_wireModeBlocks_distinct
            width a b hab right right, ih htail]
        _ = listCrossPhase (fun _ : EdgeModeLetter e => true)
              edgeModePublicRank
              (wireModeBlock width a right)
              (shoreWireModeWord width right (b :: tail)) := by
          change _ = listCrossPhase (fun _ : EdgeModeLetter e => true)
              edgeModePublicRank
              (wireModeBlock width a right)
              (wireModeBlock width b right ++
                shoreWireModeWord width right tail)
          rw [listCrossPhase_append_right]

/-- Within one shore, a duplicate-free list of wire blocks has the
same inversion phase under physical and public destination ranks. -/
theorem listOddPhase_shoreWireModeWord_eq
    {e : ℕ} (width : Fin e → ℕ)
    (right : Bool) (edges : List (Fin e))
    (hnodup : edges.Nodup) :
    listOddPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (shoreWireModeWord width right edges) =
      listOddPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (shoreWireModeWord width right edges) := by
  induction edges with
  | nil =>
      change listOddPhase (fun _ : EdgeModeLetter e => true)
          (edgeModePhysicalRank width) [] =
        listOddPhase (fun _ : EdgeModeLetter e => true)
          edgeModePublicRank []
      unfold listOddPhase
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
        ext i
        exact Fin.elim0 i
      simp only [List.length_nil, hempty, Finset.sum_empty]
  | cons a rest ih =>
      have hsplit := List.nodup_cons.mp hnodup
      have hrest := ih hsplit.2
      have hne : ∀ b ∈ rest, a ≠ b := by
        intro b hb hab
        exact hsplit.1 (hab ▸ hb)
      change listOddPhase (fun _ : EdgeModeLetter e => true)
          (edgeModePhysicalRank width)
          (wireModeBlock width a right ++
            shoreWireModeWord width right rest) =
        listOddPhase (fun _ : EdgeModeLetter e => true)
          edgeModePublicRank
          (wireModeBlock width a right ++
            shoreWireModeWord width right rest)
      rw [listOddPhase_append, listOddPhase_append,
        listOddPhase_wireModeBlock_physical_zero,
        listOddPhase_wireModeBlock_public_zero,
        hrest,
        listCrossPhase_wireBlock_shoreWord_distinct
          width a rest right hne]

private theorem wireBlock_pair_correction
    {e : ℕ} (width : Fin e → ℕ) (a b : Fin e) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeBlock width a)
        (rightWireModeBlock width b) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeBlock width a)
        (rightWireModeBlock width b) =
      if a = b then
        (((width a).choose 2 + width a : ℕ) : ZMod 2)
      else 0 := by
  by_cases h : a = b
  · subst b
    simpa using listCrossPhase_wireModeBlock_same_correction width a
  · change listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (wireModeBlock width a false)
        (wireModeBlock width b true) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (wireModeBlock width a false)
        (wireModeBlock width b true) = _
    rw [listCrossPhase_wireModeBlocks_distinct width a b h false true]
    simp only [ite_eq_right h]
    exact CharTwo.add_self_eq_zero _

/-- For one left wire block against an arbitrary permutation of all
right wire blocks, every distinct-wire comparison cancels. Only its
matching right block contributes the local phase correction. -/
theorem listCrossPhase_leftBlock_rightWord_correction
    {e : ℕ} (width : Fin e → ℕ)
    (a : Fin e) (rightEdges : List (Fin e))
    (hright : rightEdges.Perm (List.finRange e)) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeBlock width a)
        (rightWireModeWord width rightEdges) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeBlock width a)
        (rightWireModeWord width rightEdges) =
      (((width a).choose 2 + width a : ℕ) : ZMod 2) := by
  let physicalPhase (b : Fin e) :=
    listCrossPhase (fun _ : EdgeModeLetter e => true)
      (edgeModePhysicalRank width)
      (leftWireModeBlock width a)
      (rightWireModeBlock width b)
  let publicPhase (b : Fin e) :=
    listCrossPhase (fun _ : EdgeModeLetter e => true)
      edgeModePublicRank
      (leftWireModeBlock width a)
      (rightWireModeBlock width b)
  have hpair (b : Fin e) :
      physicalPhase b + publicPhase b =
        if a = b then
          (((width a).choose 2 + width a : ℕ) : ZMod 2)
        else 0 :=
    wireBlock_pair_correction width a b
  calc
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeBlock width a)
        (rightWireModeWord width rightEdges) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeBlock width a)
        (rightWireModeWord width rightEdges) =
      (rightEdges.map physicalPhase).sum +
        (rightEdges.map publicPhase).sum := by
      simp [rightWireModeWord, physicalPhase, publicPhase,
        listCrossPhase_flatMap_right]
    _ = (rightEdges.map fun b => physicalPhase b + publicPhase b).sum :=
      List.sum_map_add.symm
    _ = ((List.finRange e).map fun b =>
          physicalPhase b + publicPhase b).sum :=
      (hright.map fun b => physicalPhase b + publicPhase b).sum_eq
    _ = ∑ b : Fin e,
          if a = b then
            (((width a).choose 2 + width a : ℕ) : ZMod 2)
          else 0 := by
      simp [List.finRange, List.sum_ofFn, hpair]
    _ = (((width a).choose 2 + width a : ℕ) : ZMod 2) := by
      simp

/-- With one left and one right block per wire, in arbitrary source
orders, the cross-shore physical/public phase difference is the sum
of independent same-wire corrections. -/
theorem listCrossPhase_wireWords_correction
    {e : ℕ} (width : Fin e → ℕ)
    (leftEdges rightEdges : List (Fin e))
    (hleft : leftEdges.Perm (List.finRange e))
    (hright : rightEdges.Perm (List.finRange e)) :
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeWord width leftEdges)
        (rightWireModeWord width rightEdges) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeWord width leftEdges)
        (rightWireModeWord width rightEdges) =
      ∑ edge : Fin e,
        (((width edge).choose 2 + width edge : ℕ) : ZMod 2) := by
  let physicalPhase (a : Fin e) :=
    listCrossPhase (fun _ : EdgeModeLetter e => true)
      (edgeModePhysicalRank width)
      (leftWireModeBlock width a)
      (rightWireModeWord width rightEdges)
  let publicPhase (a : Fin e) :=
    listCrossPhase (fun _ : EdgeModeLetter e => true)
      edgeModePublicRank
      (leftWireModeBlock width a)
      (rightWireModeWord width rightEdges)
  have hblock (a : Fin e) :
      physicalPhase a + publicPhase a =
        (((width a).choose 2 + width a : ℕ) : ZMod 2) :=
    listCrossPhase_leftBlock_rightWord_correction
      width a rightEdges hright
  calc
    listCrossPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeWord width leftEdges)
        (rightWireModeWord width rightEdges) +
      listCrossPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeWord width leftEdges)
        (rightWireModeWord width rightEdges) =
      (leftEdges.map physicalPhase).sum +
        (leftEdges.map publicPhase).sum := by
      simp [leftWireModeWord, physicalPhase, publicPhase,
        listCrossPhase_flatMap_left]
    _ = (leftEdges.map fun a =>
          physicalPhase a + publicPhase a).sum :=
      List.sum_map_add.symm
    _ = ((List.finRange e).map fun a =>
          physicalPhase a + publicPhase a).sum :=
      (hleft.map fun a => physicalPhase a + publicPhase a).sum_eq
    _ = ∑ edge : Fin e,
          (((width edge).choose 2 + width edge : ℕ) : ZMod 2) := by
      simp [List.finRange, List.sum_ofFn, hblock]

/-- For arbitrary permutations of the two shore wires, the entire
occupied-mode word differs from its public state-word expansion only
by the explicit sum of one-wire corrections. -/
theorem listOddPhase_wireWords_correction
    {e : ℕ} (width : Fin e → ℕ)
    (leftEdges rightEdges : List (Fin e))
    (hleft : leftEdges.Perm (List.finRange e))
    (hright : rightEdges.Perm (List.finRange e)) :
    listOddPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (leftWireModeWord width leftEdges ++
          rightWireModeWord width rightEdges) +
      listOddPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (leftWireModeWord width leftEdges ++
          rightWireModeWord width rightEdges) =
      ∑ edge : Fin e,
        (((width edge).choose 2 + width edge : ℕ) : ZMod 2) := by
  have hleftNodup : leftEdges.Nodup :=
    (List.Perm.nodup_iff hleft).2 (List.nodup_finRange e)
  have hrightNodup : rightEdges.Nodup :=
    (List.Perm.nodup_iff hright).2 (List.nodup_finRange e)
  have hleftPhase :
      listOddPhase (fun _ : EdgeModeLetter e => true)
          (edgeModePhysicalRank width) (leftWireModeWord width leftEdges) =
        listOddPhase (fun _ : EdgeModeLetter e => true)
          edgeModePublicRank (leftWireModeWord width leftEdges) := by
    change listOddPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (shoreWireModeWord width false leftEdges) =
      listOddPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (shoreWireModeWord width false leftEdges)
    exact listOddPhase_shoreWireModeWord_eq
      width false leftEdges hleftNodup
  have hrightPhase :
      listOddPhase (fun _ : EdgeModeLetter e => true)
          (edgeModePhysicalRank width) (rightWireModeWord width rightEdges) =
        listOddPhase (fun _ : EdgeModeLetter e => true)
          edgeModePublicRank (rightWireModeWord width rightEdges) := by
    change listOddPhase (fun _ : EdgeModeLetter e => true)
        (edgeModePhysicalRank width)
        (shoreWireModeWord width true rightEdges) =
      listOddPhase (fun _ : EdgeModeLetter e => true)
        edgeModePublicRank
        (shoreWireModeWord width true rightEdges)
    exact listOddPhase_shoreWireModeWord_eq
      width true rightEdges hrightNodup
  rw [listOddPhase_append, listOddPhase_append,
    hleftPhase, hrightPhase]
  let L := listOddPhase (fun _ : EdgeModeLetter e => true)
    edgeModePublicRank (leftWireModeWord width leftEdges)
  let R := listOddPhase (fun _ : EdgeModeLetter e => true)
    edgeModePublicRank (rightWireModeWord width rightEdges)
  let C := listCrossPhase (fun _ : EdgeModeLetter e => true)
    (edgeModePhysicalRank width)
    (leftWireModeWord width leftEdges)
    (rightWireModeWord width rightEdges)
  let D := listCrossPhase (fun _ : EdgeModeLetter e => true)
    edgeModePublicRank
    (leftWireModeWord width leftEdges)
    (rightWireModeWord width rightEdges)
  change (L + R + C) + (L + R + D) = _
  calc
    (L + R + C) + (L + R + D) =
        (L + L) + (R + R) + (C + D) := by abel
    _ = C + D := by
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
      simp
    _ = _ := listCrossPhase_wireWords_correction
      width leftEdges rightEdges hleft hright

end SymPlGH.Core.Gaussian
