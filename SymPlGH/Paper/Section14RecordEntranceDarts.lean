module

public import SymPlGH.Paper.Section14RecordInterface
public import SymPlGH.Even.Direct.Seed.SeedSiteDegree

/-!
# The remaining graph at the entrance, and its black darts of the left shore (Lemma 14.21)

The diagram `D₀` of Lemma 14.21 has the graph `G` as its remaining graph. We store it as the dart code of the plane
map of the input (`dartCode`): the rotation and the pairing of the darts, the shore of the vertex of every dart, and
the chessboard colour of the face of every dart (Lemma 14.2).

The rotation at a vertex keeps the vertex and changes the colour of the face, so it exchanges the shaded and the
unshaded darts at every vertex; every edge has one dart at its left end. Hence the darts of the left shore number
`|E|` and half of them are shaded (`two_mul_leftShaded`, `leftShaded_dartCode`). This is the count behind the
exponent `q = |E|/2` of Lemma 14.21 and behind the bound `q ≤ |E|/2` of Lemma 14.23. Likewise the shaded darts of
the right shore number `|E|/2` (`rightShaded_dartCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source

/-- **The shaded darts of the left shore** of a dart code (`shore = false` is the left shore). -/
def DartCode.leftShaded (c : DartCode) : ℕ :=
  ((List.range c.count).filter fun i => !(c.shore.getD i false) && c.shaded.getD i false).length

/-- **The shaded darts of the right shore** of a dart code. -/
def DartCode.rightShaded (c : DartCode) : ℕ :=
  ((List.range c.count).filter fun i => c.shore.getD i false && c.shaded.getD i false).length

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

theorem board_wellFormed (x : Input D) : (board D x).WellFormed :=
  let g := (seedGraph x).toOrdinaryInput
  (g.val.computedMap_isPlanar (Classical.choose g.property) (Classical.choose_spec g.property)).1

/-- **The dart code of an instance**: the plane map of the graph with its rotation and pairing, the shore of every
dart (`true` at the right shore), the chessboard colour of the face of every dart (`true` for shaded), and the name of
the corner at every dart: the dart before it in the rotation, plus `2` (the names `0` and `1` are kept for the
marks). -/
def dartCode (x : Input D) : DartCode where
  count := (board D x).dartCount
  left := List.ofFn fun d => ((board D x).rotation d).val
  right := List.ofFn fun d => ((board D x).pairing d).val
  shore := List.ofFn fun d => (publicBlockFaceHost (seedGraph x) d).isRight
  shaded := List.ofFn fun d => computedCheckerboardBit (board D x) d
  cornerNames := List.ofFn fun d =>
    (((board D x).rotationPermutation (board_wellFormed x)).symm d).val + 2

theorem length_filter_range (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = (Finset.univ.filter fun d : Fin m => p d.val = true).card := by
  rw [← List.map_coe_finRange, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext d
  simp

theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (a : α) {i : ℕ} (h : i < m) :
    (List.ofFn f).getD i a = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

variable (x : Input D)

/-- The darts of one shore with one colour, as a finite set. -/
def shoreColour (right black : Bool) : Finset (Fin (board D x).dartCount) :=
  Finset.univ.filter fun d =>
    (publicBlockFaceHost (seedGraph x) d).isRight = right ∧ computedCheckerboardBit (board D x) d = black

theorem filter_shore_eq (right black : Bool) :
    (Finset.univ.filter fun d : Fin (board D x).dartCount =>
        (((dartCode x).shore.getD d.val false == right) && ((dartCode x).shaded.getD d.val false == black)) = true) =
      shoreColour x right black := by
  ext d
  simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd : d.val < (board D x).dartCount := d.isLt
  simp [dartCode, List.getD_eq_getElem?_getD, hd]

/-- The rotation exchanges the two colours at one shore. -/
theorem card_shoreColour_swap (right : Bool) :
    (shoreColour x right true).card = (shoreColour x right false).card := by
  have well := board_wellFormed x
  set ρ := (board D x).rotationPermutation well
  have rot : ∀ d, ρ d = (board D x).rotation d := fun _ => rfl
  have toW : ∀ d ∈ shoreColour x right true, ρ d ∈ shoreColour x right false := by
    intro d hd
    simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [rot, host_rotation, black_rotation, hd.2]
    exact ⟨hd.1, rfl⟩
  have toB : ∀ d ∈ shoreColour x right false, ρ d ∈ shoreColour x right true := by
    intro d hd
    simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [rot, host_rotation, black_rotation, hd.2]
    exact ⟨hd.1, rfl⟩
  exact le_antisymm (Finset.card_le_card_of_injOn ρ toW (fun a _ b _ hab => ρ.injective hab))
    (Finset.card_le_card_of_injOn ρ toB (fun a _ b _ hab => ρ.injective hab))

/-- The shore of a dart is the parity of its number: the dart `2e + 1` is at the left end of `e`. -/
theorem isRight_host (d : Fin (board D x).dartCount) :
    (publicBlockFaceHost (seedGraph x) d).isRight = decide (d.val % 2 = 0) := by
  rw [publicBlockFaceHost_eq_ite]
  by_cases h : d.val % 2 = 1
  · simp [h]
  · have h0 : d.val % 2 = 0 := by omega
    simp [h0]

/-- Every edge has one dart at each shore. -/
theorem card_shore (right : Bool) :
    (shoreColour x right true).card + (shoreColour x right false).card = edges D x := by
  rw [← Finset.card_union_of_disjoint]
  · have hset : shoreColour x right true ∪ shoreColour x right false =
        Finset.univ.filter fun d : Fin (board D x).dartCount =>
          (publicBlockFaceHost (seedGraph x) d).isRight = right := by
      ext d
      simp only [shoreColour, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases computedCheckerboardBit (board D x) d <;> simp
    rw [hset]
    let G := seedGraph x
    rw [show edges D x = (Finset.univ : Finset (Fin G.val.edges.length)).card by simp [edges, G, seedGraph]]
    refine Finset.card_bij' (fun d _ => publicBlockFaceEdge G d)
      (fun e _ => if right then rightEndDart G e else leftEndDart G e) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_univ _
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isRight_host]
      cases right <;> simp [rightEndDart, leftEndDart]
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [isRight_host] at hd
      apply Fin.ext
      cases right
      · simp only [Bool.false_eq_true, ↓reduceIte, leftEndDart, publicBlockFaceEdge_val]
        simp at hd; omega
      · simp only [↓reduceIte, rightEndDart, publicBlockFaceEdge_val]
        simp at hd; omega
    · intro e _
      cases right
      · exact edge_leftEndDart G e
      · exact edge_rightEndDart G e
  · rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)

theorem two_mul_card_shoreColour (right : Bool) : 2 * (shoreColour x right true).card = edges D x := by
  have h1 := card_shore x right
  have h2 := card_shoreColour_swap x right
  omega

/-- **Twice the shaded darts of the left shore are the edges.** -/
theorem two_mul_leftShaded : 2 * (dartCode x).leftShaded = edges D x := by
  have h := filter_shore_eq x false true
  unfold DartCode.leftShaded
  rw [show (dartCode x).count = (board D x).dartCount from rfl, length_filter_range]
  have e : (Finset.univ.filter fun d : Fin (board D x).dartCount =>
      (!((dartCode x).shore.getD d.val false) && (dartCode x).shaded.getD d.val false) = true) =
      Finset.univ.filter fun d : Fin (board D x).dartCount =>
        (((dartCode x).shore.getD d.val false == false) && ((dartCode x).shaded.getD d.val false == true)) = true := by
    ext d; simp
  rw [e, h]
  exact two_mul_card_shoreColour x false

/-- **The shaded darts of the left shore number `|E|/2`** (Lemma 14.21: the exponent `q = |E|/2`). -/
theorem leftShaded_dartCode : (dartCode x).leftShaded = edges D x / 2 := by
  have := two_mul_leftShaded x
  omega

/-- **Twice the shaded darts of the right shore are the edges.** -/
theorem two_mul_rightShaded : 2 * (dartCode x).rightShaded = edges D x := by
  have h := filter_shore_eq x true true
  unfold DartCode.rightShaded
  rw [show (dartCode x).count = (board D x).dartCount from rfl, length_filter_range]
  have e : (Finset.univ.filter fun d : Fin (board D x).dartCount =>
      ((dartCode x).shore.getD d.val false && (dartCode x).shaded.getD d.val false) = true) =
      Finset.univ.filter fun d : Fin (board D x).dartCount =>
        (((dartCode x).shore.getD d.val false == true) && ((dartCode x).shaded.getD d.val false == true)) = true := by
    ext d; simp
  rw [e, h]
  exact two_mul_card_shoreColour x true

/-- **The shaded darts of the right shore number `|E|/2`.** -/
theorem rightShaded_dartCode : (dartCode x).rightShaded = edges D x / 2 := by
  have := two_mul_rightShaded x
  omega

/-- **The number of edges of an instance is even.** -/
theorem even_edges : Even (edges D x) := ⟨(dartCode x).leftShaded, by have := two_mul_leftShaded x; omega⟩

/-- The dart code has `2|E|` darts. -/
theorem count_dartCode : (dartCode x).count = 2 * edges D x :=
  dartCount_publicBlockFaceMap (seedGraph x)

end Instance

end SymPlGH.Paper.Section14Record
