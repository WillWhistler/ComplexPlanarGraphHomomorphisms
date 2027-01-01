module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerDouble
public import SymPlGH.Assembly.Sheet

/-!
# The pinned value on the bipartite double

A two-sorted code `Q` is a graph code on `l + r` vertices (`Double.code`). Its pinned value for
the symmetric block of a rectangular block `B`, all pins at left vertices with left colours, is the
two-sorted value of `Q` with block `B`, the pins becoming indicator weights at the left vertices
(`Double.pinnedValue_eq`). The symmetric block vanishes on two colours of the same sort; so in a
nonzero term the sort of a vertex's colour changes along every edge, by connectivity every left
vertex gets a left colour or every left vertex gets a right colour, and a left vertex pinned to a
left colour excludes the second.

When `B x α = φ x * Λ (cls x) α`, the two-sorted value with any left weights `w` is the value of `Λ`
on the classes, with left weights `∑_{cls x = a} φ x ^ deg v * w v x`
(`weightedEdgeTableValue_classes`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted (weightedEdgeTableValue symmetricBlock colourSide)
open scoped BigOperators Classical

/-! ### Classes of left colours -/

/-- The number of edge occurrences at the left vertex `v` of a two-sorted code. -/
def leftDegree (g : SymPlGH.TwoSorted.GraphCode) (v : Fin g.leftVertices) : ℕ :=
  (Finset.univ.filter fun e : Fin g.edges.length => (g.edges.get e).1 = v.val).card

theorem prod_left_eq_prod_pow_leftDegree {M : Type*} [CommMonoid M]
    (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid) (f : Fin g.leftVertices → M) :
    ∏ e : Fin g.edges.length, f ⟨(g.edges.get e).1, (h e).1⟩ = ∏ v, f v ^ leftDegree g v := by
  rw [← Finset.prod_fiberwise Finset.univ
    (fun e : Fin g.edges.length => (⟨(g.edges.get e).1, (h e).1⟩ : Fin g.leftVertices))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.prod_const]
  congr 2

/-- **Classes of left colours.** If `B x α = φ x * Λ (cls x) α`, the two-sorted value of `B` with
left weights `w` is the value of `Λ` on the class colours with left weight
`∑_{cls x = a} φ x ^ deg v * w v x` at the left vertex `v` of degree `deg v`. -/
theorem weightedEdgeTableValue_classes {C M R K : Type*} [Fintype C] [Fintype M] [Fintype R]
    [DecidableEq M] [CommSemiring K] (g : SymPlGH.TwoSorted.GraphCode) (h : g.Valid) (cls : C → M)
        (φ : C → K)
    (Λ : M → R → K) (w : Fin g.leftVertices → C → K) (u : Fin g.rightVertices → R → K) :
    weightedEdgeTableValue g h (fun _ x α => φ x * Λ (cls x) α) w u =
      weightedEdgeTableValue g h (fun _ => Λ)
        (fun v a => ∑ x ∈ Finset.univ.filter (fun x => cls x = a), φ x ^ leftDegree g v * w v x)
            u := by
  unfold weightedEdgeTableValue
  let T : (Fin g.leftVertices → M) → K := fun a => ∑ right : Fin g.rightVertices → R,
    (∏ e : Fin g.edges.length, Λ (a ⟨(g.edges.get e).1, (h e).1⟩)
        (right ⟨(g.edges.get e).2, (h e).2⟩)) *
      ∏ v, u v (right v)
  have hL : ∀ left : Fin g.leftVertices → C,
      ∑ right : Fin g.rightVertices → R,
        (∏ e : Fin g.edges.length, φ (left ⟨(g.edges.get e).1, (h e).1⟩) *
          Λ (cls (left ⟨(g.edges.get e).1, (h e).1⟩)) (right ⟨(g.edges.get e).2, (h e).2⟩)) *
          (∏ v, w v (left v)) * ∏ v, u v (right v) =
        (∏ v, (φ (left v) ^ leftDegree g v * w v (left v))) * T (fun v => cls (left v)) := by
    intro left
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun right _ => ?_
    rw [Finset.prod_mul_distrib, prod_left_eq_prod_pow_leftDegree g h (fun v => φ (left v)),
      Finset.prod_mul_distrib]
    ring
  have hR : ∀ a : Fin g.leftVertices → M,
      ∑ right : Fin g.rightVertices → R,
        (∏ e : Fin g.edges.length, Λ (a ⟨(g.edges.get e).1, (h e).1⟩)
            (right ⟨(g.edges.get e).2, (h e).2⟩)) *
          (∏ v, ∑ x ∈ Finset.univ.filter (fun x => cls x = a v), φ x ^ leftDegree g v * w v x) *
            ∏ v, u v (right v) =
        (∏ v, ∑ x ∈ Finset.univ.filter (fun x => cls x = a v), φ x ^ leftDegree g v * w v x) * T
            a := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun right _ => ?_
    ring
  rw [Fintype.sum_congr _ _ hL, Fintype.sum_congr _ _ hR,
    ← Finset.sum_fiberwise Finset.univ (fun (left : Fin g.leftVertices → C) v => cls (left v))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  refine Finset.sum_congr (by ext p; simp [Fintype.mem_piFinset, funext_iff]) fun p hp => ?_
  have hcls : (fun v => cls (p v)) = a := funext fun v => by
    simpa using Fintype.mem_piFinset.1 hp v
  rw [hcls]

/-! ### The pinned value on the double -/

namespace Double

variable {Q : SymPlGH.TwoSorted.GraphCode} {q o : ℕ}

/-- The weight of the pins at a left vertex `v`: `1` at a left colour `x` when every pin at `v`
prescribes the colour `x`, else `0` (the product over the pins at `v` of `[x = pin colour]`). -/
def pinWeight {N : ℕ} {K : Type*} [Zero K] [One K] (pins : List (Fin N × Fin (q + o)))
    (v : Fin Q.leftVertices) (x : Fin q) : K :=
  if ∀ p ∈ pins, p.1.val = v.val → p.2 = Fin.castAdd o x then 1 else 0

/-- The colouring of the double given by a colouring of each shore by its own colours. -/
def shoreColouring (a : Fin Q.leftVertices → Fin q) (b : Fin Q.rightVertices → Fin o) :
    Fin (code Q).vertices → Fin (q + o) :=
  Fin.append (fun v => Fin.castAdd o (a v)) (fun j => Fin.natAdd q (b j))

theorem shoreColouring_left (a : Fin Q.leftVertices → Fin q) (b : Fin Q.rightVertices → Fin o)
    (v : Fin Q.leftVertices) : shoreColouring a b (Fin.castAdd Q.rightVertices v) = Fin.castAdd o
        (a v) :=
  Fin.append_left _ _ v

theorem shoreColouring_right (a : Fin Q.leftVertices → Fin q) (b : Fin Q.rightVertices → Fin o)
    (j : Fin Q.rightVertices) :
    shoreColouring a b (Fin.natAdd Q.leftVertices j) = Fin.natAdd q (b j) :=
  Fin.append_right _ _ j

theorem shoreColouring_injective :
    Function.Injective fun ab : (Fin Q.leftVertices → Fin q) × (Fin Q.rightVertices → Fin o) =>
      shoreColouring ab.1 ab.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  simp only at hab
  refine Prod.ext (funext fun v => ?_) (funext fun j => ?_)
  · have := congrFun hab (Fin.castAdd Q.rightVertices v)
    rw [shoreColouring_left, shoreColouring_left] at this
    exact Fin.castAdd_inj.1 this
  · have := congrFun hab (Fin.natAdd Q.leftVertices j)
    rw [shoreColouring_right, shoreColouring_right] at this
    exact (Fin.natAdd_inj _).1 this

theorem codeGraph_src (hQ : Q.Valid) (valid : (code Q).Valid) (e : Fin Q.edges.length) :
    (codeGraph (code Q) valid).src (finCongr (code_length Q).symm e) =
      Fin.castAdd Q.rightVertices ⟨(Q.edges.get e).1, (hQ e).1⟩ := by
  apply Fin.ext
  change ((code Q).edges.get _).1 = _
  rw [code_get]
  simp

theorem codeGraph_dst (hQ : Q.Valid) (valid : (code Q).Valid) (e : Fin Q.edges.length) :
    (codeGraph (code Q) valid).dst (finCongr (code_length Q).symm e) =
      Fin.natAdd Q.leftVertices ⟨(Q.edges.get e).2, (hQ e).2⟩ := by
  apply Fin.ext
  change ((code Q).edges.get _).2 = _
  rw [code_get]
  simp

theorem colourSide_eq_false_iff (c : Fin (q + o)) : colourSide c = false ↔ c.val < q := by
  induction c using Fin.addCases with
  | left x => simp [x.isLt]
  | right y => simp

/-- The edge product of the symmetric block at a colouring from the shores is the edge product of
the block. -/
theorem prod_symmetricBlock_shoreColouring {K : Type} [CommMonoid K] [Zero K] (hQ : Q.Valid)
    (valid : (code Q).Valid) (B : Fin q → Fin o → K)
    (a : Fin Q.leftVertices → Fin q) (b : Fin Q.rightVertices → Fin o) :
    ∏ e : Fin (code Q).edges.length,
        symmetricBlock B (shoreColouring a b ((codeGraph (code Q) valid).src e))
          (shoreColouring a b ((codeGraph (code Q) valid).dst e)) =
      ∏ e : Fin Q.edges.length, B (a ⟨(Q.edges.get e).1, (hQ e).1⟩)
          (b ⟨(Q.edges.get e).2, (hQ e).2⟩) := by
  rw [← Fintype.prod_equiv (finCongr (code_length Q).symm) _ _ (fun _ => rfl)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [codeGraph_src hQ, codeGraph_dst hQ, shoreColouring_left, shoreColouring_right]
  exact SymPlGH.TwoSorted.symmetricBlock_left_right B _ _

/-- **Connectivity and a left pin force the shores.** On a connected double, a colouring that
agrees with the pins, all at left vertices with left colours and at least one, and has a nonzero
edge product for the symmetric block colours every left vertex by a left colour and every right
vertex by a right colour. -/
theorem exists_shoreColouring {K : Type} [CommSemiring K] (hQ : Q.Valid) (valid : (code Q).Valid)
    (connected : ∀ u v, (codeGraph (code Q) valid).componentSetoid Finset.univ u v)
    (B : Fin q → Fin o → K) (pins : List (Fin (code Q).vertices × Fin (q + o)))
    (hpins : ∀ p ∈ pins, ∃ v : Fin Q.leftVertices, ∃ x : Fin q, p.1.val = v.val ∧ p.2 =
        Fin.castAdd o x)
    (hne : pins ≠ []) (σ : Fin (code Q).vertices → Fin (q + o)) (hσ : ∀ p ∈ pins, σ p.1 = p.2)
    (hprod : ∏ e : Fin (code Q).edges.length,
      symmetricBlock B (σ ((codeGraph (code Q) valid).src e))
          (σ ((codeGraph (code Q) valid).dst e)) ≠ 0) :
    ∃ a b, shoreColouring a b = σ := by
  have hedge : ∀ e, colourSide (σ ((codeGraph (code Q) valid).src e)) ≠
      colourSide (σ ((codeGraph (code Q) valid).dst e)) := fun e hs =>
    hprod (Finset.prod_eq_zero (Finset.mem_univ e)
      (SymPlGH.TwoSorted.symmetricBlock_zero_of_sameSide B _ _ hs))
  have hconst : (codeGraph (code Q) valid).EdgeConstant Finset.univ
      (fun w => decide (colourSide (σ w) = decide (Q.leftVertices ≤ w.val))) := by
    intro e _
    obtain ⟨e', rfl⟩ := (finCongr (code_length Q).symm).surjective e
    have h1 := hedge (finCongr (code_length Q).symm e')
    rw [codeGraph_src hQ, codeGraph_dst hQ] at h1 ⊢
    have hlt : ¬ Q.leftVertices ≤ (Q.edges.get e').1 := not_le.2 (hQ e').1
    simp only [Fin.val_castAdd, Fin.val_natAdd, hlt, decide_false, Nat.le_add_right, decide_true]
    revert h1
    cases colourSide (σ (Fin.castAdd Q.rightVertices ⟨(Q.edges.get e').1, (hQ e').1⟩)) <;>
      cases colourSide (σ (Fin.natAdd Q.leftVertices ⟨(Q.edges.get e').2, (hQ e').2⟩)) <;> simp
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pins hne
  obtain ⟨v₀, x₀, hv₀, hx₀⟩ := hpins p₀ hp₀
  have h₀ : decide (colourSide (σ p₀.1) = decide (Q.leftVertices ≤ p₀.1.val)) = true := by
    rw [hσ p₀ hp₀, hx₀, SymPlGH.TwoSorted.colourSide_left, hv₀]
    simp [v₀.isLt]
  have hside : ∀ w, colourSide (σ w) = decide (Q.leftVertices ≤ w.val) := by
    intro w
    have := PlanarHom.MultiGraph.edgeConstant_respects _ _ _ hconst (connected w p₀.1)
    rw [h₀] at this
    simpa using this
  have hleft : ∀ v : Fin Q.leftVertices, (σ (Fin.castAdd Q.rightVertices v)).val < q := by
    intro v
    have := hside (Fin.castAdd Q.rightVertices v)
    simp only [Fin.val_castAdd, v.isLt, not_le.2, decide_false] at this
    exact (colourSide_eq_false_iff _).1 this
  have hright : ∀ j : Fin Q.rightVertices, q ≤ (σ (Fin.natAdd Q.leftVertices j)).val := by
    intro j
    have := hside (Fin.natAdd Q.leftVertices j)
    simp only [Fin.val_natAdd, Nat.le_add_right, decide_true] at this
    refine not_lt.1 fun hl => ?_
    rw [(colourSide_eq_false_iff _).2 hl] at this
    exact Bool.false_ne_true this
  refine ⟨fun v => ⟨(σ (Fin.castAdd Q.rightVertices v)).val, hleft v⟩,
    fun j => ⟨(σ (Fin.natAdd Q.leftVertices j)).val - q, ?_⟩, ?_⟩
  · have := (σ (Fin.natAdd Q.leftVertices j)).isLt
    have := hright j
    omega
  · funext w
    refine Fin.addCases (motive := fun w => shoreColouring _ _ w = σ w) (fun v => ?_)
        (fun j => ?_) w
    · rw [shoreColouring_left]
      exact Fin.ext rfl
    · rw [shoreColouring_right]
      apply Fin.ext
      have := hright j
      simp only [Fin.val_natAdd]
      omega

theorem pinned_summand_eq {K : Type} [CommSemiring K] (hQ : Q.Valid) (valid : (code Q).Valid)
    (B : Fin q → Fin o → K) (pins : List (Fin (code Q).vertices × Fin (q + o)))
    (hpins : ∀ p ∈ pins, ∃ v : Fin Q.leftVertices, ∃ x : Fin q, p.1.val = v.val ∧ p.2 =
        Fin.castAdd o x)
    (a : Fin Q.leftVertices → Fin q) (b : Fin Q.rightVertices → Fin o) :
    (∏ e : Fin Q.edges.length, B (a ⟨(Q.edges.get e).1, (hQ e).1⟩)
        (b ⟨(Q.edges.get e).2, (hQ e).2⟩)) *
        (∏ v, (pinWeight (Q := Q) pins v (a v) : K)) * ∏ _v : Fin Q.rightVertices, (1 : K) =
      if ∀ p ∈ pins, shoreColouring a b p.1 = p.2 then
        ∏ e : Fin (code Q).edges.length,
          symmetricBlock B (shoreColouring a b ((codeGraph (code Q) valid).src e))
            (shoreColouring a b ((codeGraph (code Q) valid).dst e))
      else 0 := by
  rw [prod_symmetricBlock_shoreColouring hQ valid, Finset.prod_const_one, mul_one]
  have hiff : (∀ p ∈ pins, shoreColouring a b p.1 = p.2) ↔
      ∀ v : Fin Q.leftVertices, ∀ p ∈ pins, p.1.val = v.val → p.2 = Fin.castAdd o (a v) := by
    constructor
    · intro h v p hp hpv
      have : p.1 = Fin.castAdd Q.rightVertices v := Fin.ext hpv
      rw [← h p hp, this, shoreColouring_left]
    · intro h p hp
      obtain ⟨v, x, hv, hx⟩ := hpins p hp
      have : p.1 = Fin.castAdd Q.rightVertices v := Fin.ext hv
      rw [this, shoreColouring_left]
      exact (h v p hp hv).symm
  have hw : ∏ v, (pinWeight (Q := Q) pins v (a v) : K) =
      if ∀ v : Fin Q.leftVertices, ∀ p ∈ pins, p.1.val = v.val → p.2 = Fin.castAdd o (a v) then 1
      else 0 := by
    simp only [pinWeight]
    convert Fintype.prod_boole
  rw [hw]
  by_cases hc : ∀ v : Fin Q.leftVertices, ∀ p ∈ pins, p.1.val = v.val → p.2 = Fin.castAdd o (a v)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hc)),
        mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _
        (eq_false (mt hiff.1 hc)), mul_zero]

/-- **The pinned value on the double.** Let `Q` be a valid two-sorted code and `I` a pinned plane
input on its double `code Q`, with at least one pin and every pin at a left vertex with a left
colour. Its pinned value for the symmetric block of `B` (the public form of the sorted edge `B`) is
the two-sorted value of `Q` with block `B`, right weights `1`, and at each left vertex `v` the
indicator that every pin at `v` prescribes the colour. -/
theorem pinnedValue_eq (F : ExactFieldPresentation) (B : Fin q → Fin o → F.K) (hQ : Q.Valid)
    (I : PinnedFaceInput (q + o)) (hI : I.graph = code Q)
    (hpins : ∀ p ∈ I.pins, ∃ v : Fin Q.leftVertices, ∃ x : Fin q, p.1.val = v.val ∧ p.2 =
        Fin.castAdd o x)
    (hne : I.pins ≠ []) :
    pinnedValue (Assembly.EdgeProblem.sorted F B).member.2 I =
      weightedEdgeTableValue Q hQ (fun _ => B) (fun v x => pinWeight (Q := Q) I.pins v x)
        (fun _ _ => 1) := by
  obtain ⟨g, valid, rotation, connected, genus, face, pins, cofacial⟩ := I
  subst hI
  unfold pinnedValue weightedEdgeTableValue
  dsimp only at hpins hne ⊢
  have htable : (Assembly.EdgeProblem.sorted F B).member.2.interaction.table = symmetricBlock B :=
    rfl
  rw [htable]
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun ab _ _ => shoreColouring ab.1 ab.2)
    (fun _ _ _ => Finset.mem_univ _) (fun ab _ _ ab' _ _ h => shoreColouring_injective h) ?_ ?_
  · intro σ _ hσ
    split_ifs at hσ with hc
    · obtain ⟨a, b, rfl⟩ := exists_shoreColouring hQ valid connected B pins hpins hne σ hc hσ
      refine ⟨(a, b), Finset.mem_univ _, ?_, rfl⟩
      rw [pinned_summand_eq hQ valid B pins hpins a b]
      split_ifs with hc'
      · exact hσ
      · exact absurd hc hc'
    exact absurd rfl hσ
  · intro ab _ _
    exact pinned_summand_eq hQ valid B pins hpins ab.1 ab.2

/-- **The pinned value on the double by classes.** If moreover `B x α = φ x * Λ (cls x) α`, the
pinned value is the value of `Λ` on the class colours with left weight
`∑_{cls x = a} φ x ^ deg v * [pins at v prescribe x]` at the left vertex `v` of degree `deg v`. -/
theorem pinnedValue_eq_classes {m : ℕ} (F : ExactFieldPresentation) (B : Fin q → Fin o → F.K)
    (cls : Fin q → Fin m) (φ : Fin q → F.K) (Λ : Fin m → Fin o → F.K)
    (hB : ∀ x α, B x α = φ x * Λ (cls x) α) (hQ : Q.Valid)
    (I : PinnedFaceInput (q + o)) (hI : I.graph = code Q)
    (hpins : ∀ p ∈ I.pins, ∃ v : Fin Q.leftVertices, ∃ x : Fin q, p.1.val = v.val ∧ p.2 =
        Fin.castAdd o x)
    (hne : I.pins ≠ []) :
    pinnedValue (Assembly.EdgeProblem.sorted F B).member.2 I =
      weightedEdgeTableValue Q hQ (fun _ => Λ)
        (fun v a => ∑ x ∈ Finset.univ.filter (fun x => cls x = a),
          φ x ^ leftDegree Q v * pinWeight (Q := Q) I.pins v x) (fun _ _ => 1) := by
  have h₂ := weightedEdgeTableValue_classes Q hQ cls φ Λ
    (fun v x => (pinWeight (Q := Q) I.pins v x : F.K)) (fun _ _ => (1 : F.K))
  have hB' : (fun (_ : Fin Q.edges.length) x α => φ x * Λ (cls x) α) = fun _ => B := by
    funext _ x α
    exact (hB x α).symm
  rw [hB'] at h₂
  exact (pinnedValue_eq F B hQ I hI hpins hne).trans h₂

end Double

end SymPlGH.Paper.Witnesses
