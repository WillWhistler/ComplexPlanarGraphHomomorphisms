module

public import SymPlGH.Paper.SmallGadgets.Pieces

/-!
# Connected gadgets read on one block

Let `S` be a set of colours closed under the nonzero entries of `M` (a nonzero
entry has both colours in `S` or both outside), for example a block of a
symmetric matrix (`isClosedColours_blockOf`). In a connected gadget, a
colouring of nonzero weight with one vertex coloured in `S` colours every
vertex in `S` (`mem_of_weight_ne_zero`). Hence the value of a connected gadget
at terminal colours in `S` is its value for the matrix of `M` on `S`
(`gadgetValue_restrict`), and it vanishes when one terminal colour is in `S`
and another is not (`gadgetValue_eq_zero_of_not_mem`).

For a bipartite block the matrix of `M` on `S` is the symmetric matrix of the
matrix `B` between the two sides, read through the colours of the sides
(`sumTable_sideEquiv`), and its value is the sum of the values of the gadgets
with sides over all choices of sides at the inner vertices
(`gadgetValue_sumTable`). Only a proper two-colouring of the graph contributes
(`sidedGadgetValue_eq_zero_of_not_proper`), and a connected graph has at most
one with a given colour at a given vertex (`isProper_unique`).

So the piece of the value of a connected gadget at a colour `y` of the first
terminal is read off a gadget of the block of `y`, and if that block has finite
type in the sense of condition (a), these pieces lie on finitely many lines
(`hasFiniteLines_piece`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

variable {X : Type} [Fintype X] (M : X → X → Qbar)

/-- A set of colours closed under the nonzero entries of `M`. -/
def IsClosedColours (S : Set X) : Prop := ∀ a b, M a b ≠ 0 → (a ∈ S ↔ b ∈ S)

omit [Fintype X] in
/-- A block of a symmetric matrix is closed under its nonzero entries. -/
theorem isClosedColours_blockOf (hM : ∀ a b, M a b = M b a) (y : X) :
    IsClosedColours M (blockOf M y) := by
  intro a b hab
  constructor
  · intro ha
    exact Relation.ReflTransGen.tail ha hab
  · intro hb
    exact Relation.ReflTransGen.tail hb (by rwa [hM])

omit [Fintype X] in
theorem mem_blockOf_self (y : X) : y ∈ blockOf M y := Relation.ReflTransGen.refl

section Weight

variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)

omit [Fintype X] [Fintype V] in
/-- In a connected gadget a colouring of nonzero weight with one vertex in a
closed set of colours has every vertex in it. -/
theorem mem_of_weight_ne_zero {S : Set X} (hS : IsClosedColours M S) (hG : IsConnectedGraph G)
    (τ : Fin n ⊕ V → X) (hw : ∏ e, M (τ (G.src e)) (τ (G.dst e)) ≠ 0) (w0 : Fin n ⊕ V)
    (h0 : τ w0 ∈ S) (w : Fin n ⊕ V) : τ w ∈ S := by
  have key : ∀ a b, Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) a b →
      (τ a ∈ S ↔ τ b ∈ S) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact hS _ _ (Finset.prod_ne_zero_iff.1 hw e (Finset.mem_univ _))
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (hG w0 w)).1 h0

/-- **The value of a connected gadget at colours of a closed set** is its value
for the matrix on that set. -/
theorem gadgetValue_restrict {S : Set X} (hS : IsClosedColours M S) (hG : IsConnectedGraph G)
    (i0 : Fin n) (x : Fin n → S) :
    gadgetValue M G (fun i => (x i : X)) = gadgetValue (fun a b : S => M a.1 b.1) G x := by
  let emb : (V → S) ↪ (V → X) :=
    ⟨fun σ v => (σ v : X), fun σ σ' h => funext fun v => Subtype.ext (congrFun h v)⟩
  unfold gadgetValue
  have hz : ∀ σ : V → X, σ ∉ Finset.univ.map emb →
      ∏ e, M (Sum.elim (fun i => (x i : X)) σ (G.src e))
        (Sum.elim (fun i => (x i : X)) σ (G.dst e)) = 0 := by
    intro σ hσ
    by_contra hw
    apply hσ
    have hall := mem_of_weight_ne_zero M G hS hG (Sum.elim (fun i => (x i : X)) σ) hw (.inl i0)
      (x i0).2
    exact Finset.mem_map.2 ⟨fun v => ⟨σ v, hall (.inr v)⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun σ _ h => hz σ h),
    Finset.sum_map]
  refine Finset.sum_congr (univ_congr' _ _) fun σ _ =>
    Finset.prod_congr rfl fun e _ => ?_
  have h : ∀ u, Sum.elim (fun i => (x i : X)) (emb σ) u = ((Sum.elim x σ u : S) : X) := by
    rintro (i | v) <;> rfl
  rw [h, h]

/-- The value of a connected gadget vanishes when one terminal colour lies in a
closed set and another does not. -/
theorem gadgetValue_eq_zero_of_not_mem {S : Set X} (hS : IsClosedColours M S)
    (hG : IsConnectedGraph G) (x : Fin n → X) (i0 j : Fin n) (hi : x i0 ∈ S) (hj : x j ∉ S) :
    gadgetValue M G x = 0 := by
  unfold gadgetValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra hw
  exact hj (mem_of_weight_ne_zero M G hS hG (Sum.elim x σ) hw (.inl i0) hi (.inl j))

omit [Fintype X] in
/-- **Renumbering the colours.** -/
theorem gadgetValue_equiv {C D : Type} [Fintype C] [Fintype D] (N : D → D → Qbar) (e : C ≃ D)
    (x : Fin n → C) :
    gadgetValue (fun a b => N (e a) (e b)) G x = gadgetValue N G (e ∘ x) := by
  unfold gadgetValue
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e) _ _ fun σ => ?_
  refine Finset.prod_congr rfl fun f _ => ?_
  have h : ∀ u, e (Sum.elim x σ u) = Sum.elim (e ∘ x) (Equiv.arrowCongr (Equiv.refl V) e σ) u := by
    rintro (i | v) <;> rfl
  dsimp only
  rw [h, h]

end Weight

/-! ### Bipartite blocks -/

section Sides

variable {S : Type} (side : S → Bool)

/-- The colours of a set with two sides as colours of the left or the right
side. -/
def sideEquiv : S ≃ {x // side x = false} ⊕ {x // side x = true} where
  toFun x := if h : side x = true then .inr ⟨x, h⟩ else .inl ⟨x, by simpa using h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by
    by_cases h : side x = true <;> simp [h]
  right_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp [hx]

theorem sideEquiv_isRight (x : S) : (sideEquiv side x).isRight = side x := by
  by_cases h : side x = true
  · simp [sideEquiv, h]
  · simp [sideEquiv, h]

/-- Read through the colours of the sides, the symmetric matrix of the matrix
between the sides is the matrix itself, when it vanishes inside each side. -/
theorem sumTable_sideEquiv (N : S → S → Qbar) (hN : ∀ a b, N a b = N b a)
    (hside : ∀ a b, side a = side b → N a b = 0) (a b : S) :
    sumTable (fun (x : {x // side x = false}) (y : {y // side y = true}) => N x.1 y.1)
      (sideEquiv side a) (sideEquiv side b) = N a b := by
  rcases hsa : side a with _ | _ <;> rcases hsb : side b with _ | _ <;>
    simp [sideEquiv, hsa, hsb, sumTable] <;>
    first | exact (hside a b (by rw [hsa, hsb])).symm | exact hN b a

end Sides

theorem sumTable_eq_zero_of_isRight_eq {L R : Type} (B : L → R → Qbar) (a b : L ⊕ R)
    (h : a.isRight = b.isRight) : sumTable B a b = 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp_all [sumTable]

section Proper

variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)

/-- A proper two-colouring of the vertices: the ends of every edge get
different colours. -/
def IsProper (c : Fin n ⊕ V → Bool) : Prop := ∀ e, c (G.src e) ≠ c (G.dst e)

omit [Fintype V] [Fintype E] in
/-- A connected graph has at most one proper two-colouring with a given colour at
a given vertex. -/
theorem isProper_unique (hG : IsConnectedGraph G) {c c' : Fin n ⊕ V → Bool} (hc : IsProper G c)
    (hc' : IsProper G c') (w0 : Fin n ⊕ V) (h : c w0 = c' w0) : c = c' := by
  have key : ∀ a b, Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) a b →
      (c a = c' a ↔ c b = c' b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨e, rfl, rfl⟩ := h
      have h1 := hc e
      have h2 := hc' e
      revert h1 h2
      cases c (G.src e) <;> cases c (G.dst e) <;> cases c' (G.src e) <;> cases c' (G.dst e) <;>
        decide
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  funext w
  exact (key _ _ (hG w0 w)).1 h

variable {L R : Type} [Fintype L] [Fintype R] (B : L → R → Qbar)

/-- A gadget with sides that are not a proper two-colouring has the value
zero. -/
theorem sidedGadgetValue_eq_zero_of_not_proper (c : Fin n ⊕ V → Bool) (hc : ¬ IsProper G c)
    (z : Fin n → L ⊕ R) : sidedGadgetValue B G c z = 0 := by
  unfold sidedGadgetValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h
  · simp only [IsProper, not_forall, not_not] at hc
    obtain ⟨e, he⟩ := hc
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    exact sumTable_eq_zero_of_isRight_eq B _ _ (by rw [h, h, he])
  · rfl

/-- **The symmetric matrix of a block as a sum of gadgets with sides**: the value
for `sumTable B` is the sum, over the sides of the inner vertices, of the values
of the gadget with sides, the terminals on the sides of their colours. -/
theorem gadgetValue_sumTable (z : Fin n → L ⊕ R) :
    gadgetValue (sumTable B) G z =
      ∑ d : V → Bool, sidedGadgetValue B G (Sum.elim (fun i => (z i).isRight) d) z := by
  unfold gadgetValue sidedGadgetValue
  rw [Finset.sum_comm]
  refine Finset.sum_congr (univ_congr' _ _) fun σ _ => ?_
  rw [Finset.sum_eq_single (fun v => (σ v).isRight)]
  · rw [ite_eq_left (by rintro (i | v) <;> rfl)]
  · intro d _ hd
    rw [ite_eq_right (fun h => hd (funext fun v => (h (.inr v)).symm))]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Proper

/-! ### Finitely many lines for the pieces at one colour -/

section Lines

/-- The image of a family on finitely many lines under a map that commutes with
scalars. -/
theorem HasFiniteLines.map {ι κ : Type} {P : (ι → Qbar) → Prop} (h : HasFiniteLines P)
    (F : (ι → Qbar) → (κ → Qbar)) (hF : ∀ (c : Qbar) f, F (c • f) = c • F f) :
    HasFiniteLines fun g => ∃ f, P f ∧ g = F f := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image F, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, c, rfl⟩ := hS f hf
  exact ⟨F g, Finset.mem_image_of_mem _ hg, c, hF c g⟩

/-- A finite union of families on finitely many lines, with the zero function. -/
theorem hasFiniteLines_iUnion {ι κ : Type} [Fintype κ] (P : κ → (ι → Qbar) → Prop)
    (h : ∀ k, HasFiniteLines (P k)) : HasFiniteLines fun f => f = 0 ∨ ∃ k, P k f := by
  choose S hS using h
  refine ⟨insert 0 (Finset.univ.biUnion S), ?_⟩
  rintro f (rfl | ⟨k, hk⟩)
  · exact ⟨0, Finset.mem_insert_self _ _, 1, by simp⟩
  · obtain ⟨g, hg, c, rfl⟩ := hS k f hk
    exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hg⟩), c, rfl⟩

/-- Functions on a set with at most one point lie on one line. -/
theorem hasFiniteLines_of_subsingleton {ι : Type} [Subsingleton ι] [Nonempty ι]
    (P : (ι → Qbar) → Prop) : HasFiniteLines P := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨{fun _ => 1}, fun f _ => ⟨_, Finset.mem_singleton_self _, f i, ?_⟩⟩
  funext j
  simp [Subsingleton.elim j i]

variable (hM : ∀ a b, M a b = M b a)
include hM

/-- **The pieces of connected gadgets at a colour of a block of finite type lie
on finitely many lines**: if the block of `y` satisfies condition (a), the
values of the connected gadgets with `n` terminals, restricted to the
colourings with colour `y` at the terminal `i0`, lie on finitely many lines. -/
theorem hasFiniteLines_piece (y : X) (hy : BlockHasFiniteType M (blockOf M y)) (n : ℕ)
    (i0 : Fin n) :
    HasFiniteLines fun g => ∃ f, IsConnectedGadgetValue M n f ∧
      g = piece (fun x : Fin n → X => x i0) y f := by
  set S := blockOf M y with hSdef
  have hS : IsClosedColours M S := isClosedColours_blockOf M hM y
  -- reading through the matrix on the block
  let ext : ((Fin n → S) → Qbar) → (Fin n → X) → Qbar := fun f x =>
    if h : x i0 = y ∧ ∀ i, x i ∈ S then f fun i => ⟨x i, h.2 i⟩ else 0
  have hext : ∀ (c : Qbar) f, ext (c • f) = c • ext f := by
    intro c f
    funext x
    simp only [ext, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hread : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E),
      IsConnectedGraph G → piece (fun x : Fin n → X => x i0) y (gadgetValue M G) =
        ext (gadgetValue (fun a b : S => M a.1 b.1) G) := by
    intro V E _ _ G hG
    funext x
    simp only [piece, ext]
    by_cases h0 : x i0 = y
    · by_cases hall : ∀ i, x i ∈ S
      · rw [ite_eq_left h0, dite_eq_left ⟨h0, hall⟩]
        exact gadgetValue_restrict M G hS hG i0 fun i => ⟨x i, hall i⟩
      · rw [ite_eq_left h0, dite_eq_right (fun h => hall h.2)]
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact gadgetValue_eq_zero_of_not_mem M G hS hG x i0 j (h0 ▸ mem_blockOf_self M y) hj
    · rw [ite_eq_right h0, dite_eq_right (fun h => h0 h.1)]
  rcases hy with ⟨x0, hx0, -⟩ | ⟨-, hft⟩ | ⟨side, hside, -, hft⟩
  · -- an isolated colour: the matrix on the block has one colour
    have hsub : Subsingleton (Fin n → S) := by
      constructor
      intro a b
      funext i
      have key : ∀ w ∈ S, w = x0 := fun w hw => by rw [hx0] at hw; exact hw
      exact Subtype.ext ((key _ (a i).2).trans (key _ (b i).2).symm)
    have hne : Nonempty (Fin n → S) := ⟨fun _ => ⟨y, mem_blockOf_self M y⟩⟩
    refine ((hasFiniteLines_of_subsingleton
      (IsGadgetValue (fun a b : S => M a.1 b.1) n)).map ext hext).mono ?_
    rintro _ ⟨f, ⟨V, E, _, _, G, hd, hG, rfl⟩, rfl⟩
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hd, rfl⟩, hread V E G hG⟩
  · -- a twinned Hadamard matrix of finite type
    refine (HasFiniteLines.map (hft n) ext hext).mono ?_
    rintro _ ⟨f, ⟨V, E, _, _, G, hd, hG, rfl⟩, rfl⟩
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hd, rfl⟩, hread V E G hG⟩
  · -- a bipartite block
    let B := fun (x : {x : S // side x = false}) (y : {y : S // side y = true}) => M x.1.1 y.1.1
    have hB : ∀ a b : S, sumTable B (sideEquiv side a) (sideEquiv side b) = M a.1 b.1 :=
      sumTable_sideEquiv side (fun a b : S => M a.1 b.1) (fun a b => hM a b) hside
    let ext' : ((Fin n → {x : S // side x = false} ⊕ {y : S // side y = true}) → Qbar) →
        (Fin n → X) → Qbar := fun f x =>
      if h : x i0 = y ∧ ∀ i, x i ∈ S then f fun i => sideEquiv side ⟨x i, h.2 i⟩ else 0
    have hext' : ∀ (c : Qbar) f, ext' (c • f) = c • ext' f := by
      intro c f
      funext x
      simp only [ext', Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    let b0 := side ⟨y, mem_blockOf_self M y⟩
    refine (hasFiniteLines_iUnion (fun sides : Fin n → Bool => fun g => ∃ f,
      IsSidedGadgetValue B sides f ∧ g = ext' f) fun sides => HasFiniteLines.map (hft n sides) ext' hext').mono ?_
    rintro _ ⟨f, ⟨V, E, _, _, G, hd, hG, rfl⟩, rfl⟩
    rw [hread V E G hG]
    have hval : ∀ x' : Fin n → S, gadgetValue (fun a b : S => M a.1 b.1) G x' =
        ∑ d : V → Bool, sidedGadgetValue B G
          (Sum.elim (fun i => (sideEquiv side (x' i)).isRight) d) (sideEquiv side ∘ x') := by
      intro x'
      rw [show (fun a b : S => M a.1 b.1) = fun a b => sumTable B (sideEquiv side a)
        (sideEquiv side b) from funext₂ fun a b => (hB a b).symm, gadgetValue_equiv,
        gadgetValue_sumTable]
      rfl
    by_cases hc : ∃ c : Fin n ⊕ V → Bool, IsProper G c ∧ c (.inl i0) = b0
    · obtain ⟨c, hcp, hc0⟩ := hc
      right
      refine ⟨fun i => c (.inl i), _, ⟨V, E, inferInstance, inferInstance, G, hd,
        fun v => c (.inr v), rfl⟩, ?_⟩
      funext x
      simp only [ext, ext']
      split_ifs with h
      · rw [hval]
        have hsplit : Sum.elim (fun i => c (.inl i)) (fun v => c (.inr v)) = c := by
          funext u; rcases u with _ | _ <;> rfl
        rw [hsplit]
        rw [Finset.sum_eq_single (fun v => c (.inr v))]
        · by_cases hmatch : ∀ i, (sideEquiv side ⟨x i, h.2 i⟩).isRight = c (.inl i)
          · congr 1
            funext u
            rcases u with i | v
            · exact hmatch i
            · rfl
          · rw [sidedGadgetValue_eq_zero_of_not_proper]
            · symm
              unfold sidedGadgetValue
              refine Finset.sum_eq_zero fun σ _ => ?_
              rw [ite_eq_right]
              intro hσ
              push Not at hmatch
              obtain ⟨i, hi⟩ := hmatch
              exact hi (hσ (.inl i))
            · intro hp
              apply hmatch
              have := isProper_unique G hG hp hcp (.inl i0) (by
                simp only [Sum.elim_inl, sideEquiv_isRight, hc0]
                simp only [b0, h.1])
              intro i
              exact congrFun this (.inl i)
        · intro d _ hd'
          rw [sidedGadgetValue_eq_zero_of_not_proper]
          intro hp
          have := isProper_unique G hG hp hcp (.inl i0) (by
            simp only [Sum.elim_inl, sideEquiv_isRight, hc0]
            simp only [b0, h.1])
          exact hd' (funext fun v => congrFun this (.inr v))
        · intro hh
          exact absurd (Finset.mem_univ _) hh
      · rfl
    · left
      funext x
      simp only [ext, Pi.zero_apply]
      split_ifs with h
      · rw [hval]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [sidedGadgetValue_eq_zero_of_not_proper]
        intro hp
        exact hc ⟨_, hp, by simp only [Sum.elim_inl, sideEquiv_isRight, b0, h.1]⟩
      · rfl

end Lines

end SymPlGH.Classification
