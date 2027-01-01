module

public import SymPlGH.Paper.InsertableTypedUnaries
public import SymPlGH.FiniteType.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Forgetting the sides (Section 18.6)

For a nonbipartite block with symmetric matrix `A`, read with two sides (every colour of `A` is a
left colour and a right colour), Section 18.6 of the paper observes:

* a gadget with sides of `A` is a gadget of `A` with the same value
  (`typedBoundaryGraphValue_doubleTable_eq`): in the library a gadget with sides is a graph whose
  vertices carry a side, evaluated with the bipartite double `doubleTable A` on the colours
  `C ⊕ C` and each vertex summed over the colours of its side; when every edge joins the two
  sides, its value at terminals coloured on their sides is the value of the same graph for `A`;
* a gadget with sides over a list is a gadget over the same list for `Pl-GH(A)`, with the same
  value, a binary between two sides being read as a binary on the colours of `A`
  (`typedGadgetValue_eq_gadgetValue`): in the library a list with sides is a list of binaries
  and unaries on an ambient colour set whose vertices carry domains, one domain for each side,
  each domain a copy of the colours of `A`; the binary of an edge is read on the colours of `A`
  through the copies of the sides of its two ends, and a unary through the copy of the side of
  its vertex. `typedGadgetValue_eq_gadgetValue_double` is the case of the two sides `C ⊕ C`.

Both are a change of variables in the sum over the colourings of the inner vertices
(`sum_indicator_mul_eq_sum_embed`).
-/

noncomputable section

namespace SymPlGH.Paper.SidesForgotten

open PlanarHom PlanarHom.PrescribedDomains SymPlGH SymPlGH.FiniteType
open SymPlGH.Paper.InsertableUnaries SymPlGH.Paper.TypedUnaries
open scoped BigOperators Matrix

/-! ### The change of variables -/

/-- Summing over the colourings in which every vertex has a colour of its side is summing over
the colourings by the colours of one copy, read through the copy of each side. -/
theorem sum_indicator_mul_eq_sum_embed {V C C' S K : Type} [Fintype V] [DecidableEq V] [Fintype C]
    [Fintype C'] [CommSemiring K] (side : V → S) (P : S → C' → Prop) [∀ s c', Decidable (P s c')]
    (emb : S → C → C')
    (hinj : ∀ s, Function.Injective (emb s)) (hP : ∀ s c', P s c' ↔ ∃ c, emb s c = c')
    (W : (V → C') → K) :
    ∑ f : V → C', (∏ v, if P (side v) (f v) then (1 : K) else 0) * W f =
      ∑ g : V → C, W (fun v => emb (side v) (g v)) := by
  classical
  let φ : (V → C) → (V → C') := fun g v => emb (side v) (g v)
  have φinj : ∀ g ∈ (Finset.univ : Finset (V → C)), ∀ g' ∈ (Finset.univ : Finset (V → C)),
      φ g = φ g' → g = g' := fun g _ g' _ h =>
    funext fun v => hinj (side v) (congrFun h v)
  rw [← Finset.sum_image (f := W) φinj]
  simp_rw [Finset.prod_boole, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, true_implies]
  constructor
  · intro hf
    refine ⟨fun v => Classical.choose ((hP _ _).mp (hf v)), ?_⟩
    funext v
    exact Classical.choose_spec ((hP _ _).mp (hf v))
  · rintro ⟨g, rfl⟩ v
    exact (hP _ _).mpr ⟨g v, rfl⟩

/-! ### Gadgets with sides of `A` -/

section Double

variable {C K : Type} [Field K]

/-- The colour `c` of `A` on the side `s`: a left colour for `s = 0`, a right colour otherwise. -/
def sideColour (s : Fin 2) (c : C) : C ⊕ C := if s = 0 then .inl c else .inr c

theorem shoreOf_sideColour (s : Fin 2) (c : C) : shoreOf (sideColour s c) = s := by
  unfold sideColour
  split_ifs with h
  · simp [shoreOf, h]
  · simp only [shoreOf, Sum.elim_inr]
    omega

theorem sideColour_injective (s : Fin 2) : Function.Injective (sideColour (C := C) s) := by
  intro c d h
  unfold sideColour at h
  split_ifs at h <;> simpa using h

theorem shoreOf_eq_iff (s : Fin 2) (c' : C ⊕ C) :
    shoreOf c' = s ↔ ∃ c, sideColour s c = c' := by
  constructor
  · rintro rfl
    rcases c' with c | c
    · exact ⟨c, by simp [sideColour, shoreOf]⟩
    · exact ⟨c, by simp [sideColour, shoreOf]⟩
  · rintro ⟨c, rfl⟩
    exact shoreOf_sideColour s c

/-- Between two different sides the bipartite double of a symmetric matrix is the matrix. -/
theorem doubleTable_sideColour {A : Matrix C C K} (hA : Aᵀ = A) {s t : Fin 2} (hst : s ≠ t)
    (c d : C) : doubleTable A (sideColour s c) (sideColour t d) = A c d := by
  fin_cases s <;> fin_cases t
  · exact absurd rfl hst
  · simp [doubleTable, sideColour]
  · simp only [doubleTable, sideColour, Fin.reduceFinMk, Fin.isValue, one_ne_zero, ite_false,
      ite_true, Matrix.fromBlocks_apply₂₁]
    rw [hA]
  · exact absurd rfl hst

/-- **A gadget with sides of `A` is a gadget of `A` with the same value.** Let `A` be symmetric
and let every edge of `G` join two vertices of different sides. Then the value of `G` for the
bipartite double of `A`, every vertex summed over the colours of its side, at terminals given
the colours `x` on their sides, is the value of `G` for `A` at `x`. -/
theorem typedBoundaryGraphValue_doubleTable_eq [Fintype C] {I V E : Type} [Fintype I] [Fintype V]
    [Fintype E] {A : Matrix C C K} (hA : Aᵀ = A) (G : MultiGraph (I ⊕ V) E) (side : I ⊕ V → Fin 2)
    (hsides : ∀ e, side (G.src e) ≠ side (G.dst e)) (x : I → C) :
    typedBoundaryGraphValue G (fun _ => doubleTable A) shoreOf side
        (fun i => sideColour (side (.inl i)) (x i)) =
      boundaryGraphValue G (fun _ => A) (fun _ => 1) x := by
  classical
  rw [typedBoundaryGraphValue_eq_pinned G _ shoreOf side _ fun i => shoreOf_sideColour _ _]
  refine Eq.trans (b := ∑ g : V → C, ∏ e, doubleTable A
      (Sum.elim (fun i => sideColour (side (.inl i)) (x i))
        (fun v => sideColour (side (.inr v)) (g v)) (G.src e))
      (Sum.elim (fun i => sideColour (side (.inl i)) (x i))
        (fun v => sideColour (side (.inr v)) (g v)) (G.dst e))) ?_ ?_
  · convert sum_indicator_mul_eq_sum_embed (K := K) (C := C) (C' := C ⊕ C)
      (fun v : V => side (.inr v)) (fun s c' => shoreOf c' = s) sideColour sideColour_injective
      shoreOf_eq_iff (fun f => ∏ e, doubleTable A
        (Sum.elim (fun i => sideColour (side (.inl i)) (x i)) f (G.src e))
        (Sum.elim (fun i => sideColour (side (.inl i)) (x i)) f (G.dst e))) using 1
    exact Finset.sum_congr (by congr) fun _ _ => by
      congr 1
      exact Finset.prod_congr rfl fun _ _ => by congr
  unfold boundaryGraphValue
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun e _ => ?_
  have read (u : I ⊕ V) : Sum.elim (fun i => sideColour (side (.inl i)) (x i))
      (fun v => sideColour (side (.inr v)) (g v)) u = sideColour (side u) (Sum.elim x g u) := by
    rcases u with i | v <;> rfl
  rw [read, read]
  exact doubleTable_sideColour hA (hsides e) _ _

end Double

/-! ### Gadgets with sides over a list -/

section List

variable {C K : Type} [Fintype C] [Field K] {q bt bt' ut ut' dt p e : ℕ}

omit [Fintype C] [Field K] in
/-- Reading a vertex of a two-terminal gadget through the copies of the sides. -/
theorem extend_emb (emb : Fin dt → Fin q → C) (τ : Bool → Fin dt) (privateSide : Fin p → Fin dt)
    (x y : Fin q) (η : Fin p → Fin q) (v : Bool ⊕ Fin p) :
    TwoTerminal.extend (emb (τ false) x) (emb (τ true) y)
        (fun j => emb (privateSide j) (η j)) v =
      emb (Sum.elim τ privateSide v) (TwoTerminal.extend x y η v) := by
  rcases v with (_ | _) | j <;> rfl

/-- **A gadget with sides over a list is a gadget over the same list for `Pl-GH(A)`, with the
same value.** The sides are domains `D s` of an ambient colour set, each a copy `emb s` of the
colours `Fin q` of `A`; the terminals of the gadget `G` have the sides `τ`, its inner vertices the
sides `privateSide`. Read every binary on the colours of `A` through the copies of the sides of
the two ends of its edge (`hM`), and every unary through the copy of the side of its vertex
(`hocc`). Then the value of the gadget with sides, at the colours `x` and `y` of its terminals on
their sides, is the value of the same gadget over the read list at `x` and `y`. -/
theorem typedGadgetValue_eq_gadgetValue (D : Fin dt → Set C) (emb : Fin dt → Fin q → C)
    (hinj : ∀ s, Function.Injective (emb s)) (hD : ∀ s c, c ∈ D s ↔ ∃ c', emb s c' = c)
    (G : TwoTerminal (Fin p) (Fin e)) (τ : Bool → Fin dt) (privateSide : Fin p → Fin dt)
    (label : Fin e → Fin bt) (M : Fin bt → Matrix C C K)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (U : Fin ut → C → K)
    (label' : Fin e → Fin bt') (M' : Fin bt' → Matrix (Fin q) (Fin q) K)
    (occ' : List ((Bool ⊕ Fin p) × Fin ut')) (U' : Fin ut' → Fin q → K)
    (hM : ∀ i c d, M' (label' i) c d =
      M (label i) (emb (Sum.elim τ privateSide (G.src i)) c)
        (emb (Sum.elim τ privateSide (G.dst i)) d))
    (hocc : List.Forall₂ (fun o' o => o'.1 = o.1 ∧
      ∀ c, U' o'.2 c = U o.2 (emb (Sum.elim τ privateSide o.1) c)) occ' occ)
    (x y : Fin q) :
    typedGadgetValue G label privateSide occ M U D (emb (τ false) x) (emb (τ true) y) =
      gadgetValue G label' occ' M' U' x y := by
  classical
  unfold typedGadgetValue gadgetValue
  simp_rw [indicator, mul_assoc]
  refine Eq.trans (b := ∑ η : Fin p → Fin q, (∏ i, M (label i)
      (TwoTerminal.extend (emb (τ false) x) (emb (τ true) y) (fun j => emb (privateSide j) (η j))
        (G.src i))
      (TwoTerminal.extend (emb (τ false) x) (emb (τ true) y) (fun j => emb (privateSide j) (η j))
        (G.dst i))) *
      (occ.map fun o => U o.2 (TwoTerminal.extend (emb (τ false) x) (emb (τ true) y)
        (fun j => emb (privateSide j) (η j)) o.1)).prod) ?_ ?_
  · convert sum_indicator_mul_eq_sum_embed (K := K) privateSide (fun s c => c ∈ D s) emb hinj hD
      _ using 1
  refine Finset.sum_congr rfl fun η _ => ?_
  simp_rw [extend_emb emb τ privateSide x y η]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (hM i _ _).symm
  · congr 1
    induction hocc with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, ih]
      rw [h.1, h.2]

/-- **Forgetting the sides of a list, for the two sides `C ⊕ C`.** The left colours are `inl`,
the right colours `inr`; a binary with sides is a matrix on `C ⊕ C` and is read on the colours
of `A` through the sides of the ends of each edge. -/
theorem typedGadgetValue_eq_gadgetValue_double
    (G : TwoTerminal (Fin p) (Fin e)) (τ : Bool → Fin 2) (privateSide : Fin p → Fin 2)
    (label : Fin e → Fin bt) (M : Fin bt → Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) K)
    (occ : List ((Bool ⊕ Fin p) × Fin ut)) (U : Fin ut → Fin q ⊕ Fin q → K)
    (label' : Fin e → Fin bt') (M' : Fin bt' → Matrix (Fin q) (Fin q) K)
    (occ' : List ((Bool ⊕ Fin p) × Fin ut')) (U' : Fin ut' → Fin q → K)
    (hM : ∀ i c d, M' (label' i) c d =
      M (label i) (sideColour (Sum.elim τ privateSide (G.src i)) c)
        (sideColour (Sum.elim τ privateSide (G.dst i)) d))
    (hocc : List.Forall₂ (fun o' o => o'.1 = o.1 ∧
      ∀ c, U' o'.2 c = U o.2 (sideColour (Sum.elim τ privateSide o.1) c)) occ' occ)
    (x y : Fin q) :
    typedGadgetValue G label privateSide occ M U (fun s => {c | shoreOf c = s})
        (sideColour (τ false) x) (sideColour (τ true) y) =
      gadgetValue G label' occ' M' U' x y :=
  typedGadgetValue_eq_gadgetValue _ sideColour sideColour_injective
    (fun s c => shoreOf_eq_iff s c) G τ privateSide label M occ U label' M' occ' U' hM hocc x y

end List

end SymPlGH.Paper.SidesForgotten
