module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairCanonical

/-!
# The overlap of pair products in canonical form

See Section 15.

`overlap_canonical`: for cycle lists `cs` of the two matchings, the overlap of the pair products is
the sign of the reorderings of the flipped relabelled lists times the overlap of the canonical
lists (the concatenation of canonical cycles) over the reversed spinors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A sign squares to one. -/
theorem signOf_sq (e : ZMod 2) : signOf L e * signOf L e = 1 := by
  unfold signOf; split_ifs <;> simp

/-- Flipping pair blocks does not change the overlap. -/
theorem overlapValue_flip (spinors : SpinorList L S) (conj : L.K →+* L.K) {u : List (Fin S.types)}
    {A B : List (Block spinors.size)} (hv : OverlapValid spinors (u, A, B))
    (twoA : ∀ β ∈ A, β.2.length = 2) (twoB : ∀ β ∈ B, β.2.length = 2)
    (f g : Block spinors.size → Bool) :
    overlapValue (reversedSpinors spinors) conj
        (u, A.map (fun β => flipBlock (f β) β), B.map fun β => flipBlock (g β) β) =
      overlapValue spinors conj (u, A, B) := by
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists]
  apply Finset.sum_congr rfl
  intro y _
  simp only
  rw [productValueL_flip spinors A f hv.1.1 twoA y, productValueL_flip spinors B g hv.2.1 twoB y]

/-- **The overlap of pair products in canonical form.** -/
theorem overlap_canonical (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {u : List (Fin S.types)} {A B : List (Block spinors.size)} (hv : OverlapValid spinors (u, A, B))
    (twoA : ∀ β ∈ A, β.2.length = 2) (twoB : ∀ β ∈ B, β.2.length = 2)
    {cs : List (List ℕ)} (hcs : CycleLists A B u.length cs) (d : Fin (spinors.size + spinors.size)) :
    overlapValue spinors conj (u, A, B) =
      signOf L (kz (keyParity (Fin.addCases par par) (relabelFlip A cs.flatten 1))
          ((relabelFlip A cs.flatten 1).map blockKey) +
        kz (keyParity (Fin.addCases par par) (relabelFlip B cs.flatten 0))
          ((relabelFlip B cs.flatten 0).map blockKey)) *
      overlapValue (reversedSpinors spinors) conj
        (relabelWord cs.flatten u, canonA A cs.flatten d 0 cs, canonB B cs.flatten d 0 cs) := by
  set order := cs.flatten
  have hord : order.Perm (List.range u.length) := hcs.perm
  set sp := reversedSpinors spinors
  set X := relabelFlip A order 1
  set Y := relabelFlip B order 0
  -- step 1: flip; step 2: relabel
  have hvf : OverlapValid sp (u, A.map (fun β => flipBlock (flipBy order 1 β) β),
      B.map fun β => flipBlock (flipBy order 0 β) β) :=
    ⟨cover_flip spinors hv.1 _, cover_flip spinors hv.2 _⟩
  have h12 : overlapValue spinors conj (u, A, B) = overlapValue sp conj (relabelWord order u, X, Y) := by
    rw [← overlapValue_flip spinors conj hv twoA twoB (flipBy order 1) (flipBy order 0)]
    exact (overlapValue_relabel hord sp conj hvf).symm
  rw [h12]
  -- step 3: reorder by keys
  have hvX : OverlapValid sp (relabelWord order u, X, Y) := ⟨cover_relabel sp hord hvf.1,
    cover_relabel sp hord hvf.2⟩
  have twoX : ∀ β ∈ X, β.2 ≠ [] := by
    intro β hβ h0
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
    have := twoA α hα
    unfold flipBlock at h0; split_ifs at h0 <;> simp_all
  have twoY : ∀ β ∈ Y, β.2 ≠ [] := by
    intro β hβ h0
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hγ
    have := twoB α hα
    unfold flipBlock at h0; split_ifs at h0 <;> simp_all
  have hevs : ∀ c ∈ cs, c.length % 2 = 0 := fun c h => (hcs.even c h).2
  have hpA := (canonA_perm hv.1.1.1 twoA hv.1.2 hcs d).symm
  have hpB := (canonB_perm hv.2.1.1 twoB hv.2.2 hcs d).symm
  have hsA := (canonA_keys_sorted A order d cs 0 hevs).1
  have hsB := (canonB_keys_sorted B order d cs 0 hevs).1
  have hparR := parityTable_reversed spinors hpar
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp only
  rw [productValueL_perm_key sp hparR hvX.1.1 twoX hpA y hy,
    productValueL_perm_key sp hparR hvX.2.1 twoY hpB y hy,
    kz_eq_zero_of_sorted _ hsA, kz_eq_zero_of_sorted _ hsB, add_zero, add_zero, map_mul,
    signOf_conj, Doubling.signOf_add]
  have ha := signOf_sq (L := L) (kz (keyParity (Fin.addCases par par) X) (X.map blockKey))
  have hb := signOf_sq (L := L) (kz (keyParity (Fin.addCases par par) Y) (Y.map blockKey))
  linear_combination (-(conj (productValueL sp (relabelWord order u) Y y) *
      productValueL sp (relabelWord order u) X y *
      (signOf L (kz (keyParity (Fin.addCases par par) Y) (Y.map blockKey)) *
        signOf L (kz (keyParity (Fin.addCases par par) Y) (Y.map blockKey))))) * ha +
    (-(conj (productValueL sp (relabelWord order u) Y y) *
      productValueL sp (relabelWord order u) X y)) * hb

/-- The parts of a cover of a concatenated word by blocks inside the two parts. -/
theorem cover_split (sp : SpinorList L S) {u₁ u₂ : List (Fin S.types)} {X₁ X₂ : List (Block sp.size)}
    (cov : BlocksCover sp (u₁ ++ u₂) (X₁ ++ shiftBlocks u₁.length X₂))
    (h₁ : ∀ p ∈ positions X₁, p < u₁.length) :
    BlocksCover sp u₁ X₁ ∧ BlocksCover sp u₂ X₂ := by
  have hpos : positions (X₁ ++ shiftBlocks u₁.length X₂) =
      positions X₁ ++ (positions X₂).map (· + u₁.length) := by
    rw [← positions_shiftBlocks]; simp [positions]
  have nd := cov.1.1
  rw [hpos, List.nodup_append] at nd
  refine ⟨⟨⟨nd.1, ?_⟩, ?_⟩, ⟨⟨(List.nodup_map_iff (fun a b h => by omega)).mp nd.2.1, ?_⟩, ?_⟩⟩
  · intro β hβ
    rw [← cov.1.2 β (List.mem_append_left _ hβ)]
    apply List.map_congr_left
    intro p hp
    rw [List.getElem?_append_left (h₁ p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩))]
  · intro p
    constructor
    · exact h₁ p
    · intro hp
      have := (cov.2 p).mpr (by simp; omega)
      rw [hpos, List.mem_append] at this
      rcases this with h | h
      · exact h
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h; omega
  · intro β hβ
    have hm : (β.1, β.2.map (· + u₁.length)) ∈ X₁ ++ shiftBlocks u₁.length X₂ :=
      List.mem_append_right _ (List.mem_map.mpr ⟨β, hβ, rfl⟩)
    rw [← cov.1.2 _ hm, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    rw [List.getElem?_append_right (by omega)]
    simp
  · intro p
    have := cov.2 (p + u₁.length)
    rw [hpos, List.mem_append, List.length_append] at this
    constructor
    · intro hp
      have h' := this.mp (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      omega
    · intro hp
      rcases this.mpr (by omega) with h | h
      · have := h₁ _ h; omega
      · obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
        have : q = p := by omega
        rwa [this] at hq

/-- The canonical cycle of a cycle list `c`. -/
def cycleRaw {m : ℕ} (A B : List (Block m)) (order : List ℕ) (d : Fin (m + m)) (u : List (Fin S.types))
    (c : List ℕ) : RawProductPair S (m + m) :=
  (c.filterMap fun p => u[p]?,
    cycleA (k := c.length / 2) fun j => cycleIdx A order 1 d (c.getD (2 * j) 0),
    cycleB (k := c.length / 2) fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0))

/-- **The canonical lists split into canonical cycles.** -/
theorem overlap_canon_prod (spinors : SpinorList L S) (conj : L.K →+* L.K) {u : List (Fin S.types)}
    {A B : List (Block spinors.size)} (order : List ℕ) (d : Fin (spinors.size + spinors.size)) :
    ∀ cs : List (List ℕ), (∀ c ∈ cs, ∀ p ∈ c, p < u.length) → (∀ c ∈ cs, c.length % 2 = 0) →
      OverlapValid (reversedSpinors spinors)
        (cs.flatten.filterMap (fun p => u[p]?), canonA A order d 0 cs, canonB B order d 0 cs) →
      overlapValue (reversedSpinors spinors) conj
          (cs.flatten.filterMap (fun p => u[p]?), canonA A order d 0 cs, canonB B order d 0 cs) =
        (cs.map fun c => overlapValue (reversedSpinors spinors) conj (cycleRaw A B order d u c)).prod
  | [], _, _, _ => by
    simp only [List.flatten_nil, List.filterMap_nil, canonA, canonB, List.map_nil, List.prod_nil]
    rw [overlapValue_eq_sum_lists]
    simp [Factor.validLists, blockMarginal.validLists, productValueL, positions, kz, signOf]
  | c :: cs, hlt, hev, hv => by
    have hlen : (c.filterMap fun p => u[p]?).length = c.length :=
      length_filterMap_getElem? c fun p hp => hlt c (by simp) p hp
    have hc := hev c (by simp)
    have eA : canonA A order d 0 (c :: cs) = cycleA (k := c.length / 2)
        (fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)) ++
          shiftBlocks (c.filterMap fun p => u[p]?).length (canonA A order d 0 cs) := by
      rw [canonA, shiftBlocks_zero, canonA_shift, hlen, Nat.zero_add]
    have eB : canonB B order d 0 (c :: cs) = cycleB (k := c.length / 2)
        (fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)) ++
          shiftBlocks (c.filterMap fun p => u[p]?).length (canonB B order d 0 cs) := by
      rw [canonB, shiftBlocks_zero, canonB_shift, hlen, Nat.zero_add]
    have ew : (c :: cs).flatten.filterMap (fun p => u[p]?) =
        (c.filterMap fun p => u[p]?) ++ cs.flatten.filterMap (fun p => u[p]?) := by
      simp [List.filterMap_append]
    rw [ew, eA, eB] at hv ⊢
    have hpA : ∀ p ∈ positions (cycleA (k := c.length / 2)
        fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)), p < (c.filterMap fun p => u[p]?).length := by
      intro p hp; rw [positions_cycleA, List.mem_range] at hp; omega
    have hpB : ∀ p ∈ positions (cycleB (k := c.length / 2)
        fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0)),
          p < (c.filterMap fun p => u[p]?).length := by
      intro p hp
      have hk : 0 < c.length / 2 ∨ c.length / 2 = 0 := by omega
      rcases hk with hk | hk
      · rw [positions_cycleB _ hk, List.mem_append, List.mem_range'] at hp
        simp at hp; omega
      · simp [positions, cycleB, hk] at hp
    obtain ⟨cA1, cA2⟩ := cover_split _ hv.1 hpA
    obtain ⟨cB1, cB2⟩ := cover_split _ hv.2 hpB
    have hv1 : OverlapValid (reversedSpinors spinors) ((c.filterMap fun p => u[p]?),
        cycleA (k := c.length / 2) (fun j => cycleIdx A order 1 d (c.getD (2 * j) 0)),
        cycleB (k := c.length / 2) (fun j => cycleIdx B order 0 d (c.getD (2 * j + 1) 0))) :=
      ⟨cA1, cB1⟩
    rw [overlapValue_append _ conj hv1, List.map_cons, List.prod_cons,
      overlap_canon_prod spinors conj order d cs (fun c' h => hlt c' (List.mem_cons_of_mem _ h))
        (fun c' h => hev c' (List.mem_cons_of_mem _ h)) ⟨cA2, cB2⟩]
    rfl

end SymPlGH.Evaluation.Odd.Overlap
