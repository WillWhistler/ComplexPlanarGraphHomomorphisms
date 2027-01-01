module

public import SymPlGH.Decision.Even.Open.SeedPlane

/-!
# The faces of the seed map read in pairs

See Section 42. The shores
alternate along every face walk (`IsCycleList.shore_parity`), so every face has an even number of darts
(`IsCycleList.even_length`). A face listed by its darts reads its corners `right w` against the walk, which is a cycle
of `left⁻¹ * right` (`SeedMap.readCorners_cycle`): consecutive corners lie on the two ends of an edge. Read from a
corner of `R`, the corners come in pairs, a corner of `R` and then a corner of `L` (`SeedMap.cornerPairs_shores`), and
the pairs cover the corners once (`SeedMap.cornerPairs_flatten`).

At a seed map the colour of the dart `(v, i)` is the parity of `i` (`SeedMap.colour_parity`): the corner of `(v, i)` is
white exactly for odd `i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

/-! ### Cycle lists -/

namespace IsCycleList

variable {D : Type} {p : Equiv.Perm D} {l : List D}

/-- In a cycle list each entry is sent to the next by the permutation. -/
theorem getElem_succ (h : IsCycleList p l) (i : ℕ) (hi : i + 1 < l.length) :
    p (l[i]'(by omega)) = l[i + 1] := by
  rw [h.2.2 i (by omega)]
  simp only [Nat.mod_eq_of_lt hi]

/-- **A reversed cycle list is a cycle list of the inverse.** -/
theorem reverse (h : IsCycleList p l) : IsCycleList p⁻¹ l.reverse := by
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, fun i hi => ?_⟩
  have hn := h.length_pos
  have hi' : i < l.length := by simpa using hi
  rw [Equiv.Perm.inv_eq_iff_eq]
  have e2 : l.reverse[i] = l[l.length - 1 - i]'(by omega) := by simp [List.getElem_reverse]
  rw [e2]
  by_cases hs : i + 1 < l.length
  · have e1 : l.reverse[(i + 1) % l.reverse.length]'(Nat.mod_lt _ (by simpa using hn)) =
        l[l.length - 1 - (i + 1)]'(by omega) := by
      simp [List.getElem_reverse, Nat.mod_eq_of_lt hs]
    rw [e1, h.getElem_succ (l.length - 1 - (i + 1)) (by omega)]
    congr 1
    omega
  · have hi'' : i = l.length - 1 := by omega
    subst hi''
    have e1 : l.reverse[(l.length - 1 + 1) % l.reverse.length]'(Nat.mod_lt _ (by simpa using hn)) =
        l[l.length - 1]'(by omega) := by
      simp [List.getElem_reverse, show l.length - 1 + 1 = l.length by omega]
    rw [e1]
    have := h.2.2 (l.length - 1) (by omega)
    simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self] at this
    rw [this]
    congr 1
    omega

/-- **A cycle list moved by a bijection is a cycle list of the conjugate.** -/
theorem map_conj (h : IsCycleList p l) (f : Equiv.Perm D) : IsCycleList (f * p * f⁻¹) (l.map f) := by
  refine ⟨by simpa using h.1, (List.nodup_map_iff f.injective).mpr h.2.1, fun i hi => ?_⟩
  simp only [List.length_map] at hi ⊢
  rw [List.getElem_map, List.getElem_map, ← h.2.2 i hi]
  simp

/-- The parity of `i + 1` is the opposite of that of `i`. -/
theorem succ_parity (i : ℕ) : decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e, Nat.add_mod]

/-- **The parity along a cycle of a permutation flipping a bit.** -/
theorem shore_parity {sh : D → Bool} (hflip : ∀ x, sh (p x) = !sh x) (h : IsCycleList p l) :
    ∀ i (hi : i < l.length), sh l[i] = xor (sh (l[0]'h.length_pos)) (decide (i % 2 = 1))
  | 0, _ => by simp
  | i + 1, hi => by
      rw [← h.getElem_succ i hi, hflip, shore_parity hflip h i (by omega), succ_parity]
      cases sh (l[0]'h.length_pos) <;> cases decide (i % 2 = 1) <;> rfl

/-- **A cycle of a permutation flipping a bit has even length.** -/
theorem even_length {sh : D → Bool} (hflip : ∀ x, sh (p x) = !sh x) (h : IsCycleList p l) : Even l.length := by
  have hn := h.length_pos
  have hlast := h.2.2 (l.length - 1) (by omega)
  simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self] at hlast
  have e := congrArg sh hlast
  rw [hflip, h.shore_parity hflip (l.length - 1) (by omega)] at e
  rw [Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one (l.length - 1) with e' | e'
  · exfalso
    simp only [e', zero_ne_one, decide_false, Bool.xor_false] at e
    cases sh (l[0]'h.length_pos) <;> simp at e
  · omega

end IsCycleList

/-! ### Pairs of an alternating list -/

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

/-- **Read from a corner of `R`, alternating corners come in pairs `(R, L)`.** -/
theorem cornerPairs_shores : ∀ l : List SM.D,
    (∀ i (hi : i < l.length), SM.shore (l[i]).1 = decide (i % 2 = 0)) →
      ∀ pr ∈ SM.cornerPairs l, SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false
  | [], _ => by simp [cornerPairs]
  | [_], _ => by simp [cornerPairs]
  | a :: b :: rest, hl => by
      intro pr hpr
      simp only [cornerPairs, List.mem_cons] at hpr
      rcases hpr with rfl | hpr
      · have h0 := hl 0 (by simp)
        have h1 := hl 1 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        exact ⟨by simpa using h0, by simpa using h1⟩
      · refine cornerPairs_shores rest (fun i hi => ?_) pr hpr
        have := hl (i + 2) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        simp only [decide_eq_decide]
        omega

/-- **The pairs of a list of even length cover it.** -/
theorem cornerPairs_flatten : ∀ l : List SM.D, Even l.length →
    (SM.cornerPairs l).flatMap (fun pr => [pr.1, pr.2]) = l
  | [], _ => by simp [cornerPairs]
  | [_], he => by simp at he
  | a :: b :: rest, he => by
      simp only [cornerPairs, List.flatMap_cons, List.cons_append, List.nil_append]
      rw [cornerPairs_flatten rest (by simpa [Nat.even_add_one] using he)]

/-! ### The rotation and the colours at a seed map -/

/-- The left map sends the dart `i + 1` of a vertex to the dart `i`. -/
theorem left_succ (v : V) (i : ℕ) (h : i + 1 < 2 * SM.half v) :
    SM.S.left ⟨v, ⟨i + 1, h⟩⟩ = ⟨v, ⟨i, by omega⟩⟩ := by
  show (⟨v, (finRotate (2 * SM.half v)).symm ⟨i + 1, h⟩⟩ : SM.D) = _
  congr
  ext
  have : NeZero (2 * SM.half v) := ⟨by omega⟩
  rw [coe_finRotate_symm_of_ne_zero (by simp [Fin.ext_iff])]
  simp

/-- The left neighbour of a dart has the opposite colour. -/
theorem colour_left (d : SM.D) : SM.colour (SM.S.left d) = !SM.colour d := by
  have h := SM.colour_face (SM.right d)
  rw [Equiv.Perm.mul_apply, SM.right_invol d, SM.colour_right] at h
  exact h

/-- **The colour of a dart is the parity of its number** (the root corner black). -/
theorem colour_parity (hrb : ∀ v, SM.colour (SM.S.left (SM.root v)) = true) (v : V) :
    ∀ i (h : i < 2 * SM.half v), SM.colour ⟨v, ⟨i, h⟩⟩ = decide (i % 2 = 1)
  | 0, h => by
      have e := SM.colour_left (SM.root v)
      rw [hrb v] at e
      have e' : SM.colour (SM.root v) = false := by
        cases hc : SM.colour (SM.root v)
        · rfl
        · rw [hc] at e; exact absurd e (by decide)
      exact e'
  | i + 1, h => by
      have e := SM.colour_left ⟨v, ⟨i + 1, h⟩⟩
      rw [SM.left_succ v i h, colour_parity hrb v i (by omega)] at e
      rw [IsCycleList.succ_parity, e, Bool.not_not]

/-! ### The corners read by a face -/

/-- **The permutation of consecutive corners read by a face**: from the corner `right w` to the corner `right w'`, `w'`
the dart before `w` in the walk. -/
def psi : Equiv.Perm SM.D := SM.right * (facePerm SM.S)⁻¹ * SM.right⁻¹

/-- The corners read from a face cycle form a cycle of `ψ`. -/
theorem readCorners_cycle {L : List SM.D} (h : IsCycleList (facePerm SM.S) L) :
    IsCycleList SM.psi (SM.readCorners L) :=
  ((h.rotate _).reverse).map_conj SM.right

/-- The pairing of darts is its own inverse. -/
theorem right_inv_apply (d : SM.D) : SM.right⁻¹ d = SM.right d := by
  rw [Equiv.Perm.inv_eq_iff_eq, SM.right_invol]

/-- The face permutation changes the shore of the vertex of a dart. -/
theorem shore_facePerm (d : SM.D) : SM.shore ((facePerm SM.S) d).1 = !SM.shore d.1 :=
  SM.shore_right d

/-- The inverse face permutation changes the shore of the vertex of a dart. -/
theorem shore_facePerm_inv (d : SM.D) : SM.shore ((facePerm SM.S)⁻¹ d).1 = !SM.shore d.1 := by
  have := SM.shore_facePerm ((facePerm SM.S)⁻¹ d)
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this ⊢
  rw [this, Bool.not_not]

/-- `ψ` moves a dart to the opposite shore. -/
theorem shore_psi (d : SM.D) : SM.shore (SM.psi d).1 = !SM.shore d.1 := by
  simp only [psi, Equiv.Perm.mul_apply, SM.shore_right, SM.shore_facePerm_inv, SM.right_inv_apply, Bool.not_not]

/-- The vertex of `ψ d` is the vertex of the right neighbour of `d`. -/
theorem psi_fst (d : SM.D) : (SM.psi d).1 = (SM.right d).1 := by
  simp only [psi, Equiv.Perm.mul_apply, facePerm, mul_inv_rev, SM.right_inv_apply]
  show (SM.right (SM.right⁻¹ (SM.S.left⁻¹ (SM.right d)))).1 = _
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rfl

/-- **The corners of a face read from a corner of `R` alternate**, `R` at the even places. -/
theorem shores_of_head {cs : List SM.D} (h : IsCycleList SM.psi cs) (h0 : SM.shore ((cs[0]'h.length_pos).1) = true) :
    ∀ i (hi : i < cs.length), SM.shore (cs[i]).1 = decide (i % 2 = 0) := by
  intro i hi
  have := h.shore_parity (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi i hi
  rw [this, h0]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e]

/-- **An inner white face listed from a dart of `L` reads first a corner of `R`.** -/
theorem readCorners_head {ds : List SM.D} (h : IsCycleList (facePerm SM.S) ds) (w : SM.D) (ws : List SM.D)
    (hds : ds = w :: ws) (hw : SM.shore w.1 = false) :
    SM.shore (((SM.readCorners ds)[0]'(SM.readCorners_cycle h).length_pos).1) = true := by
  have hk := h.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_facePerm
  have hpos := h.length_pos
  have hk2 : 2 ≤ ds.length := by
    obtain ⟨r, hr⟩ := hk
    omega
  have e : (SM.readCorners ds)[0]'(SM.readCorners_cycle h).length_pos =
      SM.right (ds[ds.length - 2]'(by omega)) := by
    have hidx : (ds.length - 1 + (ds.length - 1)) % ds.length = ds.length - 2 := by
      rw [show ds.length - 1 + (ds.length - 1) = (ds.length - 2) + ds.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [readCorners, List.getElem_map, List.getElem_reverse, List.length_rotate, List.getElem_rotate]
    congr 2
  rw [e, SM.shore_right]
  have := h.shore_parity (sh := fun y : SM.D => SM.shore y.1) SM.shore_facePerm (ds.length - 2) (by omega)
  rw [this]
  have h0 : SM.shore (ds[0]'hpos).1 = false := by subst hds; simpa using hw
  rw [h0]
  obtain ⟨r, hr⟩ := hk
  have : (ds.length - 2) % 2 = 0 := by omega
  simp [this]

/-- **The outer region read from the first mark reads first a corner of `R`.** -/
theorem outerCorners_head (h : IsCycleList (facePerm SM.S) SM.outer)
    (htop : SM.topCorner SM.port₁ ∈ SM.readCorners SM.outer) (hp : SM.shore SM.port₁ = false) :
    SM.shore ((SM.outerCorners[0]'(((SM.readCorners_cycle h).rotate _).length_pos)).1) = true := by
  have hc := SM.readCorners_cycle h
  have hidx := List.idxOf_lt_length_of_mem htop
  have e : SM.outerCorners[0]'(((SM.readCorners_cycle h).rotate _).length_pos) =
      SM.psi ((SM.readCorners SM.outer)[(SM.readCorners SM.outer).idxOf (SM.topCorner SM.port₁)]) := by
    rw [hc.2.2 _ hidx]
    simp [outerCorners, List.getElem_rotate]
  rw [e, SM.shore_psi, List.getElem_idxOf]
  simp [topCorner, hp]

/-- The pairs of a list lie in it. -/
theorem mem_cornerPairs : ∀ {l : List SM.D} {pr : SM.D × SM.D}, pr ∈ SM.cornerPairs l → pr.1 ∈ l ∧ pr.2 ∈ l
  | [], _, h => by simp [cornerPairs] at h
  | [_], _, h => by simp [cornerPairs] at h
  | a :: b :: rest, pr, h => by
      simp only [cornerPairs, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · obtain ⟨h1, h2⟩ := mem_cornerPairs h
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

/-- In the pairs of a path of a permutation, the second corner is the image of the first. -/
theorem cornerPairs_path {p : Equiv.Perm SM.D} : ∀ {l : List SM.D},
    (∀ i (hi : i + 1 < l.length), l[i + 1] = p (l[i]'(by omega))) → ∀ pr ∈ SM.cornerPairs l, pr.2 = p pr.1
  | [], _, _, h => by simp [cornerPairs] at h
  | [_], _, _, h => by simp [cornerPairs] at h
  | a :: b :: rest, hc, pr, h => by
      simp only [cornerPairs, List.mem_cons] at h
      rcases h with rfl | h
      · simpa using hc 0 (by simp)
      · refine cornerPairs_path (fun i hi => ?_) pr h
        have := hc (i + 2) (by simp; omega)
        simpa using this

/-- In a cycle list the next entry is the image under the permutation. -/
theorem path_of_cycle {p : Equiv.Perm SM.D} {l : List SM.D} (h : IsCycleList p l) :
    ∀ i (hi : i + 1 < l.length), l[i + 1] = p (l[i]'(by omega)) :=
  fun i hi => (h.getElem_succ i hi).symm

/-! ### All the pairs of the seed -/

/-- **The white corners of the seed map**: the darts `(v, 2i + 1)`. -/
def whiteCorners : List SM.D := (Finset.univ.toList : List V).flatMap fun v =>
  (List.finRange (SM.half v)).map fun i => (⟨v, ⟨2 * i.val + 1, by omega⟩⟩ : SM.D)

/-- **All the pairs of the seed**: those of the inner white faces and of the outer region. -/
def allPairs : List (SM.D × SM.D) :=
  SM.whites.flatMap (fun ds => SM.cornerPairs (SM.readCorners ds)) ++ SM.cornerPairs SM.outerCorners

/-- The corners read from a list of darts are a permutation of their pairs. -/
theorem readCorners_perm (ds : List SM.D) : (SM.readCorners ds).Perm (ds.map SM.right) :=
  (((List.reverse_perm _).trans (List.rotate_perm _ _))).map _

/-- The outer corners are a permutation of the pairs of the outer darts. -/
theorem outerCorners_perm : SM.outerCorners.Perm (SM.outer.map SM.right) :=
  (List.rotate_perm _ _).trans (SM.readCorners_perm _)

/-- Every corner read from a list is the right neighbour of a member. -/
theorem mem_readCorners {ds : List SM.D} {y : SM.D} (h : y ∈ SM.readCorners ds) : SM.right y ∈ ds := by
  obtain ⟨w, hw, rfl⟩ := (SM.mem_readCorners_iff ds y).1 h
  rwa [SM.right_invol]

variable {SM}

/-- The corners read by a white face are white corners. -/
theorem odd_of_white (hrb : ∀ v, SM.colour (SM.S.left (SM.root v)) = true) {y : SM.D}
    (hw : SM.colour (SM.right y) = false) : y.2.val % 2 = 1 := by
  have h := SM.colour_parity hrb y.1 y.2.val y.2.isLt
  rw [SM.colour_right] at hw
  have hy : SM.colour y = true := by simpa using hw
  rw [show (⟨y.1, ⟨y.2.val, y.2.isLt⟩⟩ : SM.D) = y from rfl, hy] at h
  simpa using h.symm

/-- When roots have black left neighbours, the pair of every odd dart is white. -/
theorem colour_odd (hrb : ∀ v, SM.colour (SM.S.left (SM.root v)) = true) {y : SM.D} (hy : y.2.val % 2 = 1) :
    SM.colour (SM.right y) = false := by
  have h := SM.colour_parity hrb y.1 y.2.val y.2.isLt
  rw [show (⟨y.1, ⟨y.2.val, y.2.isLt⟩⟩ : SM.D) = y from rfl] at h
  rw [SM.colour_right, h]
  simp [hy]

variable (SM)

/-- In a good seed map, the left neighbour of every root is black. -/
theorem rootBlack_of_good (hG : SM.Good) : ∀ v, SM.colour (SM.S.left (SM.root v)) = true := by
  intro v
  exact hG.records.rootBlack (SM.root v, SM.rest v) (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr
    (Finset.mem_univ v), rfl⟩)

/-- **The pairs of the seed**: a corner of `R` and then a corner of `L`, both white corners, the second the corner
after the first. -/
theorem allPairs_shape (hG : SM.Good) : ∀ pr ∈ SM.allPairs, pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧
    SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false ∧ pr.2 = SM.psi pr.1 := by
  have hrb := SM.rootBlack_of_good hG
  have key : ∀ (cs : List SM.D) (hc : IsCycleList SM.psi cs), SM.shore ((cs[0]'hc.length_pos).1) = true →
      (∀ y ∈ cs, SM.colour (SM.right y) = false) → ∀ pr ∈ SM.cornerPairs cs,
        pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧ SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false ∧
          pr.2 = SM.psi pr.1 := by
    intro cs hc h0 hw pr hpr
    obtain ⟨h1, h2⟩ := SM.mem_cornerPairs hpr
    obtain ⟨hs1, hs2⟩ := SM.cornerPairs_shores cs (SM.shores_of_head hc h0) pr hpr
    exact ⟨odd_of_white hrb (hw _ h1), odd_of_white hrb (hw _ h2), hs1, hs2,
      SM.cornerPairs_path (SM.path_of_cycle hc) pr hpr⟩
  intro pr hpr
  simp only [allPairs, List.mem_append, List.mem_flatMap] at hpr
  rcases hpr with ⟨ds, hds, hpr⟩ | hpr
  · obtain ⟨hcyc, hwhite⟩ := hG.records.whiteCycle ds hds
    obtain ⟨w, ws, hdw, hw⟩ := hG.whiteStart ds hds
    exact key _ (SM.readCorners_cycle hcyc) (SM.readCorners_head hcyc w ws hdw hw)
      (fun y hy => hwhite _ (SM.mem_readCorners hy)) pr hpr
  · obtain ⟨hcyc, hwhite⟩ := hG.records.outerCycle SM.outer (List.mem_singleton_self _)
    exact key _ ((SM.readCorners_cycle hcyc).rotate _) (SM.outerCorners_head hcyc hG.top₁ hG.port₁_L)
      (fun y hy => hwhite _ (SM.mem_readCorners (List.mem_rotate.mp hy))) pr hpr

/-- A dart is a white corner exactly when its index is odd. -/
theorem mem_whiteCorners {y : SM.D} : y ∈ SM.whiteCorners ↔ y.2.val % 2 = 1 := by
  constructor
  · intro h
    simp only [whiteCorners, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨v, -, i, rfl⟩ := h
    simp
  · intro h
    obtain ⟨v, j⟩ := y
    simp only [whiteCorners, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ⟨j.val / 2, by have := j.isLt; omega⟩, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp only at h ⊢
    omega

/-- The white corners are distinct. -/
theorem whiteCorners_nodup : SM.whiteCorners.Nodup := by
  unfold whiteCorners
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map fun i i' e => ?_, ?_⟩
  · simp only [Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at e
    exact Fin.ext (by omega)
  · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ v' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro y hy hy'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i', -, e⟩ := List.mem_map.mp hy'
    exact hne (congrArg Sigma.fst e).symm

/-- When the entries of a list of pairs are distinct, so are the first components. -/
theorem nodup_fst_of_flatMap : ∀ {ps : List (SM.D × SM.D)}, (ps.flatMap fun pr => [pr.1, pr.2]).Nodup →
    (ps.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | pr :: rest, h => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        not_or] at h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1.2 ?_, nodup_fst_of_flatMap h.2.2⟩
      obtain ⟨pr', hpr', e⟩ := List.mem_map.mp hm
      exact List.mem_flatMap.mpr ⟨pr', hpr', by simp [e]⟩

/-- **The pairs of the seed cover the white corners once.** -/
theorem allPairs_corners (hG : SM.Good) : (SM.allPairs.flatMap fun pr => [pr.1, pr.2]).Perm SM.whiteCorners := by
  have hrb := SM.rootBlack_of_good hG
  -- the pairs of every face cover its corners
  have hflat : (SM.allPairs.flatMap fun pr => [pr.1, pr.2]) =
      SM.whites.flatMap SM.readCorners ++ SM.outerCorners := by
    simp only [allPairs, List.flatMap_append, List.flatMap_assoc]
    congr 1
    · refine List.flatMap_congr fun ds hds => ?_
      have hc := SM.readCorners_cycle (hG.records.whiteCycle ds hds).1
      exact SM.cornerPairs_flatten _ (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi)
    · have hc := (SM.readCorners_cycle (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1).rotate
        ((SM.readCorners SM.outer).idxOf (SM.topCorner SM.port₁) + 1)
      exact SM.cornerPairs_flatten _ (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi)
  rw [hflat]
  have hperm : (SM.whites.flatMap SM.readCorners ++ SM.outerCorners).Perm
      ((SM.whites ++ [SM.outer]).flatten.map SM.right) := by
    have e : (SM.whites ++ [SM.outer]).flatten.map SM.right =
        SM.whites.flatMap (fun ds => ds.map SM.right) ++ SM.outer.map SM.right := by
      simp [List.flatten_append, List.map_flatten, List.flatMap_def]
    rw [e]
    exact (List.Perm.flatMap_left _ fun ds _ => SM.readCorners_perm ds).append SM.outerCorners_perm
  refine hperm.trans ?_
  have hnd₁ : ((SM.whites ++ [SM.outer]).flatten.map SM.right).Nodup := by
    refine (List.Nodup.map SM.right.injective ?_)
    have := hG.records.faceNodup
    rw [List.append_assoc, List.flatten_append] at this
    exact (List.nodup_append.mp this).2.1
  refine (List.perm_ext_iff_of_nodup hnd₁ SM.whiteCorners_nodup).mpr fun y => ?_
  rw [SM.mem_whiteCorners]
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    apply odd_of_white hrb
    rw [SM.right_invol]
    obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
    rcases List.mem_append.mp hL with hL | hL
    · exact (hG.records.whiteCycle L hL).2 w hwL
    · exact (hG.records.outerCycle L hL).2 w hwL
  · intro hy
    have hw := colour_odd hrb hy
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp (hG.records.face_cover (SM.right y))
    refine List.mem_map.mpr ⟨SM.right y, List.mem_flatten.mpr ⟨L, ?_, hyL⟩, SM.right_invol y⟩
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · have : SM.colour (SM.right y) = true := (hG.records.blackCycle L hL).2 _ hyL
        rw [hw] at this
        exact absurd this (by decide)
      · exact List.mem_append_left _ hL
    · exact List.mem_append_right _ hL

/-- In a good seed map, the entries of all listed pairs are distinct. -/
theorem allPairs_nodup (hG : SM.Good) : (SM.allPairs.flatMap fun pr => [pr.1, pr.2]).Nodup :=
  (SM.allPairs_corners hG).nodup_iff.mpr SM.whiteCorners_nodup

/-- **The first corners of the pairs are the black darts of `R`**: every `R → L` edge is read by one pair. -/
theorem allPairs_fst (hG : SM.Good) :
    (SM.allPairs.map Prod.fst).Perm (SM.blacks.flatten.filter fun d => SM.shore d.1) := by
  have hrb := SM.rootBlack_of_good hG
  have hnd₁ := SM.nodup_fst_of_flatMap (SM.allPairs_nodup hG)
  have hnd₂ : (SM.blacks.flatten.filter fun d => SM.shore d.1).Nodup := by
    refine List.Nodup.filter _ ?_
    have := hG.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun y => ?_
  simp only [List.mem_filter]
  constructor
  · intro hy
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, -, hR, -, -⟩ := SM.allPairs_shape hG pr hpr
    refine ⟨?_, by simpa using hR⟩
    have hc : SM.colour pr.1 = true := by
      have := colour_odd hrb h1
      rw [SM.colour_right] at this
      simpa using this
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp (hG.records.face_cover pr.1)
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · exact List.mem_flatten.mpr ⟨L, hL, hyL⟩
      · have : SM.colour pr.1 = false := (hG.records.whiteCycle L hL).2 _ hyL
        rw [hc] at this; exact absurd this (by decide)
    · have : SM.colour pr.1 = false := (hG.records.outerCycle L hL).2 _ hyL
      rw [hc] at this; exact absurd this (by decide)
  · rintro ⟨hy, hR⟩
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp hy
    have hc : SM.colour y = true := (hG.records.blackCycle L hL).2 _ hyL
    have hodd : y.2.val % 2 = 1 := by
      have h := SM.colour_parity hrb y.1 y.2.val y.2.isLt
      rw [show (⟨y.1, ⟨y.2.val, y.2.isLt⟩⟩ : SM.D) = y from rfl, hc] at h
      simpa using h.symm
    have hm := (SM.allPairs_corners hG).symm.subset (SM.mem_whiteCorners.mpr hodd)
    obtain ⟨pr, hpr, hy'⟩ := List.mem_flatMap.mp hm
    obtain ⟨-, -, -, hL', -⟩ := SM.allPairs_shape hG pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl
    · exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
    · rw [hR] at hL'
      exact absurd hL' (by decide)

end SeedMap

end SymPlGH.Decision.Even.Open
