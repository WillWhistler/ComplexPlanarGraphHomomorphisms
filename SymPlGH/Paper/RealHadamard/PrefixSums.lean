module

public import SymPlGH.Paper.RealHadamard.PairingCore

/-!
# Prefix sums in reverse elimination order

Fix a real Hadamard matrix `H` of order `q` and a proper shore assignment. The free `H` sum
`∑_a ∏_e H(a_left, a_right)` over a bipartite multigraph is computed by the Euler reduction of
the twinned double (Section 8). Here the reduction is read as a sequence of
menus of original variables: a degree-two elimination at `z` with neighbours `u`, `v` keeps
`u` as the representative of the merged cluster and removes the two variables `z` and `v`
(a menu of `q²` choices); an isolated vertex is a menu of one variable; deleting a parallel
pair removes no variable.

The vertices left after an initial segment of the reduction are original vertices, through
the embedding `ι` of the segment. Read the menus in reverse elimination order. At a menu
boundary the unread variables are exactly those removed by the initial segment, and the
conditional sum over them, for arbitrary values of the read variables, is `q^(r+c)` times the
product on the current graph with all its variables specified (Section 49).
The values read need not pass any neighbour test of their own menus. Within a partially read
menu the prefix sum is a sum of at most `q²` such products.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-- `EulerSegment G' G ι r c`: an initial segment of the Euler reduction from `G` reaching the
current graph `G'`, with `r` degree-two eliminations and `c` isolated vertices summed. The map
`ι` sends each vertex of `G'` to the original vertex of `G` that represents it. The rules are
those of `EulerReduction`. -/
inductive EulerSegment {V' E' : Type} (G' : MultiGraph V' E') :
    {V E : Type} → MultiGraph V E → (V' → V) → ℕ → ℕ → Prop
  | refl : EulerSegment G' G' id 0 0
  | parallel {V E : Type} (G : MultiGraph V E) (e f : E) (hef : e ≠ f)
      (hsame : Joins G f (G.src e) (G.dst e)) {ι : V' → V} {r c : ℕ} :
      EulerSegment G' (deleteTwo G e f) ι r c → EulerSegment G' G ι r c
  | isolated {V E : Type} (G : MultiGraph V E) (z : V)
      (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) {ι : V' → {x : V // x ≠ z}} {r c : ℕ} :
      EulerSegment G' (deleteVertex G z hz) ι r c →
        EulerSegment G' G (fun x => (ι x).1) r (c + 1)
  | degreeTwo {V E : Type} (G : MultiGraph V E) (z u v : V) (e₁ e₂ : E)
      (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
      (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
      (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v)
      {ι : V' → {x : V // x ≠ z ∧ x ≠ v}} {r c : ℕ} :
      EulerSegment G' (mergeAt G hinc hu huv) ι r c →
        EulerSegment G' G (fun x => (ι x).1) (r + 1) c

section Runs

/-- A run of the Euler reduction is a segment ending at a graph without vertices. -/
theorem EulerReduction.exists_segment {V E : Type} {G : MultiGraph V E} {r c : ℕ}
    (h : EulerReduction G r c) :
    ∃ (V' E' : Type) (G' : MultiGraph V' E') (ι : V' → V),
      IsEmpty V' ∧ EulerSegment G' G ι r c := by
  induction h with
  | empty G hV => exact ⟨_, _, G, id, hV, .refl⟩
  | parallel G e f hef hsame _ ih =>
    obtain ⟨V', E', G', ι, hV', hs⟩ := ih
    exact ⟨V', E', G', ι, hV', .parallel G e f hef hsame hs⟩
  | isolated G z hz _ ih =>
    obtain ⟨V', E', G', ι, hV', hs⟩ := ih
    exact ⟨V', E', G', _, hV', .isolated G z hz hs⟩
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    obtain ⟨V', E', G', ι, hV', hs⟩ := ih
    exact ⟨V', E', G', _, hV', .degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv hs⟩

/-- A segment followed by a run of the reduction on the current graph is a run. -/
theorem EulerSegment.append {V' E' : Type} {G' : MultiGraph V' E'} {V E : Type}
    {G : MultiGraph V E} {ι : V' → V} {r c : ℕ} (h : EulerSegment G' G ι r c)
    {r' c' : ℕ} (h' : EulerReduction G' r' c') : EulerReduction G (r + r') (c + c') := by
  induction h with
  | refl => simpa using h'
  | parallel G e f hef hsame _ ih => exact .parallel G e f hef hsame ih
  | isolated G z hz _ ih =>
    rw [add_right_comm]
    exact .isolated G z hz ih
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    rw [add_right_comm]
    exact .degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv ih

/-- The representatives of the current vertices are distinct original vertices. -/
theorem EulerSegment.injective {V' E' : Type} {G' : MultiGraph V' E'} {V E : Type}
    {G : MultiGraph V E} {ι : V' → V} {r c : ℕ} (h : EulerSegment G' G ι r c) :
    Function.Injective ι := by
  induction h with
  | refl => exact Function.injective_id
  | parallel _ _ _ _ _ _ ih => exact ih
  | isolated _ _ _ _ ih => exact Subtype.val_injective.comp ih
  | degreeTwo _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact Subtype.val_injective.comp ih

/-- Menu accounting: each degree-two elimination removes two original variables and each
isolated vertex one, so `|V| = |V'| + 2r + c`. -/
theorem EulerSegment.card_eq {V' E' : Type} {G' : MultiGraph V' E'} {V E : Type}
    {G : MultiGraph V E} {ι : V' → V} {r c : ℕ} (h : EulerSegment G' G ι r c) :
    ∀ [Fintype V] [Fintype V'], Fintype.card V = Fintype.card V' + 2 * r + c := by
  induction h with
  | refl =>
    intro _ _
    simp only [mul_zero, add_zero]
    convert rfl
  | parallel _ _ _ _ _ _ ih => intro _ _; exact ih
  | isolated G z hz _ ih =>
    intro _ _
    classical
    rw [← card_ne_add_one z, ih]
    ring
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    intro _ _
    classical
    rw [← card_ne_and_ne_add_two hv.symm, ih]
    ring

end Runs

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

section Steps

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- A sum over the colourings extending fixed values off `z` is a sum over the colour of `z`. -/
theorem sum_filter_restrict_one {M : Type} [AddCommMonoid M] (z : V)
    (b : {x : V // x ≠ z} → Fin q) (F : (V → Fin q) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => (fun x : {x : V // x ≠ z} => a x.1) = b),
        F a = ∑ d, F ((splitOne z).symm (b, d)) := by
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (splitOne z) _
    (fun p => if p.1 = b then F ((splitOne z).symm p) else 0)
    (fun a => by simp only [Equiv.symm_apply_apply]; rfl)).trans ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
  simp

/-- A sum over the colourings extending fixed values off `z`, `v` is a sum over the colours of
`v` and `z`. -/
theorem sum_filter_restrict_two {M : Type} [AddCommMonoid M] (z v : V) (hvz : v ≠ z)
    (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q) (F : (V → Fin q) → M) :
    ∑ a ∈ Finset.univ.filter
        (fun a : V → Fin q => (fun x : {x : V // x ≠ z ∧ x ≠ v} => a x.1) = b),
        F a = ∑ d, ∑ c, F ((splitTwo z v hvz).symm (b, d, c)) := by
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (splitTwo z v hvz) _
    (fun p => if p.1 = b then F ((splitTwo z v hvz).symm p) else 0)
    (fun a => by simp only [Equiv.symm_apply_apply]; rfl)).trans ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
  simp

/-- Summing a sum through an intermediate map: the colourings `a` with `P (k (g a))` are
grouped by `g a`. -/
theorem sum_filter_comp {α β γ M : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (g : α → β) (k : β → γ) (P : γ → Prop) [DecidablePred P]
    (F : α → M) :
    ∑ a ∈ Finset.univ.filter (fun a => P (k (g a))), F a =
      ∑ b ∈ Finset.univ.filter (fun b => P (k b)),
        ∑ a ∈ Finset.univ.filter (fun a => g a = b), F a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun a => P (k (g a))))
    (t := Finset.univ.filter (fun b => P (k b))) (g := g) (by simp)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hb, h⟩⟩

variable [Fintype E]

omit [Fintype V] [DecidableEq V] in
/-- Deleting a parallel pair leaves the product unchanged at every colouring. -/
theorem prod_deleteTwo (hH : IsRealHadamard H) [DecidableEq E] {G : MultiGraph V E}
    {side : V → Bool} (hside : G.ProperSide side) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) (a : V → Fin q) :
    ∏ x, sidedFactor H side a (G.src x) (G.dst x) =
      ∏ x, sidedFactor H side a ((deleteTwo G e f).src x) ((deleteTwo G e f).dst x) :=
  sidedWeight_parallel hH hside hef hsame a

/-- The conditional sum over an isolated vertex, for any colouring of the other vertices,
is `q` times the product on the graph without it. -/
theorem sum_isolated_fixed {G : MultiGraph V E} (side : V → Bool) {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) (b : {x : V // x ≠ z} → Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => (fun x : {x : V // x ≠ z} => a x.1) = b),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      q * ∏ e, sidedFactor H (fun x : {x : V // x ≠ z} => side x.1) b
        ((deleteVertex G z hz).src e) ((deleteVertex G z hz).dst e) := by
  rw [sum_filter_restrict_one]
  have hpt : ∀ d : Fin q,
      ∏ e, sidedFactor H side ((splitOne z).symm (b, d)) (G.src e) (G.dst e) =
        ∏ e, sidedFactor H (fun x : {x : V // x ≠ z} => side x.1) b
          ((deleteVertex G z hz).src e) ((deleteVertex G z hz).dst e) := by
    intro d
    refine Finset.prod_congr rfl fun e _ => sidedFactor_congr rfl ?_ ?_
    · simp [splitOne, deleteVertex, (hz e).1]
    · simp [splitOne, deleteVertex, (hz e).2]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Fintype V] in
/-- Summing the colour of a free vertex `z` of degree two, with neighbours `u ≠ v`, at fixed
colours `b` off `z`, `v` and `d` at `v`: by orthogonality the result is `q` times the product on
the merged graph if `d` is the colour of `u`, and zero otherwise. -/
theorem sum_splitTwo_prod (hH : IsRealHadamard H) [DecidableEq E] {G : MultiGraph V E}
    {side : V → Bool} (hside : G.ProperSide side) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q) (d : Fin q) :
    ∑ c, ∏ e, sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) (G.src e) (G.dst e) =
      if b ⟨u, hu, huv⟩ = d then
        q * ∏ e, sidedFactor H (fun x : {x : V // x ≠ z ∧ x ≠ v} => side x.1) b
          ((mergeAt G hinc hu huv).src e) ((mergeAt G hinc hu huv).dst e)
      else 0 := by
  have he := edges_ne_of_joins h₁ h₂ hu hv huv
  have hmerge := side_mergeVertex (side_eq_of_joins hside h₁ h₂) hu huv
  set bu : Fin q := b ⟨u, hu, huv⟩ with hbu
  have hsplit : ∀ c, ∏ e, sidedFactor H side ((splitTwo z v hv).symm (b, d, c))
      (G.src e) (G.dst e) =
      sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z u *
        sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z v *
        ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
          ((splitTwo z v hv).symm (b, d, bu)) (G.src x.1) (G.dst x.1) := by
    intro c
    rw [prod_eq_mul_mul_prod_ne he, sidedFactor_of_joins hside _ h₁,
      sidedFactor_of_joins hside _ h₂]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hs := src_ne_of_mergeAt hinc x
    have hd := dst_ne_of_mergeAt hinc x
    exact sidedFactor_congr rfl (by simp [splitTwo, hs]) (by simp [splitTwo, hd])
  have hpair : ∑ c, sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z u *
      sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z v =
      if bu = d then (q : ℤ) else 0 := by
    have := sum_pair_factor hH (side := side) (z := z) (u := u) (v := v)
      (fun c => (splitTwo z v hv).symm (b, d, c))
      (fun c => by simp [splitTwo]) (fun c c' => by simp [splitTwo, hu, huv])
      (fun c c' => by simp [splitTwo, hv]) bu
    rw [this]
    simp [splitTwo, hu, huv, hv, hbu]
  simp_rw [hsplit]
  rw [← Finset.sum_mul, hpair]
  split_ifs with hd
  · subst hd
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hs := src_ne_of_mergeAt hinc x
    have hd := dst_ne_of_mergeAt hinc x
    have hval : ∀ (y : V) (hy : y ≠ z),
        (splitTwo z v hv).symm (b, bu, bu) y = b (mergeVertex hu huv y hy) := by
      intro y hy
      unfold mergeVertex
      by_cases h : y = v
      · subst h; simp [splitTwo, hy, hbu]
      · simp [splitTwo, hy, h]
    exact sidedFactor_congr (hmerge _ hs).symm (hval _ hs) (hval _ hd)
  · exact zero_mul _

/-- The conditional sum over the menu `z`, `v` of a degree-two elimination, for any colouring
of the remaining vertices, is `q` times the product on the merged graph: summing `z` gives
`q [a_u = a_v]` by orthogonality, and summing `v` then sets its colour to that of `u`. -/
theorem sum_degreeTwo_fixed (hH : IsRealHadamard H) [DecidableEq E] {G : MultiGraph V E}
    {side : V → Bool} (hside : G.ProperSide side) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q) :
    ∑ a ∈ Finset.univ.filter
        (fun a : V → Fin q => (fun x : {x : V // x ≠ z ∧ x ≠ v} => a x.1) = b),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      q * ∏ e, sidedFactor H (fun x : {x : V // x ≠ z ∧ x ≠ v} => side x.1) b
        ((mergeAt G hinc hu huv).src e) ((mergeAt G hinc hu huv).dst e) := by
  rw [sum_filter_restrict_two z v hv]
  simp_rw [sum_splitTwo_prod hH hside h₁ h₂ hinc hu hv huv b]
  rw [Finset.sum_ite_eq]
  simp

end Steps

section Segments

variable {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] {G' : MultiGraph V' E'}

/-- **Prefix sums at a menu boundary.** For an initial segment of the reduction reaching `G'`,
and any condition `P` on the values of the read variables (the representatives of the current
vertices), the sum over all colourings whose read values satisfy `P` is `q^(r+c)` times the
sum over the colourings of `G'` satisfying `P` of the product on `G'`. The unread variables,
those removed by the segment, are summed out exactly. -/
theorem EulerSegment.sum_filter (hH : IsRealHadamard H) {V E : Type} {G : MultiGraph V E}
    {ι : V' → V} {r c : ℕ} (h : EulerSegment G' G ι r c)
    (P : (V' → Fin q) → Prop) [DecidablePred P] :
    ∀ [Fintype V] [DecidableEq V] [Fintype E] (side : V → Bool), G.ProperSide side →
      ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => P fun x => a (ι x)),
          ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
        (q : ℤ) ^ (r + c) * ∑ b ∈ Finset.univ.filter P,
          ∏ e, sidedFactor H (fun x => side (ι x)) b (G'.src e) (G'.dst e) := by
  induction h with
  | refl =>
    intro _ _ _ side _
    rw [pow_zero, one_mul]
    convert rfl
    all_goals rfl
  | parallel G e f hef hsame _ ih =>
    intro _ _ _ side hside
    classical
    rw [← ih side fun x => hside x.1]
    exact Finset.sum_congr rfl fun a _ => prod_deleteTwo hH hside hef hsame a
  | @isolated V E G z hz ι r c _ ih =>
    intro _ _ _ side hside
    classical
    have hc := sum_filter_comp (fun a : V → Fin q => fun x : {x : V // x ≠ z} => a x.1)
      (fun a₁ x => a₁ (ι x)) P (fun a => ∏ e, sidedFactor H side a (G.src e) (G.dst e))
    refine hc.trans ?_
    simp_rw [sum_isolated_fixed side hz, ← Finset.mul_sum]
    rw [ih (fun x => side x.1) fun e => hside e, ← mul_assoc, ← pow_succ', add_assoc]
  | @degreeTwo V E G z u v e₁ e₂ h₁ h₂ hinc hu hv huv ι r c _ ih =>
    intro _ _ _ side hside
    classical
    have hc := sum_filter_comp
      (fun a : V → Fin q => fun x : {x : V // x ≠ z ∧ x ≠ v} => a x.1)
      (fun a₁ x => a₁ (ι x)) P (fun a => ∏ e, sidedFactor H side a (G.src e) (G.dst e))
    refine hc.trans ?_
    simp_rw [sum_degreeTwo_fixed hH hside h₁ h₂ hinc hu hv huv, ← Finset.mul_sum]
    rw [ih (fun x => side x.1) (properSide_mergeAt hside h₁ h₂ hinc hu huv), ← mul_assoc,
        ← pow_succ',
      add_right_comm]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E}

/-- **The conditional sum at a menu boundary.** Fix arbitrary values `b` of the read
variables, the representatives of the vertices of the current graph `G'`. The sum over the
unread variables is `q^(r+c)` times the product on `G'` with all its variables specified.
The values `b` are arbitrary: they need not pass the neighbour tests of their own menus. -/
theorem EulerSegment.sum_extending (hH : IsRealHadamard H) {ι : V' → V} {r c : ℕ}
    (h : EulerSegment G' G ι r c) {side : V → Bool} (hside : G.ProperSide side)
    (b : V' → Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => (fun x => a (ι x)) = b),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      (q : ℤ) ^ (r + c) * ∏ e, sidedFactor H (fun x => side (ι x)) b (G'.src e) (G'.dst e) := by
  have hs := h.sum_filter hH (· = b) side hside
  rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ b), Finset.sum_singleton] at hs
  exact hs

/-- The colourings of `V'` with prescribed values on the read part `R` correspond to the
colourings of the unread part. -/
def extendingEquiv (R : V' → Prop) [DecidablePred R] (β : {x : V' // R x} → Fin q) :
    {b : V' → Fin q // ∀ x (hx : R x), b x = β ⟨x, hx⟩} ≃ ({x : V' // ¬ R x} → Fin q) where
  toFun b x := b.1 x.1
  invFun m := ⟨fun x => if hx : R x then β ⟨x, hx⟩ else m ⟨x, hx⟩, fun x hx => by simp [hx]⟩
  left_inv b := by
    ext x
    by_cases hx : R x
    · simp [hx, b.2 x hx]
    · simp [hx]
  right_inv m := by
    funext x
    simp [x.2]

/-- **Prefix sums within a menu.** Read the menus in reverse elimination order; let `G'` be
the current graph at the boundary before the partially read menu, so that its unread vertices
are the unread part of that menu. With prescribed values `β` on the read part `R` of the
vertices of `G'`, the prefix sum is `q^(r+c)` times a sum, over the colourings of the unread
vertices of `G'`, of products on `G'` with all variables specified. -/
theorem EulerSegment.sum_prefix (hH : IsRealHadamard H) {ι : V' → V} {r c : ℕ}
    (h : EulerSegment G' G ι r c) {side : V → Bool} (hside : G.ProperSide side)
    (R : V' → Prop) [DecidablePred R] (β : {x : V' // R x} → Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => ∀ x (hx : R x), a (ι x) = β ⟨x, hx⟩),
        ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      (q : ℤ) ^ (r + c) * ∑ b ∈ Finset.univ.filter
          (fun b : V' → Fin q => ∀ x (hx : R x), b x = β ⟨x, hx⟩),
        ∏ e, sidedFactor H (fun x => side (ι x)) b (G'.src e) (G'.dst e) :=
  h.sum_filter hH (fun b => ∀ x (hx : R x), b x = β ⟨x, hx⟩) side hside

/-- The sum in `EulerSegment.sum_prefix` has `q^k` terms, `k` the number of unread vertices
of `G'`. -/
theorem card_extending (R : V' → Prop) [DecidablePred R] (β : {x : V' // R x} → Fin q) :
    (Finset.univ.filter (fun b : V' → Fin q => ∀ x (hx : R x), b x = β ⟨x, hx⟩)).card =
      q ^ Fintype.card {x : V' // ¬ R x} := by
  calc _ = Fintype.card {b : V' → Fin q // ∀ x (hx : R x), b x = β ⟨x, hx⟩} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card ({x : V' // ¬ R x} → Fin q) := Fintype.card_congr (extendingEquiv R β)
    _ = _ := by rw [Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq V'] [Fintype E'] in
/-- A single menu has at most two variables: across one step of the reduction the number of
vertices drops by at most two. So the sum in `EulerSegment.sum_prefix`, at the boundary before
a partially read menu, has at most `q²` terms. -/
theorem EulerSegment.card_le_of_step {V'' E'' : Type} [Fintype V''] {G'' : MultiGraph V'' E''}
    {ι : V' → V''} {r c : ℕ} (h : EulerSegment G' G'' ι r c) (hstep : r + c ≤ 1) :
    Fintype.card V'' ≤ Fintype.card V' + 2 := by
  rw [h.card_eq]
  omega

/-- The full sum: for a run of the reduction, the total is `q^(r+c)`. This recovers the value
of the free `H` sum from the prefix-sum statement. -/
theorem EulerReduction.sidedValue_eq_of_segment (hH : IsRealHadamard H) {r c : ℕ}
    (hrun : EulerReduction G r c) {side : V → Bool} (hside : G.ProperSide side) :
    sidedValue G H side = (q : ℤ) ^ (r + c) := by
  obtain ⟨V₀, E₀, G₀, ι, hV₀, hs⟩ := EulerReduction.exists_segment hrun
  classical
  have : Fintype V₀ := Fintype.ofIsEmpty
  have : IsEmpty E₀ := ⟨fun e => hV₀.false (G₀.src e)⟩
  have : Fintype E₀ := Fintype.ofIsEmpty
  have := hs.sum_filter hH (fun _ => True) side hside
  simp only [Finset.filter_true] at this
  rw [sidedValue, this]
  simp

end Segments

end SymPlGH.Paper.RealHadamard
