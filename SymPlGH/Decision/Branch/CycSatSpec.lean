module

public import SymPlGH.Decision.Branch.CycSat
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise

/-!
# What the saturation of Lemma 45.1 computes

Lemma 45.1: on each shore the pairs `(j mod h₂, f_j)` are generated under addition of tags and pointwise
multiplication, including `(0,1)`. Each value lies in `{0} ∪ μ_{h₂}`, so there are at most `h₂(h₂+1)^n`
distinct pairs and closure by successive right multiplications stops within that many additions.

A pattern `f : Pat` is read at a label `x` in a commutative monoid with zero through `ζ` with
`ζ^M = 1` (`patVal`: `0` for `none`, `ζ^e` for `some e`). A pair is a product of a word of
generators when its tag is the sum of their tags modulo `G` and its pattern reads, at every label below
`n`, the product of theirs (`IsWordProduct`).

* `saturate_sound`: every listed pair is a product of a word of generators.
* `saturate_complete`: every word of generators has its product listed.

Completeness is the termination of the saturation: a step that inserts nothing leaves a list closed
under products, every inserted pair is normalized (tag below `G`, pattern of length `n` with exponents
below `M`), and there are at most `G (M+1)^n` normalized pairs, fewer than the `satFuel` steps.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

section Read

variable {K : Type*} [CommMonoidWithZero K] (ζ : K)

/-- The value of a pattern at a label: `0` for `none`, `ζ^e` for `some e`. -/
def patVal (f : Pat) (x : ℕ) : K := (f.getD x none).elim 0 (ζ ^ ·)

variable {ζ}

/-- If `ζ ^ M = 1` then `ζ ^ (k % M) = ζ ^ k`. -/
theorem pow_mod_of_pow_eq_one {M : ℕ} (hζ : ζ ^ M = 1) (k : ℕ) : ζ ^ (k % M) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k M]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

/-- When `ζ^M = 1`, the value of a product of optional exponents is the product of the values. -/
theorem patVal_mulOpt {M : ℕ} (hζ : ζ ^ M = 1) (a b : Option ℕ) :
    (mulOpt M a b).elim 0 (ζ ^ ·) = a.elim 0 (ζ ^ ·) * b.elim 0 (ζ ^ ·) := by
  cases a with
  | none => simp [mulOpt]
  | some x =>
    cases b with
    | none => simp [mulOpt]
    | some y => simp [mulOpt, pow_mod_of_pow_eq_one hζ, pow_add]

/-- The value of the product pattern is the product of the values, at every coordinate below `n`,
    when `ζ ^ M = 1`. -/
theorem patVal_patMul {M n : ℕ} (hζ : ζ ^ M = 1) (f g : Pat) {x : ℕ} (hx : x < n) :
    patVal ζ (patMul M n f g) x = patVal ζ f x * patVal ζ g x := by
  have hget : (patMul M n f g).getD x none = mulOpt M (f.getD x none) (g.getD x none) := by
    simp [patMul, List.getD_eq_getElem?_getD, hx]
  unfold patVal
  rw [hget, patVal_mulOpt hζ]

/-- The unit pattern has value `1` at every coordinate below `n`. -/
theorem patVal_onePat {n x : ℕ} (hx : x < n) : patVal ζ (onePat n) x = 1 := by
  simp [patVal, onePat, List.getD_eq_getElem?_getD, hx]

/-- The empty pattern has value `0` everywhere. -/
theorem patVal_nil (x : ℕ) : patVal ζ [] x = 0 := by
  simp [patVal]

/-- **A product of a word of generators**: the tag is the sum of their tags modulo `G` and the pattern
reads the product of theirs at every label below `n`. -/
def IsWordProduct (ζ : K) (G n : ℕ) (gens : List (ℕ × Pat)) (p : ℕ × Pat) : Prop :=
  ∃ ws : List (ℕ × Pat), (∀ w ∈ ws, w ∈ gens) ∧ p.1 % G = (ws.map Prod.fst).sum % G ∧
    ∀ x < n, patVal ζ p.2 x = (ws.map fun w => patVal ζ w.2 x).prod

end Read

section Lists

/-- A member of `insertNew S a` is a member of `S` or `a`. -/
theorem mem_insertNew {S : List (ℕ × Pat)} {a p : ℕ × Pat} (h : p ∈ insertNew S a) :
    p ∈ S ∨ p = a := by
  unfold insertNew at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.mp h)
  · exact .inl h

/-- `a` is a member of `insertNew S a`. -/
theorem self_mem_insertNew (S : List (ℕ × Pat)) (a : ℕ × Pat) : a ∈ insertNew S a := by
  unfold insertNew
  split
  · exact List.mem_append_right _ (List.mem_singleton_self a)
  · rename_i h
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_forall, not_not] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact hb

/-- Every member of `S` is a member of `insertNew S a`. -/
theorem subset_insertNew (S : List (ℕ × Pat)) (a : ℕ × Pat) {p : ℕ × Pat} (h : p ∈ S) :
    p ∈ insertNew S a := by
  unfold insertNew
  split
  · exact List.mem_append_left _ h
  · exact h

/-- A property kept by each step of a left fold holds at its end. -/
theorem foldl_induction {α β : Type*} (Q : α → Prop) (f : α → β → α) (L : List β) :
    ∀ init, Q init → (∀ acc b, b ∈ L → Q acc → Q (f acc b)) → Q (L.foldl f init) := by
  induction L with
  | nil => intro init h _; exact h
  | cons b L ih =>
    intro init h step
    exact ih _ (step _ _ (List.mem_cons_self) h) fun acc c hc => step acc c (List.mem_cons_of_mem _ hc)

/-- Inserting along a list keeps the initial members. -/
theorem subset_foldl_insertNew {β : Type*} (h : β → ℕ × Pat) (L : List β) (init : List (ℕ × Pat))
    {p : ℕ × Pat} (hp : p ∈ init) : p ∈ L.foldl (fun acc b => insertNew acc (h b)) init :=
  foldl_induction (fun acc => p ∈ acc) _ L init hp fun acc b _ hacc => subset_insertNew acc (h b) hacc

/-- Every member after inserting along a list is an initial member or an inserted one. -/
theorem mem_foldl_insertNew {β : Type*} (h : β → ℕ × Pat) (L : List β) (init : List (ℕ × Pat))
    {p : ℕ × Pat} (hp : p ∈ L.foldl (fun acc b => insertNew acc (h b)) init) :
    p ∈ init ∨ ∃ b ∈ L, p = h b := by
  revert hp
  refine foldl_induction (fun acc => p ∈ acc → p ∈ init ∨ ∃ b ∈ L, p = h b) _ L init (fun hp => .inl hp) ?_
  intro acc b hb ih hp
  rcases mem_insertNew hp with hp | rfl
  · exact ih hp
  · exact .inr ⟨b, hb, rfl⟩

/-- Every inserted element is a member after inserting along a list. -/
theorem foldl_insertNew_mem_self {β : Type*} (h : β → ℕ × Pat) (L : List β) (init : List (ℕ × Pat))
    {b : β} (hb : b ∈ L) : h b ∈ L.foldl (fun acc b => insertNew acc (h b)) init := by
  induction L generalizing init with
  | nil => simp at hb
  | cons c L ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact subset_foldl_insertNew h L _ (self_mem_insertNew init (h b))
    · exact ih _ hb

variable (G M n : ℕ)

/-- One saturation step keeps the members. -/
theorem subset_satStep (S : List (ℕ × Pat)) {p : ℕ × Pat} (hp : p ∈ S) : p ∈ satStep G M n S :=
  foldl_induction (fun acc => p ∈ acc) _ S S hp fun acc a _ hacc =>
    subset_foldl_insertNew (fun b => pairMul G M n a b) S acc hacc

/-- A monotone fold whose step adds `q` at `a ∈ L` ends with `q`. -/
theorem foldl_outer_mem {β : Type*} (F : β → List (ℕ × Pat) → List (ℕ × Pat))
    (mono : ∀ a acc p, p ∈ acc → p ∈ F a acc) (q : ℕ × Pat) (L : List β) {a : β} (ha : a ∈ L)
    (hit : ∀ acc, q ∈ F a acc) : ∀ init, q ∈ L.foldl (fun acc a => F a acc) init := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    intro init
    rcases List.mem_cons.mp ha with rfl | ha
    · exact foldl_induction (fun acc => q ∈ acc) _ L _ (hit init) fun acc b _ h => mono b acc q h
    · exact ih ha _

/-- The product of two members lies in the next saturation step. -/
theorem pairMul_mem_satStep (S : List (ℕ × Pat)) {a b : ℕ × Pat} (ha : a ∈ S) (hb : b ∈ S) :
    pairMul G M n a b ∈ satStep G M n S :=
  foldl_outer_mem (fun a acc => S.foldl (fun acc' b => insertNew acc' (pairMul G M n a b)) acc)
    (fun a acc _ h => subset_foldl_insertNew (fun b => pairMul G M n a b) S acc h) _ S ha
    (fun acc => foldl_insertNew_mem_self (fun b => pairMul G M n a b) S acc hb) S

/-- A member of one saturation step is either an old member or the product of two old members. -/
theorem mem_satStep (S : List (ℕ × Pat)) {p : ℕ × Pat} (hp : p ∈ satStep G M n S) :
    p ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, p = pairMul G M n a b := by
  revert hp
  refine foldl_induction (fun acc => p ∈ acc → p ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, p = pairMul G M n a b) _ S S
    (fun hp => .inl hp) ?_
  intro acc a ha ih hp
  rcases mem_foldl_insertNew (fun b => pairMul G M n a b) S acc hp with hp | ⟨b, hb, rfl⟩
  · exact ih hp
  · exact .inr ⟨a, ha, b, hb, rfl⟩

end Lists

section Iterate

/-- A property of lists kept by a step holds along its iterates. -/
theorem iterate_induction {α : Type*} (Q : α → Prop) (f : α → α) (hf : ∀ S, Q S → Q (f S)) :
    ∀ (k : ℕ) (S : α), Q S → Q (f^[k] S)
  | 0, _, h => h
  | k + 1, S, h => by
    rw [Function.iterate_succ_apply']
    exact hf _ (iterate_induction Q f hf k S h)

variable (G M n : ℕ)

/-- The initial list of the saturation: `(0, 1)` and the generators. -/
def satInit (gens : List (ℕ × Pat)) : List (ℕ × Pat) := gens.foldl insertNew [(0, onePat n)]

/-- A member of the initial saturation list is the unit pair `(0, 1)` or a generator. -/
theorem mem_satInit {gens : List (ℕ × Pat)} {p : ℕ × Pat} (hp : p ∈ satInit n gens) :
    p = (0, onePat n) ∨ p ∈ gens := by
  rcases mem_foldl_insertNew (fun b => b) gens [(0, onePat n)] hp with hp | ⟨b, hb, rfl⟩
  · exact .inl (List.mem_singleton.mp hp)
  · exact .inr hb

/-- The unit pair `(0, 1)` lies in the initial saturation list. -/
theorem one_mem_satInit (gens : List (ℕ × Pat)) : (0, onePat n) ∈ satInit n gens :=
  subset_foldl_insertNew (fun b => b) gens _ (List.mem_singleton_self _)

/-- Every generator lies in the initial saturation list. -/
theorem gen_mem_satInit {gens : List (ℕ × Pat)} {g : ℕ × Pat} (hg : g ∈ gens) : g ∈ satInit n gens :=
  foldl_insertNew_mem_self (fun b => b) gens _ hg

/-- The saturation is the initial list iterated `satFuel` times under the saturation step. -/
theorem saturate_eq (gens : List (ℕ × Pat)) :
    saturate G M n gens = (satStep G M n)^[satFuel G M n] (satInit n gens) := rfl

/-- Iterating the saturation step only adds members. -/
theorem subset_iterate (S : List (ℕ × Pat)) (k : ℕ) {p : ℕ × Pat} (hp : p ∈ S) :
    p ∈ (satStep G M n)^[k] S :=
  iterate_induction (fun T => p ∈ T) _ (fun T h => subset_satStep G M n T h) k S hp

end Iterate

section Sound

variable {K : Type*} [CommMonoidWithZero K] {ζ : K} {G M n : ℕ} {gens : List (ℕ × Pat)}

/-- The unit pair is a word product. -/
theorem isWordProduct_one : IsWordProduct ζ G n gens (0, onePat n) :=
  ⟨[], by simp, by simp, fun x hx => by simp [patVal_onePat hx]⟩

/-- Every generator is a word product. -/
theorem isWordProduct_gen {g : ℕ × Pat} (hg : g ∈ gens) : IsWordProduct ζ G n gens g :=
  ⟨[g], by simpa using hg, by simp, fun x _ => by simp⟩

/-- When `ζ^M = 1`, the product of two word products is a word product. -/
theorem isWordProduct_pairMul (hζ : ζ ^ M = 1) {a b : ℕ × Pat} (ha : IsWordProduct ζ G n gens a)
    (hb : IsWordProduct ζ G n gens b) : IsWordProduct ζ G n gens (pairMul G M n a b) := by
  obtain ⟨wa, hwa, ta, va⟩ := ha
  obtain ⟨wb, hwb, tb, vb⟩ := hb
  refine ⟨wa ++ wb, fun w hw => (List.mem_append.mp hw).elim (hwa w) (hwb w), ?_, fun x hx => ?_⟩
  · simp only [pairMul, Nat.mod_mod, List.map_append, List.sum_append]
    rw [Nat.add_mod, ta, tb, ← Nat.add_mod]
  · simp only [pairMul, List.map_append, List.prod_append]
    rw [patVal_patMul hζ _ _ hx, va x hx, vb x hx]

/-- **Every listed pair is a product of a word of generators** (Lemma 45.1). -/
theorem saturate_sound (hζ : ζ ^ M = 1) {p : ℕ × Pat} (hp : p ∈ saturate G M n gens) :
    IsWordProduct ζ G n gens p := by
  rw [saturate_eq] at hp
  refine iterate_induction (fun S => ∀ p ∈ S, IsWordProduct ζ G n gens p) _ ?_ _ _ ?_ p hp
  · intro S hS q hq
    rcases mem_satStep G M n S hq with hq | ⟨a, ha, b, hb, rfl⟩
    · exact hS q hq
    · exact isWordProduct_pairMul hζ (hS a ha) (hS b hb)
  · intro q hq
    rcases mem_satInit n hq with rfl | hq
    · exact isWordProduct_one
    · exact isWordProduct_gen hq

/-- The tags of the saturation lie below `G`. -/
theorem saturate_tag_lt (hG : 0 < G) (hgens : ∀ g ∈ gens, g.1 < G) {p : ℕ × Pat}
    (hp : p ∈ saturate G M n gens) : p.1 < G := by
  rw [saturate_eq] at hp
  refine iterate_induction (fun S => ∀ p ∈ S, p.1 < G) _ ?_ _ _ ?_ p hp
  · intro S hS q hq
    rcases mem_satStep G M n S hq with hq | ⟨a, ha, b, hb, rfl⟩
    · exact hS q hq
    · exact Nat.mod_lt _ hG
  · intro q hq
    rcases mem_satInit n hq with rfl | hq
    · exact hG
    · exact hgens q hq

end Sound

section Count

variable (G M n : ℕ)

/-- A normalized pair: tag below `G`, pattern of length `n` with exponents below `M`. -/
def NormalPair (p : ℕ × Pat) : Prop :=
  p.1 < G ∧ p.2.length = n ∧ ∀ x, ∀ e, p.2.getD x none = some e → e < M

/-- The product of two pairs is normalized. -/
theorem normalPair_pairMul (hG : 0 < G) (hM : 0 < M) (a b : ℕ × Pat) :
    NormalPair G M n (pairMul G M n a b) := by
  refine ⟨Nat.mod_lt _ hG, by simp [pairMul, patMul], fun x e he => ?_⟩
  simp only [pairMul, patMul, List.getD_eq_getElem?_getD, List.getElem?_map] at he
  rcases hr : (List.range n)[x]? with _ | y
  · simp [hr] at he
  · simp only [hr, Option.map_some, Option.getD_some, mulOpt] at he
    rcases ha : a.2[y]?.getD none with _ | u
    · simp [ha] at he
    · rcases hb : b.2[y]?.getD none with _ | v
      · simp [ha, hb] at he
      · simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at he
        rw [← he]
        exact Nat.mod_lt _ hM

/-- The code of a pair in a finite type. -/
def normalCode (hG : 0 < G) (hM : 0 < M) (p : ℕ × Pat) : Fin G × (Fin n → Option (Fin M)) :=
  (⟨p.1 % G, Nat.mod_lt _ hG⟩, fun x => (p.2.getD x none).map fun e => ⟨e % M, Nat.mod_lt _ hM⟩)

/-- The code of normalized pairs is injective. -/
theorem normalCode_injOn (hG : 0 < G) (hM : 0 < M) {p p' : ℕ × Pat} (hp : NormalPair G M n p)
    (hp' : NormalPair G M n p') (h : normalCode G M n hG hM p = normalCode G M n hG hM p') : p = p' := by
  simp only [normalCode, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨ht, hv⟩ := h
  have hget : ∀ x < n, p.2.getD x none = p'.2.getD x none := by
    intro x hx
    have := congrFun hv ⟨x, hx⟩
    rcases e1 : p.2.getD x none with _ | u <;> rcases e2 : p'.2.getD x none with _ | v <;>
      simp only [e1, e2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Fin.mk.injEq] at this ⊢
    rw [Nat.mod_eq_of_lt (hp.2.2 x u e1), Nat.mod_eq_of_lt (hp'.2.2 x v e2)] at this
    exact this
  refine Prod.ext ?_ ?_
  · rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp'.1] at ht
    exact ht
  · apply List.ext_getElem (hp.2.1.trans hp'.2.1.symm)
    intro i h1 h2
    have := hget i (hp.2.1 ▸ h1)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] at this
    simpa using this

/-- **At most `G (M+1)^n` normalized pairs.** -/
theorem card_le_of_normal (hG : 0 < G) (hM : 0 < M) (T : Finset (ℕ × Pat))
    (hT : ∀ p ∈ T, NormalPair G M n p) : T.card ≤ G * (M + 1) ^ n := by
  have h := Finset.card_le_card_of_injOn (normalCode G M n hG hM) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun p hp p' hp' e => normalCode_injOn G M n hG hM (hT p hp) (hT p' hp') e)
  simpa [Fintype.card_pi, Fintype.card_option, Finset.prod_const] using h

end Count

section Closed

variable (G M n : ℕ)

/-- A list closed under products. -/
def SatClosed (S : List (ℕ × Pat)) : Prop := ∀ a ∈ S, ∀ b ∈ S, pairMul G M n a b ∈ S

/-- For a saturated list, a pair lies in the next step exactly when it lies in the list. -/
theorem mem_satStep_of_closed {S : List (ℕ × Pat)} (hS : SatClosed G M n S) {p : ℕ × Pat} :
    p ∈ satStep G M n S ↔ p ∈ S := by
  constructor
  · intro hp
    rcases mem_satStep G M n S hp with hp | ⟨a, ha, b, hb, rfl⟩
    · exact hp
    · exact hS a ha b hb
  · exact subset_satStep G M n S

/-- A saturated list stays saturated after a step. -/
theorem satClosed_satStep {S : List (ℕ × Pat)} (hS : SatClosed G M n S) :
    SatClosed G M n (satStep G M n S) := by
  intro a ha b hb
  rw [mem_satStep_of_closed G M n hS] at ha hb ⊢
  exact hS a ha b hb

/-- A step of a non-saturated list strictly increases the number of distinct members. -/
theorem card_lt_satStep {S : List (ℕ × Pat)} (hS : ¬ SatClosed G M n S) :
    S.toFinset.card < (satStep G M n S).toFinset.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => List.mem_toFinset.mpr
    (subset_satStep G M n S (List.mem_toFinset.mp hp)), fun he => hS ?_⟩
  intro a ha b hb
  have h := pairMul_mem_satStep G M n S ha hb
  rw [← List.mem_toFinset, ← he, List.mem_toFinset] at h
  exact h

/-- Every member of an iterated saturation of `S₀` is a member of `S₀` or a normalized pair. -/
theorem iterate_mem_or_normal (hG : 0 < G) (hM : 0 < M) (S₀ : List (ℕ × Pat)) (k : ℕ) :
    ∀ p ∈ (satStep G M n)^[k] S₀, p ∈ S₀ ∨ NormalPair G M n p := by
  refine iterate_induction (fun S => ∀ p ∈ S, p ∈ S₀ ∨ NormalPair G M n p) _ ?_ k S₀ fun p hp => .inl hp
  intro S hS p hp
  rcases mem_satStep G M n S hp with hp | ⟨a, _, b, _, rfl⟩
  · exact hS p hp
  · exact .inr (normalPair_pairMul G M n hG hM a b)

/-- The number of distinct members after iterating the saturation step any number of times is at
    most the starting number plus `G * (M + 1) ^ n`. -/
theorem iterate_card_le (hG : 0 < G) (hM : 0 < M) (S₀ : List (ℕ × Pat)) (k : ℕ) :
    ((satStep G M n)^[k] S₀).toFinset.card ≤ S₀.toFinset.card + G * (M + 1) ^ n := by
  classical
  set S := (satStep G M n)^[k] S₀
  have hsub : S.toFinset ⊆ S₀.toFinset ∪ S.toFinset.filter (fun p => p ∉ S₀) := by
    intro p hp
    by_cases h : p ∈ S₀
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  have hnorm := card_le_of_normal G M n hG hM (S.toFinset.filter (fun p => p ∉ S₀)) fun p hp => by
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
    exact (iterate_mem_or_normal G M n hG hM S₀ k p (List.mem_toFinset.mp hp)).resolve_left hn
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hnorm _))

/-- Iterating the saturation step keeps a saturated list saturated. -/
theorem iterate_closed_of_closed (S : List (ℕ × Pat)) (hS : SatClosed G M n S) (k : ℕ) :
    SatClosed G M n ((satStep G M n)^[k] S) :=
  iterate_induction (SatClosed G M n) _ (fun _ h => satClosed_satStep G M n h) k S hS

/-- **The saturation is closed under products.** -/
theorem saturate_closed (hG : 0 < G) (hM : 0 < M) (gens : List (ℕ × Pat)) :
    SatClosed G M n (saturate G M n gens) := by
  rw [saturate_eq]
  by_contra hne
  set S₀ := satInit n gens
  have grow : ∀ k ≤ satFuel G M n, S₀.toFinset.card + k ≤ ((satStep G M n)^[k] S₀).toFinset.card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hnc : ¬ SatClosed G M n ((satStep G M n)^[k] S₀) := fun hc => hne (by
        have := iterate_closed_of_closed G M n _ hc (satFuel G M n - k)
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this)
      have := card_lt_satStep G M n hnc
      rw [Function.iterate_succ_apply']
      have := ih (by omega)
      omega
  have h1 := grow (satFuel G M n) le_rfl
  have h2 := iterate_card_le G M n hG hM S₀ (satFuel G M n)
  simp only [satFuel] at h1 h2
  omega

/-- The product of a word, multiplied from the right. -/
def wordProd (ws : List (ℕ × Pat)) : ℕ × Pat := ws.foldr (pairMul G M n) (0, onePat n)

/-- The product of every word in the generators lies in the saturation of the generators. -/
theorem wordProd_mem (hG : 0 < G) (hM : 0 < M) {gens ws : List (ℕ × Pat)} (hws : ∀ w ∈ ws, w ∈ gens) :
    wordProd G M n ws ∈ saturate G M n gens := by
  induction ws with
  | nil =>
    exact subset_iterate G M n _ _ (one_mem_satInit n gens)
  | cons w ws ih =>
    exact saturate_closed G M n hG hM gens w
      (subset_iterate G M n _ _ (gen_mem_satInit n (hws w List.mem_cons_self)))
      _ (ih fun v hv => hws v (List.mem_cons_of_mem _ hv))

/-- The tag of a word product is the sum of the tags modulo `G`. -/
theorem wordProd_tag (ws : List (ℕ × Pat)) : (wordProd G M n ws).1 % G = (ws.map Prod.fst).sum % G := by
  induction ws with
  | nil => simp [wordProd]
  | cons w ws ih =>
    simp only [wordProd, List.foldr_cons, pairMul, Nat.mod_mod, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.add_mod, ih, ← Nat.add_mod]

/-- The value of the product of a word of pairs is the product of the values of its members, at
    every coordinate below `n`. -/
theorem wordProd_val {K : Type*} [CommMonoidWithZero K] {ζ : K} (hζ : ζ ^ M = 1) (ws : List (ℕ × Pat))
    {x : ℕ} (hx : x < n) : patVal ζ (wordProd G M n ws).2 x = (ws.map fun w => patVal ζ w.2 x).prod := by
  induction ws with
  | nil => simp [wordProd, patVal_onePat hx]
  | cons w ws ih =>
    simp only [wordProd, List.foldr_cons, pairMul, List.map_cons, List.prod_cons] at ih ⊢
    rw [patVal_patMul hζ _ _ hx, ih]

/-- **Every word of generators has its product listed** (Lemma 45.1: the
saturation terminates). -/
theorem saturate_complete {K : Type*} [CommMonoidWithZero K] {ζ : K} (hζ : ζ ^ M = 1) (hG : 0 < G)
    (hM : 0 < M) {gens ws : List (ℕ × Pat)} (hws : ∀ w ∈ ws, w ∈ gens) :
    ∃ p ∈ saturate G M n gens, p.1 % G = (ws.map Prod.fst).sum % G ∧
      ∀ x < n, patVal ζ p.2 x = (ws.map fun w => patVal ζ w.2 x).prod :=
  ⟨wordProd G M n ws, wordProd_mem G M n hG hM hws, wordProd_tag G M n ws,
    fun _ hx => wordProd_val G M n hζ ws hx⟩

end Closed

end SymPlGH.Decision.Branch
