module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Group
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Walks of a graph of degree at most two carry one transport (Section 14.10, Lemma 14.47; Lemma 14.23)

A graph is given by its darts: every dart has a source, a target and a weight in a group, and its reverse dart runs
backwards with the inverse weight; the darts allowed are those of a predicate closed under reversal. The transport of
a walk is the product of the weights of its darts, the later darts on the left (`walkTrans`).

When every vertex reached from a vertex `e` has at most two darts to other vertices up to darts with the same ends
and the same weight, `e` has at most one, and no dart from a vertex to itself has a weight other than one, all walks between
two vertices reached from `e` have the same transport (`walkTrans_eq`). Otherwise there is a closed walk with a weight
other than one; take one of least length, and among those one whose base is reached from `e` by a walk of least
length. Its first dart and the reverse of its last dart are two darts out of the base: if they agree, the closed walk
without them is shorter; otherwise the base is not `e`, and the reverse of the last dart of the walk from `e` agrees
with one of them, so turning the closed walk by that dart moves its base one step closer to `e`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.WalkTransport

variable {α D G : Type} [Group G] (E : D → Prop) (src tgt : D → α) (w : D → G)

/-- **A walk** from `x` to `y` along allowed darts. -/
def IsWalk : α → List D → α → Prop
  | x, [], y => x = y
  | x, d :: L, y => E d ∧ src d = x ∧ IsWalk (tgt d) L y

/-- **The transport of a walk**: the product of the weights of its darts, the later darts on the left. -/
def walkTrans : List D → G
  | [] => 1
  | d :: L => walkTrans L * w d

variable {E src tgt w}

theorem walkTrans_append : ∀ L M : List D, walkTrans w (L ++ M) = walkTrans w M * walkTrans w L
  | [], M => by simp [walkTrans]
  | d :: L, M => by simp only [List.cons_append, walkTrans, walkTrans_append L M, mul_assoc]

theorem isWalk_append : ∀ (L M : List D) (x y z : α), IsWalk E src tgt x L y → IsWalk E src tgt y M z →
    IsWalk E src tgt x (L ++ M) z
  | [], M, x, y, z, h, h' => by
      have e : x = y := h
      subst e
      exact h'
  | d :: L, M, x, y, z, h, h' => ⟨h.1, h.2.1, isWalk_append L M _ y z h.2.2 h'⟩

theorem isWalk_append_inv : ∀ (L M : List D) (x z : α), IsWalk E src tgt x (L ++ M) z →
    ∃ y, IsWalk E src tgt x L y ∧ IsWalk E src tgt y M z
  | [], M, x, z, h => ⟨x, rfl, h⟩
  | d :: L, M, x, z, h => by
      obtain ⟨y, h1, h2⟩ := isWalk_append_inv L M _ z h.2.2
      exact ⟨y, ⟨h.1, h.2.1, h1⟩, h2⟩

theorem isWalk_single {d : D} {x y : α} : IsWalk E src tgt x [d] y ↔ E d ∧ src d = x ∧ tgt d = y := by
  simp [IsWalk]

variable (rev : D → D)

/-- The reverse of a walk. -/
def revWalk (L : List D) : List D := (L.map rev).reverse

variable {rev}

theorem isWalk_rev (hE : ∀ d, E d → E (rev d)) (hs : ∀ d, src (rev d) = tgt d) (ht : ∀ d, tgt (rev d) = src d) :
    ∀ (L : List D) (x y : α), IsWalk E src tgt x L y → IsWalk E src tgt y (revWalk rev L) x
  | [], x, y, h => by
      have e : x = y := h
      subst e
      rfl
  | d :: L, x, y, h => by
      obtain ⟨hd, hsd, hL⟩ := h
      have ih := isWalk_rev hE hs ht L _ y hL
      simp only [revWalk, List.map_cons, List.reverse_cons]
      exact isWalk_append _ _ y (tgt d) x ih ⟨hE d hd, hs d, by rw [ht d, hsd]; rfl⟩

theorem walkTrans_rev (hw : ∀ d, w (rev d) = (w d)⁻¹) :
    ∀ L : List D, walkTrans w (revWalk rev L) = (walkTrans w L)⁻¹
  | [] => by simp [revWalk, walkTrans]
  | d :: L => by
      have ih := walkTrans_rev hw L
      simp only [revWalk] at ih ⊢
      simp only [List.map_cons, List.reverse_cons, walkTrans_append, walkTrans, one_mul, ih, hw, mul_inv_rev]

variable (src tgt w) in
/-- Two darts with the same ends and the same weight. -/
def Same (d d' : D) : Prop := src d = src d' ∧ tgt d = tgt d' ∧ w d = w d'

/-- **Walks of a graph of degree at most two with a vertex of degree at most one carry one transport**: when every
vertex reached from `e` has at most two allowed darts out of it up to darts with the same ends and weight, `e` has at
most one, and darts from a vertex to itself have weight one, any two walks between two vertices reached from `e` have
the same transport. -/
theorem walkTrans_eq (hE : ∀ d, E d → E (rev d)) (hs : ∀ d, src (rev d) = tgt d) (ht : ∀ d, tgt (rev d) = src d)
    (hw : ∀ d, w (rev d) = (w d)⁻¹) (hloop : ∀ d, E d → src d = tgt d → w d = 1) (e : α)
    (hdeg : ∀ (v : α) (P : List D), IsWalk E src tgt e P v → ∀ d₁ d₂ d₃, E d₁ → E d₂ → E d₃ → src d₁ = v →
      src d₂ = v → src d₃ = v → tgt d₁ ≠ v → tgt d₂ ≠ v → tgt d₃ ≠ v →
        Same src tgt w d₁ d₂ ∨ Same src tgt w d₁ d₃ ∨ Same src tgt w d₂ d₃)
    (hbase : ∀ d₁ d₂, E d₁ → E d₂ → src d₁ = e → src d₂ = e → tgt d₁ ≠ e → tgt d₂ ≠ e → Same src tgt w d₁ d₂)
    {x z : α} {P₀ : List D} (hx : IsWalk E src tgt e P₀ x) {p q : List D} (hp : IsWalk E src tgt x p z)
    (hq : IsWalk E src tgt x q z) : walkTrans w p = walkTrans w q := by
  by_contra hne
  -- a closed walk with a weight other than one, with a walk from `e` to its base
  let Bad : ℕ → ℕ → Prop := fun n m => ∃ (v : α) (L P : List D), IsWalk E src tgt v L v ∧ walkTrans w L ≠ 1 ∧
    L.length = n ∧ IsWalk E src tgt e P v ∧ P.length = m
  have hbad : ∃ n m, Bad n m := by
    refine ⟨_, _, x, p ++ revWalk rev q, P₀, isWalk_append _ _ x z x hp (isWalk_rev hE hs ht q x z hq), ?_, rfl, hx,
      rfl⟩
    rw [walkTrans_append, walkTrans_rev hw]
    intro h1
    apply hne
    have := congrArg (fun g => walkTrans w q * g) h1
    simp only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this
  have hn : ∃ n, ∃ m, Bad n m := hbad
  classical
  let n := Nat.find hn
  have hnm : ∃ m, Bad n m := Nat.find_spec hn
  let m := Nat.find hnm
  obtain ⟨v, L, P, hL, hT, hlen, hP, hPl⟩ : Bad n m := Nat.find_spec hnm
  have minN : ∀ n' m', Bad n' m' → n ≤ n' := fun n' m' h => Nat.find_min' hn ⟨m', h⟩
  have minM : ∀ m', Bad n m' → m ≤ m' := fun m' h => Nat.find_min' hnm h
  -- the closed walk has at least two darts
  rcases L with _ | ⟨a, L'⟩
  · exact hT rfl
  rcases L'.eq_nil_or_concat with rfl | ⟨M, b', rfl⟩
  · obtain ⟨ha, hsa, hta⟩ := isWalk_single.mp hL
    apply hT
    simp only [walkTrans, one_mul]
    exact hloop a ha (hsa.trans hta.symm)
  simp only [List.concat_eq_append] at hL hT hlen
  obtain ⟨ha, hsa, hrest⟩ := hL
  obtain ⟨u, hM, hb'⟩ := isWalk_append_inv M [b'] _ v hrest
  obtain ⟨hb'E, hsb', htb'⟩ := isWalk_single.mp hb'
  subst hsb'
  have hT' : walkTrans w (a :: (M ++ [b'])) = w b' * walkTrans w M * w a := by
    simp only [walkTrans, walkTrans_append, one_mul, mul_assoc]
  have hlenL : (a :: (M ++ [b'])).length = M.length + 2 := by simp
  -- the first dart and the reverse of the last are two darts out of the base, none to the base itself
  have hb : src (rev b') = v := (hs b').trans htb'
  have hna : tgt a ≠ v := by
    intro h0
    have hw1 := hloop a ha (hsa.trans h0.symm)
    have hc : IsWalk E src tgt v (M ++ [b']) v := by
      have h' := isWalk_append M [b'] _ _ v hM ⟨hb'E, rfl, htb'⟩
      rw [h0] at h'
      exact h'
    have hT1 : walkTrans w (M ++ [b']) ≠ 1 := by
      intro h1; apply hT
      simp only [walkTrans, hw1, mul_one]; exact h1
    have := minN _ m ⟨v, M ++ [b'], P, hc, hT1, rfl, hP, hPl⟩
    simp at hlen; simp at this; omega
  have hnb : tgt (rev b') ≠ v := by
    intro h0
    rw [ht b'] at h0
    have hw1 := hloop b' hb'E (h0.trans htb'.symm)
    have hc : IsWalk E src tgt v (a :: M) v := ⟨ha, hsa, by rw [← h0]; exact hM⟩
    have hT1 : walkTrans w (a :: M) ≠ 1 := by
      intro h1; apply hT
      rw [hT', hw1, one_mul]; simpa [walkTrans] using h1
    have := minN _ m ⟨v, a :: M, P, hc, hT1, rfl, hP, hPl⟩
    simp at hlen; simp at this; omega
  have hab : ¬ Same src tgt w a (rev b') := by
    rintro ⟨-, h2, h3⟩
    rw [ht b'] at h2
    rw [hw b'] at h3
    have hMc : IsWalk E src tgt (tgt a) M (tgt a) := by
      have hM' := hM
      rw [← h2] at hM'
      exact hM'
    have hTM : walkTrans w M ≠ 1 := by
      intro h1
      apply hT
      rw [hT', h1, mul_one, h3, mul_inv_cancel]
    have := minN M.length (m + 1) ⟨tgt a, M, P ++ [a], hMc, hTM, rfl,
      isWalk_append _ _ e v _ hP ⟨ha, hsa, rfl⟩, by simp [hPl]⟩
    omega
  -- the base is not `e`, and is reached by a walk with a last dart
  rcases P.eq_nil_or_concat with rfl | ⟨P', c', rfl⟩
  · have hve : e = v := hP
    exact hab (hbase a (rev b') ha (hE b' hb'E) (hsa.trans hve.symm) (hb.trans hve.symm) (hve ▸ hna)
      (hve ▸ hnb))
  simp only [List.concat_eq_append] at hP hPl
  obtain ⟨y, hP', hc'⟩ := isWalk_append_inv P' [c'] e v hP
  obtain ⟨hc'E, hsc', htc'⟩ := isWalk_single.mp hc'
  have hc : src (rev c') = v := (hs c').trans htc'
  have hPl' : P'.length + 1 = m := by simpa using hPl
  have hnc : tgt (rev c') ≠ v := by
    intro h0
    rw [ht c'] at h0
    have := minM P'.length ⟨v, a :: (M ++ [b']), P', ⟨ha, hsa, hrest⟩, hT, hlen, by rw [← h0, hsc']; exact hP', rfl⟩
    omega
  rcases hdeg v _ hP a (rev b') (rev c') ha (hE b' hb'E) (hE c' hc'E) hsa hb hc hna hnb hnc with h | h | h
  · exact hab h
  · -- turn the closed walk by its first dart
    obtain ⟨-, h2, h3⟩ := h
    rw [ht c', hsc'] at h2
    have hL1 : IsWalk E src tgt y (M ++ [b', a]) y := by
      rw [← h2]
      exact isWalk_append _ _ (tgt a) (src b') (tgt a) hM ⟨hb'E, rfl, ha, by rw [htb', hsa], rfl⟩
    have hT1 : walkTrans w (M ++ [b', a]) ≠ 1 := by
      intro h1
      apply hT
      rw [walkTrans_append] at h1
      simp only [walkTrans, one_mul] at h1
      rw [hT']
      have : w a * (w b' * walkTrans w M) = 1 := by rw [← mul_assoc]; exact h1
      calc w b' * walkTrans w M * w a = (w a)⁻¹ * (w a * (w b' * walkTrans w M)) * w a := by group
        _ = 1 := by rw [this]; group
    have := minM P'.length ⟨y, M ++ [b', a], P', hL1, hT1, by simp [← hlen], hP', rfl⟩
    omega
  · -- turn the closed walk by its last dart
    obtain ⟨-, h2, h3⟩ := h
    rw [ht b', ht c', hsc'] at h2
    have hL2 : IsWalk E src tgt y (b' :: a :: M) y := by
      refine ⟨hb'E, h2, ha, by rw [htb', hsa], ?_⟩
      rw [← h2]
      exact hM
    have hT2 : walkTrans w (b' :: a :: M) ≠ 1 := by
      intro h1
      apply hT
      simp only [walkTrans] at h1
      rw [hT']
      calc w b' * walkTrans w M * w a = w b' * (walkTrans w M * w a * w b') * (w b')⁻¹ := by group
        _ = 1 := by rw [h1]; group
    have := minM P'.length ⟨y, b' :: a :: M, P', hL2, hT2, by simp [← hlen], hP', rfl⟩
    omega

end SymPlGH.Paper.WalkTransport
