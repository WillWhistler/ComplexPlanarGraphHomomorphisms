module
public import SymPlGH.Paper.Section14PlusDiscFamilyCapBounds
public import SymPlGH.Paper.Section14PlusDiscRotEntries
public import SymPlGH.Paper.Section14PlusDiscLetterMapApart

/-!
# Bounds on the letter within a leaf and disjointness of a table of individual entries
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

theorem identsLetter_lt_sum {ls : List ℕ} {rel t j : ℕ} (h : identsLetter ls rel t = some j) :
    t < ls.sum := by
  have hj := (identsLetter_bounds h).2
  unfold identsLetter at h
  split at h
  · simp only [Option.some.injEq] at h
    omega
  · contradiction

theorem cupGroupIndex_lt_sum {ls : List ℕ} {o : ℕ} {x : ℕ × ℕ} {j : ℕ}
    (h : cupGroupIndex ls o x = some j) : x.2 < ls.sum := by
  induction ls generalizing o j with
  | nil => simp [cupGroupIndex] at h
  | cons n ns ih =>
    rw [List.sum_cons]
    cases ns with
    | nil =>
      rw [cupGroupIndex] at h
      split at h
      · omega
      · contradiction
    | cons m ms =>
      rw [cupGroupIndex] at h
      split at h
      · split at h
        · omega
        · contradiction
      · split at h
        · split at h
          · omega
          · contradiction
        · obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp h
          have := ih he
          omega

theorem capGroupIndex_lt_sum {ls : List ℕ} {o : ℕ} {x : ℕ × ℕ} {j : ℕ}
    (h : capGroupIndex ls o x = some j) : x.2 < ls.sum := by
  induction ls generalizing o j with
  | nil => simp [capGroupIndex] at h
  | cons n ns ih =>
    rw [List.sum_cons]
    cases ns with
    | nil =>
      simp only [capGroupIndex] at h
      split at h
      · omega
      · contradiction
    | cons m ms =>
      simp only [capGroupIndex] at h
      split at h
      · contradiction
      · split at h
        · obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp h
          have := identsLetter_lt_sum he
          rw [List.sum_reverse] at this
          omega
        · split at h
          · split at h
            · omega
            · contradiction
          · split at h
            · obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp h
              have := identsLetter_lt_sum he
              omega
            · obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp h
              have := ih he
              omega

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- Tables of single letters are disjoint for any width and any partial index. -/
theorem idxEntries_apart
    (hext : ∀ o p dl dp x, extCov o rotOneTag [p,dl,dp] x → x = (o,p))
    (o nLeaves bound : ℕ) (idx : ℕ × ℕ → Option ℕ) (tgt : ℕ → List Step × ℕ × ℕ) :
    InvL extCov (idxEntries o nLeaves bound idx tgt) o nLeaves := by
  let f (a p : ℕ) := (idx (o + a, p)).map fun j =>
    partL (tgt j).1 (o + a) (.ext rotOneTag [p, (tgt j).2.1, (tgt j).2.2])
  have aux {a p : ℕ} {e : LetterEntry} {x : ℕ × ℕ} (he : f a p = some e) (hx : entryCovers extCov e x) :
      x = (o + a,p) := by
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.mp he
    exact hext (o + a) p (tgt j).2.1 (tgt j).2.2 x hx
  change InvL extCov ((List.range nLeaves).flatMap fun a => (List.range bound).filterMap (f a)) o nLeaves
  refine ⟨List.pairwise_flatMap.mpr ⟨?_, List.pairwise_lt_range.imp ?_⟩, ?_⟩
  · intro a _
    refine List.pairwise_filterMap.mpr (List.pairwise_lt_range.imp ?_)
    intro p q hp e he b hb x hx
    have h := Prod.mk.inj ((aux he hx.1).symm.trans (aux hb hx.2))
    exact hp.ne h.2
  · intro a b hab e he e' he' x hx
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp he
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp he'
    have h := Prod.mk.inj ((aux hp hx.1).symm.trans (aux hq hx.2))
    omega
  · intro e he x hx
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp he
    rw [aux hp hx]
    have ha' := List.mem_range.mp ha
    simp only
    omega

end SymPlGH.Paper.Section14Composite
