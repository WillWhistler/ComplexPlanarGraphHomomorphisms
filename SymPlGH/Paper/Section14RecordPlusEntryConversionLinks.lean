module

public import SymPlGH.Even.Direct.DrawingDisk

/-!
# The labels of the added positions by linked names (Section 14.10; Lemma 14.37)

A label of an added reader of the evaluation expression is a transported label of a known position. The transport is
read off a list of links between origins, each link with a permutation of the labels at either end, and the known
labels are seeds. The labels are found without searching over tuples. Name the pair of an origin `x` and a label `a`
by `1 + d x + a` (`linkName`) and join two names at a node exactly where a link carries the one label to the other,
and join the name `0` to every seed (`linkGraph`). Then a name of `x` is joined to `0` only at the true label of `x`,
whenever the true labels obey the links and the seeds and the permutations are injective (`linked_sound`). The true
label of an origin joined to a seed by a chain of links is joined to `0` (`linked_complete`). So the first label of
`x` joined to `0` (`linkValue`) is its true label (`linkValue_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

variable {d : ℕ}

/-- **A link between two origins**, with a table of the labels at either end. -/
abbrev LabelLink (d : ℕ) := (ℕ × List (Fin d)) × (ℕ × List (Fin d))

/-- The label of a table at a label (the label itself off the table). -/
def labTab (t : List (Fin d)) (a : Fin d) : Fin d := t.getD a.val a

/-- **The name of an origin with a label.** -/
def linkName (d x : ℕ) (a : Fin d) : ℕ := 1 + d * x + a.val

theorem linkName_ne_zero (x : ℕ) (a : Fin d) : linkName d x a ≠ 0 := by
  unfold linkName; omega

theorem linkName_inj {x x' : ℕ} {a a' : Fin d} (h : linkName d x a = linkName d x' a') : x = x' ∧ a = a' := by
  unfold linkName at h
  have ha := a.isLt
  have ha' := a'.isLt
  have hx : x = x' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have : d * x + d ≤ d * x' := by
        have := Nat.mul_le_mul_left d (show x + 1 ≤ x' by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      omega
    · have : d * x' + d ≤ d * x := by
        have := Nat.mul_le_mul_left d (show x' + 1 ≤ x by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      omega
  subst hx
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- The node joining two names. -/
def linkEdge (u v : ℕ) : MacroVertex := (.inl 0, [(u, false), (v, false)])

/-- The nodes of one link: the names of the two ends at labels carried to one another. -/
def linkVerts (l : LabelLink d) : List MacroVertex :=
  ((List.finRange d).flatMap fun a => (List.finRange d).map fun b => (a, b)).filterMap fun ab =>
    if labTab l.1.2 ab.1 = labTab l.2.2 ab.2 then some (linkEdge (linkName d l.1.1 ab.1) (linkName d l.2.1 ab.2))
    else none

/-- **The graph of the links and the seeds**: the name `0` joined to every seed, and the nodes of every link. -/
def linkGraph (L : List (LabelLink d)) (S : List (ℕ × Fin d)) : List MacroVertex :=
  S.map (fun s => linkEdge 0 (linkName d s.1 s.2)) ++ L.flatMap linkVerts

open Classical in
/-- **The label of an origin found through the links**: the first label whose name is joined to `0`. -/
def linkValue (L : List (LabelLink d)) (S : List (ℕ × Fin d)) (dflt : Fin d) (x : ℕ) : Fin d :=
  ((List.finRange d).find? fun a => decide (NamesLinked (linkGraph L S) 0 (linkName d x a))).getD dflt

theorem mem_linkVerts {l : LabelLink d} {v : MacroVertex} (h : v ∈ linkVerts l) :
    ∃ a b, labTab l.1.2 a = labTab l.2.2 b ∧ v = linkEdge (linkName d l.1.1 a) (linkName d l.2.1 b) := by
  unfold linkVerts at h
  obtain ⟨ab, -, hab⟩ := List.mem_filterMap.mp h
  split_ifs at hab with he
  · exact ⟨ab.1, ab.2, he, (Option.some.inj hab).symm⟩

theorem mem_linkVerts_of {l : LabelLink d} {a b : Fin d} (h : labTab l.1.2 a = labTab l.2.2 b) :
    linkEdge (linkName d l.1.1 a) (linkName d l.2.1 b) ∈ linkVerts l := by
  unfold linkVerts
  refine List.mem_filterMap.mpr ⟨(a, b), ?_, by simp [h]⟩
  simp

/-- The labels obey the links and the seeds. -/
structure LinksHold (L : List (LabelLink d)) (S : List (ℕ × Fin d)) (v : ℕ → Fin d) : Prop where
  link : ∀ l ∈ L, labTab l.1.2 (v l.1.1) = labTab l.2.2 (v l.2.1)
  inj : ∀ l ∈ L, Function.Injective (labTab l.1.2) ∧ Function.Injective (labTab l.2.2)
  seed : ∀ s ∈ S, v s.1 = s.2

/-- **A name joined to `0` names the true label of its origin.** -/
theorem linked_sound {L : List (LabelLink d)} {S : List (ℕ × Fin d)} {v : ℕ → Fin d} (H : LinksHold L S v)
    {x : ℕ} {a : Fin d} (h : NamesLinked (linkGraph L S) 0 (linkName d x a)) : a = v x := by
  let P : ℕ → Prop := fun n => n = 0 ∨ ∃ y, n = linkName d y (v y)
  have closed : ∀ w ∈ linkGraph L S, ∀ q ∈ w.2, ∀ q' ∈ w.2, P q.1 → P q'.1 := by
    intro w hw q hq q' hq' hPq
    rcases List.mem_append.mp hw with hs | hl
    · obtain ⟨s, hsS, rfl⟩ := List.mem_map.mp hs
      simp only [linkEdge, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq hq'
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨s.1, by rw [H.seed s hsS]⟩
    · obtain ⟨l, hlL, hw⟩ := List.mem_flatMap.mp hl
      obtain ⟨b₁, b₂, he, rfl⟩ := mem_linkVerts hw
      simp only [linkEdge, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq hq'
      have hb : (b₁ = v l.1.1 ↔ b₂ = v l.2.1) := by
        constructor
        · intro h1
          apply (H.inj l hlL).2
          rw [← he, h1, H.link l hlL]
        · intro h2
          apply (H.inj l hlL).1
          rw [he, h2, H.link l hlL]
      have key : ∀ (y : ℕ) (c : Fin d), P (linkName d y c) → c = v y := by
        intro y c hc
        rcases hc with h0 | ⟨y', hy'⟩
        · exact absurd h0 (linkName_ne_zero y c)
        · obtain ⟨rfl, rfl⟩ := linkName_inj hy'
          rfl
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact hPq
      · exact Or.inr ⟨l.2.1, by rw [← hb.mp (key _ _ hPq)]⟩
      · exact Or.inr ⟨l.1.1, by rw [← hb.mpr (key _ _ hPq)]⟩
      · exact hPq
  have := (NamesLinked.restrict P (Or.inl rfl) closed (fun w hw _ => hw) h).2
  rcases this with h0 | ⟨y, hy⟩
  · exact absurd h0 (linkName_ne_zero x a)
  · obtain ⟨rfl, rfl⟩ := linkName_inj hy
    rfl

/-- One link joins the true names of its two ends. -/
theorem linked_link {L : List (LabelLink d)} {S : List (ℕ × Fin d)} {v : ℕ → Fin d} (H : LinksHold L S v)
    {l : LabelLink d} (hl : l ∈ L) :
    NamesLinked (linkGraph L S) (linkName d l.1.1 (v l.1.1)) (linkName d l.2.1 (v l.2.1)) := by
  refine Relation.ReflTransGen.single ⟨linkEdge (linkName d l.1.1 (v l.1.1)) (linkName d l.2.1 (v l.2.1)),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, mem_linkVerts_of (H.link l hl)⟩), ?_, ?_⟩ <;>
    simp [linkEdge]

/-- **The true label of an origin joined to a seed by links is joined to `0`.** -/
theorem linked_complete {L : List (LabelLink d)} {S : List (ℕ × Fin d)} {v : ℕ → Fin d} (H : LinksHold L S v)
    {s : ℕ × Fin d} (hs : s ∈ S) {x : ℕ}
    (hx : Relation.EqvGen (fun y z => ∃ l ∈ L, l.1.1 = y ∧ l.2.1 = z) s.1 x) :
    NamesLinked (linkGraph L S) 0 (linkName d x (v x)) := by
  have h0 : NamesLinked (linkGraph L S) 0 (linkName d s.1 (v s.1)) := by
    refine Relation.ReflTransGen.single ⟨linkEdge 0 (linkName d s.1 s.2),
      List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩), ?_, ?_⟩
    · simp [linkEdge]
    · rw [H.seed s hs]; simp [linkEdge]
  have chain : ∀ y z, Relation.EqvGen (fun y z => ∃ l ∈ L, l.1.1 = y ∧ l.2.1 = z) y z →
      NamesLinked (linkGraph L S) (linkName d y (v y)) (linkName d z (v z)) := by
    intro y z hyz
    induction hyz with
    | rel y z h =>
        obtain ⟨l, hl, rfl, rfl⟩ := h
        exact linked_link H hl
    | refl => exact .refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact h0.trans (chain _ _ hx)

/-- **The label found through the links is the true label** of an origin joined to a seed. -/
theorem linkValue_eq {L : List (LabelLink d)} {S : List (ℕ × Fin d)} {v : ℕ → Fin d} (H : LinksHold L S v)
    (dflt : Fin d) {s : ℕ × Fin d} (hs : s ∈ S) {x : ℕ}
    (hx : Relation.EqvGen (fun y z => ∃ l ∈ L, l.1.1 = y ∧ l.2.1 = z) s.1 x) :
    linkValue L S dflt x = v x := by
  classical
  unfold linkValue
  have hc := linked_complete H hs hx
  cases hf : (List.finRange d).find? (fun a => decide (NamesLinked (linkGraph L S) 0 (linkName d x a))) with
  | none =>
      have := List.find?_eq_none.mp hf (v x) (List.mem_finRange _)
      exact absurd (decide_eq_true hc) this
  | some a =>
      have := List.find?_some hf
      exact linked_sound H (of_decide_eq_true this)

end SymPlGH.Paper.Section14Record
