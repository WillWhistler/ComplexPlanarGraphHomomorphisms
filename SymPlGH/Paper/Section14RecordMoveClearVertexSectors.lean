module

public import SymPlGH.Paper.Section14RecordMoveClearVertexChains
public import SymPlGH.Paper.Section14RecordNormRecBlocks

/-!
# The sectors of a cleared tree (proof of Theorem 14.10, `Clearing`)

The contour of the cleared tree of a vertex, with its corner leaves and the gaps between its chains
(`chainToks`), spelt out by the legs of its items (`tokLegs`), is the contour of the tree of the diagram of its
chains (`chainToks_legs`). Cut at its corner leaves (`splitCorners`), its pieces spelt out are the contour cut at its
leaves (`splitCorners_legs`), and when the contour is read corner by corner along darts that alternate between white
and black corners, these are the contents of the white corners (`splitInr_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Tokens spelt out -/

/-- **The legs of a token**: an item by the legs of its string, a corner leaf by its name, a gap by nothing. -/
def tokLegs (ws : WordProgram) (nm : Naming) : CTok → List Decision.Even.Open.Item
  | .item it => (it.legs ws nm).map Sum.inl
  | .corner c => [Sum.inr c]
  | .gap _ => []

/-- The token of an item or a corner of the contour. -/
def citemTok : RItem ⊕ ℕ → CTok
  | .inl it => .item it
  | .inr c => .corner c

mutual
theorem RTree.toks_eq : ∀ t : RTree, t.toks = t.citems.map citemTok
  | .equality cs => by simp only [RTree.toks, RTree.citems]; exact RForest.toks_eq cs
  | .crossing key p _ c => by
    simp only [RTree.toks, RTree.citems, List.map_cons, List.map_append, RTree.toks_eq c]
    rfl
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.toks_eq : ∀ cs : RForest, cs.toks = cs.citems.map citemTok
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toks, RForest.citems, List.map_append, RTree.toks_eq t, RForest.toks_eq rest]
end

theorem tokLegs_citemTok (ws : WordProgram) (nm : Naming) (x : RItem ⊕ ℕ) :
    tokLegs ws nm (citemTok x) = cexp ws nm x := by
  cases x <;> rfl

/-- **The contour of the tree of the diagram of a tree** that fits is its tokens spelt out. -/
theorem RTree.items_toks (ws : WordProgram) (nm : Naming) (t : RTree) (h : t.ReadoutsFit ws) :
    (t.toCTree ws nm).items = t.toks.flatMap (tokLegs ws nm) := by
  rw [RTree.items_toCTree ws nm t h, RTree.toks_eq, List.flatMap_map]
  exact List.flatMap_congr fun x _ => (tokLegs_citemTok ws nm x).symm

/-- The contour of chains with gaps, spelt out, is the contour of the chains. -/
theorem chainToks_legs (ws : WordProgram) (nm : Naming) :
    ∀ (ch : List RTree) (gp : List (Option ℕ)),
      (chainToks ch gp).flatMap (tokLegs ws nm) = ch.flatMap fun c => c.toks.flatMap (tokLegs ws nm)
  | [], _ => rfl
  | [c], _ => by simp [chainToks]
  | c :: c' :: cs, g :: gs => by
    simp only [chainToks, List.flatMap_append, List.flatMap_cons]
    rw [chainToks_legs ws nm (c' :: cs) gs]
    simp [tokLegs, List.flatMap_cons]
  | c :: c' :: cs, [] => by
    simp only [chainToks, List.flatMap_append, List.flatMap_cons]
    rw [chainToks_legs ws nm (c' :: cs) []]
    simp [List.flatMap_cons]

/-! ## Cutting at the corners -/

/-- **A contour cut at its leaves**, the leaves dropped. -/
def splitInr : List Decision.Even.Open.Item → List (List Decision.Even.Open.Item)
  | [] => [[]]
  | Sum.inr _ :: rest => [] :: splitInr rest
  | Sum.inl n :: rest =>
    match splitInr rest with
    | s :: ss => (Sum.inl n :: s) :: ss
    | [] => [[Sum.inl n]]

theorem splitInr_ne_nil : ∀ L : List Decision.Even.Open.Item, splitInr L ≠ []
  | [] => by simp [splitInr]
  | Sum.inr _ :: rest => by simp [splitInr]
  | Sum.inl n :: rest => by
    simp only [splitInr]
    split <;> simp

theorem splitCorners_ne_nil_cv : ∀ X : List CTok, splitCorners X ≠ []
  | [] => by simp [splitCorners]
  | .corner _ :: rest => by simp [splitCorners]
  | .item _ :: rest => by simp only [splitCorners]; split <;> simp
  | .gap _ :: rest => by simp only [splitCorners]; split <;> simp

theorem splitInr_append_inl : ∀ (L M : List Decision.Even.Open.Item), (∀ x ∈ L, ∃ n, x = Sum.inl n) →
    ∃ s ss, splitInr M = s :: ss ∧ splitInr (L ++ M) = (L ++ s) :: ss
  | [], M, _ => by
    obtain ⟨s, ss, h⟩ : ∃ s ss, splitInr M = s :: ss := by
      cases h : splitInr M with
      | nil => exact absurd h (splitInr_ne_nil M)
      | cons s ss => exact ⟨s, ss, rfl⟩
    exact ⟨s, ss, h, by simpa using h⟩
  | x :: L, M, h => by
    obtain ⟨n, rfl⟩ := h x List.mem_cons_self
    obtain ⟨s, ss, h₁, h₂⟩ := splitInr_append_inl L M fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨s, ss, h₁, ?_⟩
    simp only [List.cons_append, splitInr, h₂]

theorem splitInr_inl : ∀ L : List Decision.Even.Open.Item, (∀ x ∈ L, ∃ n, x = Sum.inl n) → splitInr L = [L] := by
  intro L h
  obtain ⟨s, ss, h₁, h₂⟩ := splitInr_append_inl L [] h
  simp only [splitInr, List.cons.injEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  simpa using h₂

/-- **The sectors spelt out are the contour cut at its leaves.** -/
theorem splitCorners_legs (ws : WordProgram) (nm : Naming) : ∀ X : List CTok,
    (splitCorners X).map (fun s => s.flatMap (tokLegs ws nm)) = splitInr (X.flatMap (tokLegs ws nm))
  | [] => rfl
  | .corner c :: X => by
    simp only [splitCorners, List.map_cons, List.flatMap_nil, List.flatMap_cons, tokLegs, List.singleton_append,
      splitInr, splitCorners_legs ws nm X]
  | .item it :: X => by
    have ih := splitCorners_legs ws nm X
    obtain ⟨s, ss, h₁, h₂⟩ := splitInr_append_inl ((it.legs ws nm).map Sum.inl) (X.flatMap (tokLegs ws nm))
      (fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩)
    simp only [List.flatMap_cons, tokLegs]
    rw [h₂]
    simp only [splitCorners]
    cases hX : splitCorners X with
    | nil => exact absurd hX (splitCorners_ne_nil_cv X)
    | cons t ts =>
      rw [hX, h₁] at ih
      simp only [List.map_cons, List.cons.injEq] at ih
      simp only [List.map_cons, List.flatMap_cons, tokLegs, ih.1, ih.2]
  | .gap p :: X => by
    have ih := splitCorners_legs ws nm X
    simp only [List.flatMap_cons, tokLegs, List.nil_append]
    simp only [splitCorners]
    cases hX : splitCorners X with
    | nil => exact absurd hX (splitCorners_ne_nil_cv X)
    | cons t ts =>
      rw [hX] at ih
      rw [← ih]
      simp [List.flatMap_cons, tokLegs]

/-- The entries at the even places of a list (the white corners of alternating darts). -/
def evens {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

/-- **The contour of a vertex read corner by corner, cut at its leaves**, is the list of the contents of its white
corners: the darts alternate white and black, a black corner holds its leaf, a white one legs only. -/
theorem splitInr_corners {D : Type} (black : D → Bool) (ci : D → List Decision.Even.Open.Item)
    (hb : ∀ y, black y = true → ∃ k, ci y = [Sum.inr k])
    (hw : ∀ y, black y = false → ∀ x ∈ ci y, ∃ n, x = Sum.inl n) :
    ∀ ds : List D, AltDarts black ds → splitInr (ds.map ci).flatten = (evens ds).map ci
  | [], h => absurd h id
  | [w], h => by
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, evens]
    exact splitInr_inl _ (hw w h)
  | w :: b :: rest, h => by
    obtain ⟨hw₁, hb₁, hr⟩ := h
    obtain ⟨k, hk⟩ := hb b hb₁
    have ih := splitInr_corners black ci hb hw rest hr
    simp only [List.map_cons, List.flatten_cons, hk, evens]
    obtain ⟨s, ss, h₁, h₂⟩ := splitInr_append_inl (ci w) _ (hw w hw₁)
    rw [h₂]
    simp only [List.singleton_append, splitInr, List.cons.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    simp [ih]

end SymPlGH.Paper.Section14Record
