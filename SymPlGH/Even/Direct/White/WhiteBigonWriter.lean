module

public import SymPlGH.Even.Direct.PhysicalTable

/-!
# The tag-3 writer on the macro drawing and its value

See Section 14. After the clearing Theorem 14.10 the white bigon `W`
of the cut is bare: the two COPY nodes of its vertices `x`, `y` carry the four corner legs
directly and the host ribbons `h₁` (in `F₁`) and `h₂` (in `F₂`) join the two corners of
each face. `whiteBigonWrite` then deletes the six nodes of the old region and the four
internal ribbons and writes the four nodes of the merged face (Theorem 14.10); the word
program is unchanged.

`macroDenote_whiteBigonWrite`: `Z_prog` of the old drawing is `T` (`q⁻¹` for the
checkerboard table) times `Z_prog` of the written drawing, from the well-formedness of the
drawing (every port is a ribbon, every internal ribbon has exactly its two ports in the
region) and the words of the ten ribbons; this is `coreValue` at tag 3 for a bare bigon,
through `macroDenote_replace` and `whiteBigon_region`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

deriving instance DecidableEq for Expr

/-- Erase the listed elements, one occurrence each, in order. -/
def eraseAll {α : Type} [DecidableEq α] (l : List α) : List α → List α
  | [] => l
  | r :: rs => eraseAll (l.erase r) rs

/-- Erasing a region and appending it back is a permutation of the list. -/
theorem eraseAll_append_perm {α : Type} [DecidableEq α] (l region : List α) (sub : region.Subperm l) :
    (eraseAll l region ++ region).Perm l := by
  induction region generalizing l with
  | nil => simp [eraseAll]
  | cons r rs ih =>
      have mem : r ∈ l := sub.subset List.mem_cons_self
      have sub' : rs.Subperm (l.erase r) := by
        have := sub.erase r
        simpa using this
      have step := ih (l.erase r) sub'
      simp only [eraseAll]
      refine (List.perm_append_comm.trans ?_).trans (List.perm_cons_erase mem).symm
      exact (List.Perm.cons r (List.perm_append_comm.trans step))

/-- The value of a drawing does not depend on the order of its nodes. -/
theorem macroDenote_perm_nodes {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) (nodes : List MacroVertex)
    (perm : m.2.2.Perm nodes) : macroDenote A m = macroDenote A (m.1,(m.2.1,nodes)) := by
  unfold macroDenote netValue macroWord
  congr 1
  funext c
  exact (perm.map _).prod_eq

/-- The ten ribbon names of a bare white bigon (Theorem 14.10): legs `lx₁` (`P` in `F₁`), `lx₂`
(`P` in `F₂`), `ly₁` (`Q` in `F₁`), `ly₂` (`Q` in `F₂`), the internal host ribbons `h₁`,
`h₂`, and the host ribbons `a`, `b` (into and out of `F₁`), `c`, `d` (into and out of
`F₂`). -/
structure WhiteBigonNames where
  lx₁ : ℕ
  lx₂ : ℕ
  ly₁ : ℕ
  ly₂ : ℕ
  h₁ : ℕ
  h₂ : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- The COPY node carrying a leg (read from the drawing). -/
def findCopy (L : PhysicalLabels) (nodes : List MacroVertex) (leg : ℕ) : MacroVertex :=
  (nodes.find? fun v => decide (v.1 = .inl L.copy ∧ (leg,false) ∈ v.2)).getD (copyNode L [])

namespace WhiteBigonNames

variable (L : PhysicalLabels) (n : WhiteBigonNames)

/-- The internal ribbons, summed by the move. -/
def internal : List ℕ := [n.lx₁,n.ly₂,n.h₁,n.h₂]

/-- The old region of the bigon: the two copy nodes and the four corners. -/
def oldRegion (nodes : List MacroVertex) : List MacroVertex :=
  [findCopy L nodes n.lx₁,findCopy L nodes n.ly₂,cornerNode L.cornerP n.lx₁ n.a n.h₁,
    cornerNode L.cornerQ n.ly₁ n.h₁ n.b,cornerNode L.cornerQ n.ly₂ n.c n.h₂,cornerNode L.cornerP n.lx₂ n.h₂ n.d]

/-- The new region of the bigon: the two copy nodes without the internal legs and the two merged
corners. -/
def newRegion (nodes : List MacroVertex) : List MacroVertex :=
  [((findCopy L nodes n.lx₁).1,(findCopy L nodes n.lx₁).2.erase (n.lx₁,false)),
    ((findCopy L nodes n.ly₂).1,(findCopy L nodes n.ly₂).2.erase (n.ly₂,false)),
    cornerNode L.cornerP n.lx₂ n.a n.d,cornerNode L.cornerQ n.ly₁ n.c n.b]

end WhiteBigonNames

/-- Looking up in a filtered list, when the filter keeps the key, is looking up in the list. -/
theorem lookup_filter_of_keep (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (e : ℕ) (keep : ∀ v, p (e,v) = true) :
    (l.filter p).lookup e = l.lookup e := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      by_cases ke : e = k
      · subst ke
        simp [keep,List.lookup]
      · have hb : (e == k) = false := beq_false_of_ne ke
        by_cases pr : p (k,v) = true
        · simp only [List.filter_cons,pr,↓reduceIte,List.lookup,hb,ih]
        · simp only [List.filter_cons,pr,Bool.false_eq_true,↓reduceIte,List.lookup,hb,ih]

end SymPlGH.Record.Direct
