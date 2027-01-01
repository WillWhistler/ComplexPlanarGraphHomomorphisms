module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# The blocks of unions of pieces

Lemma 12.9 (the supports and the output classes of the nodes as unions of
preserved pieces), with the quotient lemma (Lemma 12.4).

A block of a node whose definitions are unions of given pieces (`unionBlock`): at a column the pieces of its support, at
a column and a class the pieces of its output class. It denotes the support and the output classes of the node when
these are, on the domain, the unions of the conjunctions of the pieces, and the pieces name earlier definitions
(`denotesAt_unionBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation (FramePiece FoldDefs DenotesAt)

section UnionBlocks

variable {N q r₀ : ℕ} (nb nC : ℕ) {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The block of unions of pieces**: at a column the pieces `sp` of the support, at a column and a class the pieces
`op` of the output class. -/
def unionBlock (sp : Fin nb → List FramePiece) (op : Fin nb → Fin nC → List FramePiece) : FoldDefs r₀ :=
  List.ofFn (fun col : Fin nb => (sp col, none)) ++
    List.ofFn (fun p : Fin (nb * nC) => (op (outCol nb nC p) (outCls nb nC p), none))

/-- The union block has the row width. -/
theorem length_unionBlock (sp : Fin nb → List FramePiece) (op : Fin nb → Fin nC → List FramePiece) :
    (unionBlock (r₀ := r₀) nb nC sp op).length = rowWidth nb nC := by
  simp [unionBlock, rowWidth]

/-- Every definition of the union block is a union, not a fibre definition. -/
theorem unionBlock_unions (sp : Fin nb → List FramePiece) (op : Fin nb → Fin nC → List FramePiece) :
    ∀ df ∈ unionBlock (r₀ := r₀) nb nC sp op, df.2 = none := by
  intro df hdf
  simp only [unionBlock, List.mem_append, List.mem_ofFn] at hdf
  rcases hdf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- **The block of unions of pieces denotes the support and the output classes of a node** whose support at every
column and output class at every column and class are, on the domain, the unions of the conjunctions of their pieces,
the pieces naming definitions before the block. -/
theorem denotesAt_unionBlock {B : ℕ} {sp : Fin nb → List FramePiece} {op : Fin nb → Fin nC → List FramePiece}
    {sv : Fin nb → (Fin N → Fin q) → Prop} {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hsp : ∀ col, ∀ pc ∈ sp col, pc.1 = [] ∧ ∀ j ∈ pc.2, j < B)
    (hop : ∀ col K, ∀ pc ∈ op col K, pc.1 = [] ∧ ∀ j ∈ pc.2, j < B) (hB : BlockRel nb nC (rel := rel) B sv ov)
    (hS : ∀ col z, sv col z ↔ dom z ∧ ∃ pc ∈ sp col, ∀ j ∈ pc.2, rel j z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ ∃ pc ∈ op col K, ∀ j ∈ pc.2, rel j z) :
    DenotesAt dom lab B (unionBlock (r₀ := r₀) nb nC sp op) rel := by
  have hlen := length_unionBlock (r₀ := r₀) nb nC sp op
  unfold rowWidth at hlen
  have get_lt : ∀ i (h : i < (unionBlock (r₀ := r₀) nb nC sp op).length) (hi : i < nb),
      (unionBlock (r₀ := r₀) nb nC sp op)[i] = (sp ⟨i, hi⟩, none) := by
    intro i h hi
    simp only [unionBlock, List.getElem_append, List.length_ofFn, hi, ↓reduceDIte, List.getElem_ofFn]
  have get_ge : ∀ i (h : i < (unionBlock (r₀ := r₀) nb nC sp op).length) (hi : nb ≤ i) (hp : i - nb < nb * nC),
      (unionBlock (r₀ := r₀) nb nC sp op)[i] =
        (op (outCol nb nC ⟨i - nb, hp⟩) (outCls nb nC ⟨i - nb, hp⟩), none) := by
    intro i h hi hp
    have hi' : ¬ i < nb := by omega
    simp only [unionBlock, List.getElem_append, List.length_ofFn, hi', ↓reduceDIte, List.getElem_ofFn]
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href _ => ?_⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [get_lt i h hi] at hpc
      obtain ⟨h1, h2⟩ := hsp _ pc hpc
      exact ⟨h1, fun j hj => by have := h2 j hj; omega⟩
    · rw [get_ge i h hi (by omega)] at hpc
      obtain ⟨h1, h2⟩ := hop _ _ pc hpc
      exact ⟨h1, fun j hj => by have := h2 j hj; omega⟩
  · rcases lt_or_ge i nb with hi | hi
    · rw [get_lt i h hi] at href
      exact absurd href (by simp)
    · rw [get_ge i h hi (by omega)] at href
      exact absurd href (by simp)
  · rcases lt_or_ge i nb with hi | hi
    · rw [get_lt i h hi]
      have e := hB.1 ⟨i, hi⟩
      simp only at e
      rw [e]
      exact hS _ z
    · rw [get_ge i h hi (by omega)]
      have e := hB.2 ⟨i - nb, by omega⟩
      simp only at e
      rw [show B + i = B + nb + (i - nb) by omega, e]
      exact hO _ _ z
  · rcases lt_or_ge i nb with hi | hi
    · rw [get_lt i h hi] at href
      exact absurd href (by simp)
    · rw [get_ge i h hi (by omega)] at href
      exact absurd href (by simp)

end UnionBlocks

end SymPlGH.Evaluation.Odd.Record
