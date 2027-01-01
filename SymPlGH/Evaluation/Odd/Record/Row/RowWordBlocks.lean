module

public import SymPlGH.Evaluation.Odd.Record.Row.RowUnionBlocks

/-!
# The blocks of the word nodes

Lemma 14.36 (the support of a word node at a column is the union over the
classes of its word table at the class intersected with the tables of its other readings, its output class the word
table of its output; the supports of the nodes of kind F are unions of fibres of their readings intersected with
direction fibres of their children).

The support of a word node at a column is, on the domain, the union over the classes of the conjunction of the entry of
its word table at the column and the class with one of finitely many further conjunctions, and its output class at a
column and a class is the entry of the word table of its output there. Its block is the block of unions of these
pieces (`wordPieces`, `exists_wordPieces_iff`, `denotesAt_wordBlock`). The conjunctions of two fibres over the pairs of
values satisfying a condition form such a union (`pairExtras`, `exists_pairExtras_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation (FramePiece DenotesAt)

section WordPieces

variable {Z : Type} (rel : ℕ → Z → Prop)

/-- **The pieces of a word node at a column**: for every class `K` and every list `ex` of further conjunctions at `K`,
the piece naming the entry `tIdx K` of the word table and the definitions of `ex`. -/
def wordPieces (nC : ℕ) (tIdx : Fin nC → ℕ) (extras : Fin nC → List (List ℕ)) : List FramePiece :=
  (List.finRange nC).flatMap fun K => (extras K).map fun ex => ([], tIdx K :: ex)

/-- A piece is a word piece exactly when it is a test index followed by one of the extras of some
class. -/
theorem mem_wordPieces {nC : ℕ} {tIdx : Fin nC → ℕ} {extras : Fin nC → List (List ℕ)} {pc : FramePiece} :
    pc ∈ wordPieces nC tIdx extras ↔ ∃ K, ∃ ex ∈ extras K, pc = ([], tIdx K :: ex) := by
  simp only [wordPieces, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  exact exists_congr fun K => exists_congr fun ex => and_congr_right fun _ => eq_comm

/-- **The union of the pieces of a word node** is the union over the classes of the entry of the word table and one of
the further conjunctions. -/
theorem exists_wordPieces_iff (nC : ℕ) (tIdx : Fin nC → ℕ) (extras : Fin nC → List (List ℕ)) (z : Z) :
    (∃ pc ∈ wordPieces nC tIdx extras, ∀ j ∈ pc.2, rel j z) ↔
      ∃ K, rel (tIdx K) z ∧ ∃ ex ∈ extras K, ∀ j ∈ ex, rel j z := by
  constructor
  · rintro ⟨pc, hpc, hall⟩
    obtain ⟨K, ex, hex, rfl⟩ := mem_wordPieces.mp hpc
    exact ⟨K, hall _ List.mem_cons_self, ex, hex, fun j hj => hall j (List.mem_cons_of_mem _ hj)⟩
  · rintro ⟨K, hK, ex, hex, hall⟩
    refine ⟨([], tIdx K :: ex), mem_wordPieces.mpr ⟨K, ex, hex, rfl⟩, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hK
    · exact hall j hj

/-- **The fibres of two readings at the pairs satisfying a condition**: for every pair `(a, b)` of listed values with
`ok a b`, the conjunction of the fibre `fA a` of the first reading and the fibre `fB b` of the second. -/
def pairExtras {SA SB : Type} (lA : List SA) (lB : List SB) (ok : SA → SB → Prop) [∀ a b, Decidable (ok a b)]
    (fA : SA → ℕ) (fB : SB → ℕ) : List (List ℕ) :=
  lA.flatMap fun a => (lB.filter fun b => decide (ok a b)).map fun b => [fA a, fB b]

end WordPieces

section WordBlocks

variable {N q r₀ : ℕ} (nb nC : ℕ) {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The block of a word node denotes its support and its output classes** (Lemma 14.36): at every column its
support is, on the domain, the union over the classes of the entry `tIdx col K` of its word table and one of the further
conjunctions `extras col K`, and at every column and class its output class is the entry `oIdx col K` of the word
table of its output, all naming definitions before the block. -/
theorem denotesAt_wordBlock {B : ℕ} (tIdx oIdx : Fin nb → Fin nC → ℕ) (extras : Fin nb → Fin nC → List (List ℕ))
    {sv : Fin nb → (Fin N → Fin q) → Prop} {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (htIdx : ∀ col K, tIdx col K < B) (hoIdx : ∀ col K, oIdx col K < B)
    (hextras : ∀ col K, ∀ ex ∈ extras col K, ∀ j ∈ ex, j < B) (hB : BlockRel nb nC (rel := rel) B sv ov)
    (hS : ∀ col z, sv col z ↔ dom z ∧ ∃ K, rel (tIdx col K) z ∧ ∃ ex ∈ extras col K, ∀ j ∈ ex, rel j z)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ rel (oIdx col K) z) :
    DenotesAt dom lab B (unionBlock (r₀ := r₀) nb nC (fun col => wordPieces nC (tIdx col) (extras col))
      (fun col K => [([], [oIdx col K])])) rel := by
  refine denotesAt_unionBlock nb nC (fun col pc hpc => ?_) (fun col K pc hpc => ?_) hB (fun col z => ?_)
    (fun col K z => ?_)
  · obtain ⟨K, ex, hex, rfl⟩ := mem_wordPieces.mp hpc
    refine ⟨rfl, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact htIdx col K
    · exact hextras col K ex hex j hj
  · rw [List.mem_singleton.mp hpc]
    exact ⟨rfl, fun j hj => by rw [List.mem_singleton.mp hj]; exact hoIdx col K⟩
  · rw [hS col z, exists_wordPieces_iff rel nC (tIdx col) (extras col) z]
  · rw [hO col K z]
    refine and_congr_right fun _ => ⟨fun h => ⟨_, List.mem_singleton_self _, fun j hj => ?_⟩, fun ⟨pc, hpc, hall⟩ => ?_⟩
    · rw [List.mem_singleton.mp hj]
      exact h
    · rw [List.mem_singleton.mp hpc] at hall
      exact hall _ (List.mem_singleton_self _)

end WordBlocks

end SymPlGH.Evaluation.Odd.Record
