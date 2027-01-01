module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP
public import Mathlib.Data.List.Sections

/-!
# The blocks of the leaves read through a finite table of their local legs

Lemma 12.9 (at a node of kind F the support `R_(v,gamma)` is the union, over the readings `l` at its
bounded local legs and occurrences that the table sends to a nonzero row, of `{local readings = l}`), with the
quotient lemma (Lemma 12.4).

A leaf of kind F reads `m` local legs, each valued in one list `V` of values. Its local reading is the tuple of the
values of its legs, one of the tuples `List.sections (List.replicate m V)` (`mem_sections_replicate`). The fibre of the
leg `j` at the value `V[k]` is the definition at `fib₀ + (j * |V| + k)` (`leafOffsets`, `leafPiece`), and the block of
the leaf is read through a finite table `sb`, `ob` of the local readings (`readBlock`). It denotes the support and the
output classes of the leaf when the table holds them at the local reading (`denotesAt_leafBlock`), and it is a template
placed at `fib₀` (`leafTmpl`, `placeTemplate_leafTmpl`), so its program reads the template off a finite table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation (FramePiece FoldDefs DenotesAt)

section LeafTables

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- **The tuples of `m` values of a list** are the lists of length `m` with values in it. -/
theorem mem_sections_replicate {V : List α} {m : ℕ} {a : List α} :
    a ∈ List.sections (List.replicate m V) ↔ a.length = m ∧ ∀ x ∈ a, x ∈ V := by
  rw [List.mem_sections, List.forall₂_iff_get]
  simp only [List.length_replicate, List.get_eq_getElem, List.getElem_replicate]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h i hi (by omega)
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun i h₁ _ => h _ (List.getElem_mem h₁)⟩

/-- **The offsets of the fibres of a local reading**: the leg `j` at its value, after the values of the earlier
legs. -/
def leafOffsets (V a : List α) : List ℕ :=
  List.ofFn fun j : Fin a.length => (j : ℕ) * V.length + V.idxOf (a[(j : ℕ)]'j.isLt)

/-- **The piece of a local reading**: the fibres of its legs at their values, from `fib₀`. -/
def leafPiece (fib₀ : ℕ) (V a : List α) : FramePiece := ([], (leafOffsets V a).map (fib₀ + ·))

/-- Every leaf offset is below the product of the lengths. -/
theorem leafOffsets_lt {V a : List α} (ha : ∀ x ∈ a, x ∈ V) : ∀ o ∈ leafOffsets V a, o < a.length * V.length := by
  intro o ho
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
  have hk := List.idxOf_lt_length_of_mem (ha _ (List.getElem_mem j.isLt))
  have hj : (j : ℕ) + 1 ≤ a.length := j.isLt
  have := Nat.mul_le_mul_right V.length hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

variable {r₀ : ℕ} (nb nC : ℕ)

/-- **The template of the block of a leaf read through a finite table of its local readings** (Lemma 12.9 at a node of
kind F): at a column the offsets of the pieces of the tuples at which the table is nonzero, at a column and a class
those at which the table gives the class, all in the first block. -/
def leafTmpl (V : List α) (m : ℕ) (sb : List α → Fin nb → Bool) (ob : List α → Fin nb → Fin nC → Bool) :
    List (List (List (Bool × ℕ))) :=
  List.ofFn (fun col : Fin nb => ((List.sections (List.replicate m V)).filter fun a => sb a col).map
      fun a => (leafOffsets V a).map fun o => (false, o)) ++
    List.ofFn (fun p : Fin (nb * nC) => ((List.sections (List.replicate m V)).filter
      fun a => ob a (outCol nb nC p) (outCls nb nC p)).map fun a => (leafOffsets V a).map fun o => (false, o))

/-- **The template placed at the first fibre of the leaf is its block.** -/
theorem placeTemplate_leafTmpl (fib₀ b : ℕ) (V : List α) (m : ℕ) (sb : List α → Fin nb → Bool)
    (ob : List α → Fin nb → Fin nC → Bool) :
    EvenProg.placeTemplate (r₀ := r₀) fib₀ b (leafTmpl nb nC V m sb ob) =
      readBlock nb nC (List.sections (List.replicate m V)) (leafPiece fib₀ V) sb ob := by
  simp [EvenProg.placeTemplate, leafTmpl, readBlock, List.map_ofFn, Function.comp_def, List.map_map]
  rfl

variable {N q : ℕ} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The identities of the block of a leaf read through a finite table of its local legs** (Lemma 12.9 at a node of
kind F): when the definition at `fib₀ + (j * |V| + k)` is, on the domain, the fibre of the leg `j` at `V[k]`, the local
reading is a tuple of values of `V` on the domain, and the support and the output classes of the leaf are those of the
table at the local reading, the block denotes them. -/
theorem denotesAt_leafBlock {B fib₀ m : ℕ} {V : List α} {sb : List α → Fin nb → Bool}
    {ob : List α → Fin nb → Fin nC → Bool} {sv : Fin nb → (Fin N → Fin q) → Prop}
    {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop} (lr : (Fin N → Fin q) → List α)
    (hB₀ : fib₀ + m * V.length ≤ B)
    (hfib : ∀ j < m, ∀ k (hk : k < V.length), ∀ z, dom z →
      (rel (fib₀ + (j * V.length + k)) z ↔ (lr z)[j]? = some V[k]))
    (hlr : ∀ z, dom z → lr z ∈ List.sections (List.replicate m V)) (hB : BlockRel nb nC (rel := rel) B sv ov)
    (hS : ∀ col z, sv col z ↔ dom z ∧ sb (lr z) col = true)
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ ob (lr z) col K = true) :
    DenotesAt dom lab B (readBlock (r₀ := r₀) nb nC (List.sections (List.replicate m V)) (leafPiece fib₀ V) sb ob)
      rel := by
  refine denotesAt_readBlock nb nC lr (fun a ha => ⟨rfl, fun i hi => ?_⟩) (fun a ha z hz => ?_) hlr hB hS hO
  · obtain ⟨hl, hmem⟩ := mem_sections_replicate.mp ha
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    have := leafOffsets_lt hmem o ho
    rw [hl] at this
    omega
  · obtain ⟨hl, hmem⟩ := mem_sections_replicate.mp ha
    obtain ⟨hlz, -⟩ := mem_sections_replicate.mp (hlr z hz)
    constructor
    · intro h
      apply List.ext_getElem?
      intro n
      by_cases hn : n < m
      · have hna : n < a.length := by omega
        have hk := List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem hna))
        have hrel := h (fib₀ + (n * V.length + V.idxOf a[n]))
          (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨⟨n, hna⟩, rfl⟩, rfl⟩)
        rw [hfib n hn _ hk z hz, List.getElem_idxOf hk] at hrel
        rw [hrel, List.getElem?_eq_getElem hna]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · intro e i hi
      subst e
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ho
      have hj : (j : ℕ) < m := hlz ▸ j.isLt
      have hk := List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem j.isLt))
      rw [hfib j hj _ hk z hz, List.getElem_idxOf hk, List.getElem?_eq_getElem]

end LeafTables

end SymPlGH.Evaluation.Odd.Record
