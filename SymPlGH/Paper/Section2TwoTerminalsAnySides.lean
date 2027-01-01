module

public import SymPlGH.Paper.SidedTwoTerminalTorsion
public import SymPlGH.Hardness.Sorted.PumpOneOps

/-!
# Lemma 2.1, bipartite kind: one or two terminals on any sides

Let `B` be a bipartite block of finite type. Every gadget with sides with one terminal, or
with two terminals on any sides (both on the row side, both on the column side, or one on
each side), has a torsion value (Lemma 2.1, second sentence).

Thickening: `k` copies of a gadget with sides, joined at its terminals, form a gadget with
sides with the same sides at its terminals, whatever those sides are; its value is the
`k`-th entrywise power. The copies are drawn in strips between the two terminals: two
copies side by side, the second reflected, then the two inner terminals identified and the
two outer terminals identified (`sortedMarkedTensors_mul_two`). The powers lie on finitely
many lines, so the value is torsion.

* `sorted_twoTerminal_torsion_anySides`: in the vocabulary of finite raw type;
* `FiniteTypeBlock.twoTerminal_torsion_anySides`,
  `FiniteTypeBlock.oneTerminal_torsion_anySides`: in the vocabulary of the public statement;
* `FiniteTypeBlock.parallelCopies_torsion`: the second sentence of Lemma 2.1 in full.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningTorsion

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne
open scoped Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K]

/-- A sorted tensor read with a word equal to the given one. -/
theorem sortedMarkedTensors_of_word_eq (B : Matrix L R K) {m : ℕ} {u v : Fin m → Fin 2}
    (e : u = v) {f : (Fin m → L ⊕ R) → K} (hf : f ∈ sortedMarkedTensors B u) :
    f ∈ sortedMarkedTensors B v :=
  e ▸ hf

/-- **Pointwise products at two terminals on any sides**: two copies of gadgets with sides
with the same sides `w` at their two terminals, joined at the terminals, form a gadget with
sides with the sides `w`, whose value is the pointwise product. -/
theorem sortedMarkedTensors_mul_two (B : Matrix L R K) (w : Fin 2 → Fin 2)
    {f g : (Fin 2 → L ⊕ R) → K} (hf : f ∈ sortedMarkedTensors B w)
    (hg : g ∈ sortedMarkedTensors B w) :
    (fun x => f x * g x) ∈ sortedMarkedTensors B w := by
  have h1 := mem_juxtaposeRev B hf hg
  have h2 := mem_rotate (a := 2) (w := ![w 0, w 0, w 1, w 1]) B
    (sortedMarkedTensors_of_word_eq B (by funext i; fin_cases i <;> rfl) h1)
  have h3 := mem_gather (a := 2) (b := 1) (w := ![w 0, w 0, w 1]) B
    (sortedMarkedTensors_of_word_eq B (by funext i; fin_cases i <;> rfl) h2)
  have h4 := mem_rotate (a := 1) (w := ![w 1, w 0, w 0]) B
    (sortedMarkedTensors_of_word_eq B (by funext i; fin_cases i <;> rfl) h3)
  have h5 := mem_gather (a := 1) (b := 1) (w := ![w 1, w 0]) B
    (sortedMarkedTensors_of_word_eq B (by funext i; fin_cases i <;> rfl) h4)
  have h6 := mem_reflect (w := w) B
    (sortedMarkedTensors_of_word_eq B (by funext i; fin_cases i <;> rfl) h5)
  convert h6 using 1
  funext x
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- Positive entrywise powers at two terminals on any sides. -/
theorem sortedMarkedTensors_pow_two (B : Matrix L R K) (w : Fin 2 → Fin 2)
    {f : (Fin 2 → L ⊕ R) → K} (hf : f ∈ sortedMarkedTensors B w) :
    ∀ j : ℕ, (fun x => f x ^ (j + 1)) ∈ sortedMarkedTensors B w
  | 0 => by simpa using hf
  | j + 1 => by
    have := sortedMarkedTensors_mul_two B w (sortedMarkedTensors_pow_two B w hf j) hf
    simpa only [← pow_succ] using this

/-- **Finite type gives torsion at two terminals on any sides, bipartite kind** (Lemma 2.1):
both terminals on the row side, both on the column side, or one on each side. -/
theorem sorted_twoTerminal_torsion_anySides (B : Matrix L R K) (hB : SortedFRT B)
    (w : Fin 2 → Fin 2) : ∀ f ∈ sortedMarkedTensors B w, HasTorsionRatios f := by
  intro f hf
  apply hasTorsionRatios_of_finite_powerRays
  apply ((sortedFRT_iff_distinct B).mp hB 2 w).subset
  rintro r ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, sortedMarkedTensors_pow_two B w hf j, rfl⟩

/-- **Finite type gives torsion at one terminal on any side, bipartite kind** (Lemma 2.1). -/
theorem sorted_oneTerminal_torsion_anySides (B : Matrix L R K) (hB : SortedFRT B)
    (w : Fin 1 → Fin 2) : ∀ f ∈ sortedMarkedTensors B w, HasTorsionRatios f := by
  have e : w = fun _ : Fin 1 => w 0 := funext fun i => by fin_cases i; rfl
  rw [e]
  exact sorted_oneTerminal_torsion B hB (w 0)

end SymPlGH.Paper.OpeningTorsion

namespace SymPlGH.Paper

open PlanarCounting.Statement

variable {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R]

/-- **Finite type of a bipartite block gives torsion at two terminals on any sides**
(Lemma 2.1): every gadget with sides with two terminals has a torsion value, for every
assignment `sides` of the two terminals to the row side and the column side. -/
theorem FiniteTypeBlock.twoTerminal_torsion_anySides {B : Matrix L R K}
    (hB : FiniteTypeBlock B) (sides : Fin 2 → Fin 2) :
    ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f :=
  fun f hf => SymPlGH.Paper.OpeningTorsion.sorted_twoTerminal_torsion_anySides B
    ((finiteTypeBlock_iff_sortedFRT B).mp hB) sides f
    (blockGadgetValues_subset_sortedMarkedTensors B _ hf)

/-- **Finite type of a bipartite block gives torsion at one terminal on any side**
(Lemma 2.1). -/
theorem FiniteTypeBlock.oneTerminal_torsion_anySides {B : Matrix L R K}
    (hB : FiniteTypeBlock B) (sides : Fin 1 → Fin 2) :
    ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f :=
  fun f hf => SymPlGH.Paper.OpeningTorsion.sorted_oneTerminal_torsion_anySides B
    ((finiteTypeBlock_iff_sortedFRT B).mp hB) sides f
    (blockGadgetValues_subset_sortedMarkedTensors B _ hf)

/-- **Lemma 2.1, second sentence.** If a bipartite block has finite type, then every gadget
with sides with one terminal or with two terminals, on any sides, has a torsion value. -/
theorem FiniteTypeBlock.parallelCopies_torsion {B : Matrix L R K} (hB : FiniteTypeBlock B) :
    (∀ (sides : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f) ∧
      ∀ (sides : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues B sides, HasTorsionRatios f :=
  ⟨fun sides => hB.oneTerminal_torsion_anySides sides,
    fun sides => hB.twoTerminal_torsion_anySides sides⟩

end SymPlGH.Paper

end
