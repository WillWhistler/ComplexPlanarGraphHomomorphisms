module

public import SymPlGH.Even.Direct.HostCube
public import SymPlGH.Even.Direct.PassageTable

/-!
# The host passage of a word based at the source one

See Section 14.
Every oriented old letter carries the cube `(Q) s_a → s_b` of its source path `a → b` (the dual letter
the reversed path). A word whose letters chain from the source `src` to the source `1` then has the cube
`s_src → s_1` (Lemma 14.7, `WordCube.cons`), and a word based at one has the cube `s_1 → s_1`, so its host
passage is natural for the host product (`hostPassage_mul`). With the unit and the two regular corners,
which pass by the magic laws alone, these are the four laws of the host passage of the replay table.

* `wordCube_of_chain`: the cube of a word along its source path.
* `hostPassage_unit_of_magic`, `hostPassage_readsP_of_magic`, `hostPassage_readsQ_of_magic`,
  `hostPassage_product_of_cubes`: the laws `hostUnit`, `hostReadsP`, `hostReadsQ`, `hostProduct` of
  `ReplayTable` for the host passage of the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators

section Chain

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {q : ℕ} {hL hR : Blocks K}

/-- **The cube of a word along its source path** (Lemma 14.7): if every oriented letter of the
listed letters has the cube from the crossing at the first source of its path to the crossing at its last
source, a word of these letters whose path chains from `src` to `1` has the cube `σ src → σ 1`. -/
theorem wordCube_of_chain (σ : ℕ → ℕ → ℕ → ℕ → ℕ → K) (lp : ℕ → ℕ × ℕ) (letters : List ℕ)
    (cube : ∀ a : Letter, a.1 ∈ letters →
      LetterCube dim q hL hR a (σ (letterPathOf lp a).1) (σ (letterPathOf lp a).2)) :
    ∀ (W : Word) (src : ℕ), (∀ a ∈ W, a.1 ∈ letters) → PathChain lp src W → WordCube dim q hL hR W (σ src) (σ 1)
  | [], src, _, chain => by
      change src = 1 at chain
      subst chain
      exact wordCube_nil hL hR (σ 1)
  | a :: W, src, old, chain => by
      obtain ⟨first, rest⟩ := chain
      rw [← first]
      exact WordCube.cons (cube a (old a List.mem_cons_self))
        (wordCube_of_chain σ lp letters cube W _ (fun b hb => old b (List.mem_cons_of_mem a hb)) rest)

end Chain

section Laws

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {dim : ℕ → ℕ} {H : Matrix (Fin q) (Fin q) K}
  {hL hR : Blocks K} {letters : List ℕ}

/-- **The host passage fixes the unit** (Lemma 14.7), the law `hostUnit`. -/
theorem hostPassage_unit_of_magic (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (MR : MagicBlocks dim letters q hR) (lp : ℕ → ℕ × ℕ) :
    ∀ W : Word, (∀ a ∈ W, a.1 ∈ letters) → PathChain lp 1 W → ∀ t s, Valid dim W t → Valid dim W s →
      hostPassage dim H hL hR W t s 1 = if t = s then 1 else 0 :=
  fun _ old _ t s vt vs => hostPassage_one hH hq ML MR old t s vt vs

/-- **The host passage reads the corners of the shore L** (Lemma 14.7), the law `hostReadsP`. -/
theorem hostPassage_readsP_of_magic (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (MR : MagicBlocks dim letters q hR)
    (lp : ℕ → ℕ × ℕ) :
    ∀ W : Word, (∀ a ∈ W, a.1 ∈ letters) → PathChain lp 1 W → ∀ t s, Valid dim W t → Valid dim W s →
      ∀ x : Fin q, hostPassage dim H hL hR W t s (checkerboardRowProjection x) =
        ∑ z : Fin q, wordBlock q hL W z.val x.val t s • checkerboardRowProjection z :=
  fun _ old _ t s _ vs x => hostPassage_rowProjection hH hq MR old t s vs x

/-- **The host passage reads the corners of the shore R** (Lemma 14.7), the law `hostReadsQ`. -/
theorem hostPassage_readsQ_of_magic (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (lp : ℕ → ℕ × ℕ) :
    ∀ W : Word, (∀ a ∈ W, a.1 ∈ letters) → PathChain lp 1 W → ∀ t s, Valid dim W t → Valid dim W s →
      ∀ y : Fin q, hostPassage dim H hL hR W t s (checkerboardColumnProjection H y) =
        ∑ w : Fin q, wordBlock q hR W w.val y.val t s • checkerboardColumnProjection H w :=
  fun _ old _ t s vt _ y => hostPassage_columnProjection hH hq ML old t s vt y

/-- **The host passage is natural for the host product** (Lemma 14.7), the law `hostProduct`:
every oriented letter has the cube of its source path, the crossing at the source `1` being the crossing
of the two shores `s_1` of `H`. -/
theorem hostPassage_product_of_cubes (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (ML : MagicBlocks dim letters q hL)
    (MR : MagicBlocks dim letters q hR) (σ : ℕ → ℕ → ℕ → ℕ → ℕ → K) (hσ : σ 1 = crossingEntry H)
    (lp : ℕ → ℕ × ℕ)
    (cube : ∀ a : Letter, a.1 ∈ letters →
      LetterCube dim q hL hR a (σ (letterPathOf lp a).1) (σ (letterPathOf lp a).2)) :
    ∀ W : Word, (∀ a ∈ W, a.1 ∈ letters) → PathChain lp 1 W → ∀ t s, Valid dim W t → Valid dim W s →
      ∀ M N, hostPassage dim H hL hR W t s (M * N) =
        sumOver dim W (fun m => hostPassage dim H hL hR W t m M * hostPassage dim H hL hR W m s N) := by
  intro W old chain t s vt vs M N
  have c := wordCube_of_chain σ lp letters cube W 1 old chain
  rw [hσ] at c
  exact hostPassage_mul hH hq ML MR old c t s vt vs M N

end Laws

end SymPlGH.Record.Direct
