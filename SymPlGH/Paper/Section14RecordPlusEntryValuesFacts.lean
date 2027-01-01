module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansPasses

/-!
# Two facts of the decorated program and of the tables of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

* `deco_word_eq_addr`: in the decorated program of the strings, the decoration of a decoration node is its own address
  (`decoFlat`), and so in the decorated program of the expansion (`plusDeco_deco`).
* `plusTable_letters`: a table of `D⁺` passing its letter `j` (`plusPasses`) continues the same letter: the letter `j`
  of its target is the letter `j - 1` of its source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

section Deco

variable (wl : ℕ → Word)

theorem spellD_deco (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word) (m h a : ℕ), (spellD L b w)[m]? = some (.deco h a) →
    h = b + m
  | [], m, h, a, hm => by
      cases m with
      | zero => simp [spellD] at hm
      | succ m => simp [spellD] at hm
  | x :: w, m, h, a, hm => by
      simp only [spellD] at hm
      have hl := length_spellD L b w
      by_cases h1 : m < (spellD L b w).length
      · rw [List.getElem?_append_left h1] at hm
        exact spellD_deco L b w m h a hm
      · rw [List.getElem?_append_right (by omega), hl] at hm
        rcases hq : m - (3 * w.length + 1) with _ | _ | _ | q <;> rw [hq] at hm <;> simp at hm
        obtain ⟨rfl, -⟩ := hm
        omega

theorem blockD_deco (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) :
    ∀ (n : WordNode ℕ ℕ) (m h a : ℕ), (blockD wl lab A b i n)[m]? = some (.deco h a) → h = b + m
  | .empty, m, h, a, hm => by
      cases m with
      | zero => simp [blockD] at hm
      | succ m => simp [blockD] at hm
  | .letter c o, m, h, a, hm => spellD_deco _ b _ m h a hm
  | .cat l r, m, h, a, hm => by
      rcases m with _ | _ | _ | m <;> simp [blockD] at hm <;> omega
  | .dual j, m, h, a, hm => by
      rcases m with _ | _ | m <;> simp [blockD] at hm <;> omega

theorem blocksFrom_deco (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (ws : WordProgram) (b i m h a : ℕ), (blocksFrom wl lab A b i ws)[m]? = some (.deco h a) → h = b + m
  | [], b, i, m, h, a, hm => by simp [blocksFrom] at hm
  | n :: ws, b, i, m, h, a, hm => by
      simp only [blocksFrom] at hm
      have hl := length_blockD wl lab A b i n
      by_cases h1 : m < (blockD wl lab A b i n).length
      · rw [List.getElem?_append_left h1] at hm
        exact blockD_deco wl lab A b i n m h a hm
      · rw [List.getElem?_append_right (by omega), hl] at hm
        have := blocksFrom_deco lab A ws _ _ _ h a hm
        rw [hl] at h1
        omega

/-- **The decoration of a decoration node of the decorated program of the strings is its own address.** -/
theorem decoFlat_deco (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) {m h a : ℕ}
    (hm : (decoFlat wl lab ws)[m]? = some (.deco h a)) : h = m := by
  unfold decoFlat at hm
  cases m with
  | zero => simp at hm
  | succ m =>
      simp only [List.getElem?_cons_succ] at hm
      have := blocksFrom_deco wl lab _ ws 1 0 m h a hm
      omega

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The decoration of a decoration node of the decorated program of the expansion is its own address**: the nodes
after the strings carry no decoration. -/
theorem plusDeco_deco (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) {m h a : ℕ}
    (hm : (plusDeco Cat wl lab ws)[m]? = some (.deco h a)) : h = m ∧ m < (decoFlat wl lab ws).length := by
  unfold plusDeco at hm
  by_cases h1 : m < (decoFlat wl lab ws).length
  · rw [List.getElem?_append_left h1] at hm
    exact ⟨decoFlat_deco wl lab ws hm, h1⟩
  · rw [List.getElem?_append_right (by omega)] at hm
    simp only [liftWords, List.getElem?_map] at hm
    obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp hm
    cases n <;> simp [liftWordNode] at hn

end Deco

section Tables

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **A table of `D⁺` passing its letter `j` continues the same letter**: the letter `j` of its target is the letter
`j - 1` of its source. -/
theorem plusTable_letters (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    {o l : ℕ} {s t : ℕ × Bool} (hl : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) {j : ℕ}
    (hp : plusPasses (Record.tws Cat K r) l s t j) (hj : j < (portWordAt (Record.tws Cat K r) t).length) :
    (portWordAt (Record.tws Cat K r) t)[j]? = (portWordAt (Record.tws Cat K r) s)[j - 1]? := by
  obtain ⟨hj0, hc⟩ := hp
  rcases blk_table (Record.plusTagged_blk htr r hcov) 0 hl with hg | ⟨a, -, rfl, rfl⟩
  · exact ((crossShape_letters (goodTable_shape hg hn0)).2.2 j hj0 hj).2
  · exfalso
    unfold tableCont at hc
    simp at hc
    omega

end Tables

section Cat

variable (wl : ℕ → Word)

theorem spellD_cat (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word) (m x y : ℕ), (spellD L b w)[m]? = some (.cat x y) →
    y < b + m
  | [], m, x, y, hm => by
      cases m with
      | zero => simp [spellD] at hm
      | succ m => simp [spellD] at hm
  | z :: w, m, x, y, hm => by
      simp only [spellD] at hm
      have hl := length_spellD L b w
      by_cases h1 : m < (spellD L b w).length
      · rw [List.getElem?_append_left h1] at hm
        exact spellD_cat L b w m x y hm
      · rw [List.getElem?_append_right (by omega), hl] at hm
        rcases hq : m - (3 * w.length + 1) with _ | _ | _ | q <;> rw [hq] at hm <;> simp at hm
        obtain ⟨-, rfl⟩ := hm
        omega

theorem blockD_cat (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) :
    ∀ (n : WordNode ℕ ℕ) (m x y : ℕ), (blockD wl lab A b i n)[m]? = some (.cat x y) → y < b + m
  | .empty, m, x, y, hm => by
      cases m with
      | zero => simp [blockD] at hm
      | succ m => simp [blockD] at hm
  | .letter c o, m, x, y, hm => spellD_cat _ b _ m x y hm
  | .cat l r, m, x, y, hm => by
      rcases m with _ | _ | _ | m <;> simp [blockD] at hm <;> omega
  | .dual j, m, x, y, hm => by
      rcases m with _ | _ | m <;> simp [blockD] at hm

theorem blocksFrom_cat (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (ws : WordProgram) (b i m x y : ℕ), (blocksFrom wl lab A b i ws)[m]? = some (.cat x y) → y < b + m
  | [], b, i, m, x, y, hm => by simp [blocksFrom] at hm
  | n :: ws, b, i, m, x, y, hm => by
      simp only [blocksFrom] at hm
      have hl := length_blockD wl lab A b i n
      by_cases h1 : m < (blockD wl lab A b i n).length
      · rw [List.getElem?_append_left h1] at hm
        exact blockD_cat wl lab A b i n m x y hm
      · rw [List.getElem?_append_right (by omega), hl] at hm
        have := blocksFrom_cat lab A ws _ _ _ x y hm
        rw [hl] at h1
        omega

/-- **The second part of a concatenation of the decorated program of the strings is an earlier node**: it is not a
decoration (whose erasure concatenates its child with itself). -/
theorem decoFlat_cat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) {m x y : ℕ}
    (hm : (decoFlat wl lab ws)[m]? = some (.cat x y)) : y < m := by
  unfold decoFlat at hm
  cases m with
  | zero => simp at hm
  | succ m =>
      simp only [List.getElem?_cons_succ] at hm
      have := blocksFrom_cat wl lab _ ws 1 0 m x y hm
      omega

end Cat

end SymPlGH.Paper.Section14Record
