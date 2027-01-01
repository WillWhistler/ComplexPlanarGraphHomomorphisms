module

public import SymPlGH.Even.Direct.IslandEnlargedProgram
public import SymPlGH.Even.Direct.Seed.SeedWords

/-!
# The decoder words of the island programs

Lemma 14.23 (the words of an owner are written by its program) and Lemma 14.37 (the decoder ending a
branch of an island tree, read at its output beside the strand on its leg).

A word of two ports read forwards is written by three crossing nodes: the empty word, the concatenation of the second
port with it, and the concatenation of the first port with that (`crossNodes_pair`). The decoder word `Z [A]` of a
graft is the word of the ports `[(input, false), (ℓ, false)]` of its branch (`islandLists_decWord`), so the node at its
address is the concatenation of the input ribbon with the node just before it, whose word is the strand word read on
the leg ribbon `ℓ` (`islandProgram_decWord`). The enlarged program writes its words after the plain ones
(`islandProgramE_decWord`). Hence the target of the decoder of a graft is written as a word followed by the one letter
of the strand (`islandProgramE_decWord_cat`): the shape asked of a decoder at its words (`RouteCoupons.IslandDecOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The crossing nodes of a word of two ports read forwards.** -/
theorem crossNodes_pair (addr : ℕ → ℕ) (n e₁ e₂ : ℕ) :
    crossNodes addr n [(e₁, false), (e₂, false)] = [.empty, .cat (addr e₂) n, .cat (addr e₁) (n + 1)] := by
  simp [crossNodes]

/-- **The written words of a sequence of port lists split at the nodes of the word `k`.** -/
theorem crossNodesSeq_split (addr : ℕ → ℕ) :
    ∀ (ξs : List (List (ℕ × Bool))) (ws : WordProgram) (k : ℕ) (ξ : List (ℕ × Bool)), ξs[k]? = some ξ →
      ∃ ws' rest, ws ++ crossNodesSeq addr ws.length ξs = ws' ++ crossNodes addr ws'.length ξ ++ rest ∧
        crossSeqAddress addr ws.length ξs k = crossAddress addr ws'.length ξ ∧ ws.length ≤ ws'.length ∧
        ∃ mid, ws' = ws ++ mid
  | [], _, k, ξ, hk => by simp at hk
  | ξ' :: ξs, ws, 0, ξ, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨ws, crossNodesSeq addr (ws.length + (crossNodes addr ws.length ξ').length) ξs,
        by simp [crossNodesSeq, List.append_assoc], by simp [crossSeqAddress], le_rfl, [], by simp⟩
  | ξ' :: ξs, ws, k + 1, ξ, hk => by
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨ws', rest, h1, h2, h3, mid, h4⟩ := crossNodesSeq_split addr ξs (ws ++ crossNodes addr ws.length ξ') k ξ hk
      refine ⟨ws', rest, ?_, ?_, ?_, crossNodes addr ws.length ξ' ++ mid, by rw [h4, List.append_assoc]⟩
      · simp only [crossNodesSeq]
        rw [← List.append_assoc, ← h1, List.length_append]
      · simp only [crossSeqAddress]
        rw [← h2, List.length_append]
      · simp only [List.length_append] at h3
        omega

/-- **The node at the address of a word of two ports read forwards** is the concatenation of the first port with the
node just before it. -/
theorem getD_crossNodesSeq_pair (addr : ℕ → ℕ) (ξs : List (List (ℕ × Bool))) (ws : WordProgram) (k e₁ e₂ : ℕ)
    (hk : ξs[k]? = some [(e₁, false), (e₂, false)]) :
    (ws ++ crossNodesSeq addr ws.length ξs).getD (crossSeqAddress addr ws.length ξs k) .empty =
      .cat (addr e₁) (crossSeqAddress addr ws.length ξs k - 1) := by
  obtain ⟨ws', rest, h1, h2, -, -⟩ := crossNodesSeq_split addr ξs ws k _ hk
  rw [h1, h2, crossAddress, crossNodes_pair]
  simp [List.getD_eq_getElem?_getD]

/-- **The word just before a word of two ports read forwards** is the word of its second port. -/
theorem word_crossNodesSeq_pair_prev (addr : ℕ → ℕ) (ξs : List (List (ℕ × Bool))) (ws : WordProgram) (k e₁ e₂ : ℕ)
    (hk : ξs[k]? = some [(e₁, false), (e₂, false)]) (he : addr e₂ < ws.length) :
    (ws ++ crossNodesSeq addr ws.length ξs).word (crossSeqAddress addr ws.length ξs k - 1) = ws.word (addr e₂) := by
  obtain ⟨ws', rest, h1, h2, h3, mid, h4⟩ := crossNodesSeq_split addr ξs ws k _ hk
  rw [h1, h2, crossAddress, crossNodes_pair]
  have e : ws' ++ [WordNode.empty, .cat (addr e₂) ws'.length, .cat (addr e₁) (ws'.length + 1)] ++ rest =
      (((ws' ++ [WordNode.empty]) ++ [.cat (addr e₂) ws'.length]) ++ [.cat (addr e₁) (ws'.length + 1)]) ++ rest := by
    simp
  have hn : ws'.length + 3 - 1 - 1 = (ws' ++ [WordNode.empty]).length := by simp
  rw [e, List.length_cons, List.length_cons, List.length_singleton, hn,
    WordProgram.word_append _ _ (by simp), WordProgram.word_append _ _ (by simp), word_snoc]
  simp only [WordNode.read]
  rw [WordProgram.word_append _ _ (by omega), word_snoc]
  simp only [WordNode.read, List.append_nil]
  rw [h4, WordProgram.word_append _ _ he]

/-- **The decoder word of a graft is the word of the ports `[(input, false), (ℓ, false)]`** of its branch
(Section 14): the input word `Z` followed by the strand on the leg ribbon `ℓ`. -/
theorem islandLists_decWord (ℓ : ℕ) (t : RootTree) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g) :
    (islandLists ℓ t)[10 + graftOffset ℓ t.grafts j + 4 * graftLength t.grafts j]? =
      some [(g.input, false), (ℓ, false)] := by
  have hlen : graftLength t.grafts j = g.links.length := by simp [graftLength, hj]
  rw [hlen, islandLists_branch ℓ t j g hj _ (by omega)]
  exact (branchLists_dec ℓ g.input g.links).1

/-- **The decoder word of a graft at the island program** (Lemmas 14.23 and 14.37): the node at its address is the
concatenation of the input ribbon with the node just before it, whose word is the word of the leg ribbon `ℓ`; both are
read before the decoder word, which lies in the program. -/
theorem islandProgram_decWord (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (j : ℕ)
    (g : GraftedDecoder) (hj : t.grafts[j]? = some g) (hin : addr g.input < ws.length) (hℓ : addr ℓ < ws.length) :
    (ws ++ islandProgram addr ws.length N ℓ t).getD ((treeAddrs addr ws.length ℓ t).decWord j) .empty =
        .cat (addr g.input) ((treeAddrs addr ws.length ℓ t).decWord j - 1) ∧
      addr g.input < (treeAddrs addr ws.length ℓ t).decWord j ∧
      (treeAddrs addr ws.length ℓ t).decWord j - 1 < (treeAddrs addr ws.length ℓ t).decWord j ∧
      (treeAddrs addr ws.length ℓ t).decWord j < (ws ++ islandProgram addr ws.length N ℓ t).length ∧
      (ws ++ islandProgram addr ws.length N ℓ t).word ((treeAddrs addr ws.length ℓ t).decWord j - 1) =
        ws.word (addr ℓ) := by
  have hi := islandLists_decWord ℓ t j g hj
  have hlt := crossSeqAddress_lt addr (ws.length + 2) (islandLists ℓ t) _ (List.getElem?_eq_some_iff.mp hi).1
  have hd : (treeAddrs addr ws.length ℓ t).decWord j =
      crossSeqAddress addr (ws.length + 2) (islandLists ℓ t)
        (10 + graftOffset ℓ t.grafts j + 4 * graftLength t.grafts j) := rfl
  rw [hd, islandProgram_eq ws addr N ℓ t]
  generalize hws₀ : ws ++ [WordNode.letter N false, WordNode.dual ws.length] = ws₀
  have l₀ : ws₀.length = ws.length + 2 := by rw [← hws₀]; simp
  have key := getD_crossNodesSeq_pair addr (islandLists ℓ t) ws₀ _ g.input ℓ hi
  have key' := word_crossNodesSeq_pair_prev addr (islandLists ℓ t) ws₀ _ g.input ℓ hi (by rw [l₀]; omega)
  rw [l₀] at key key'
  have hlt' : crossSeqAddress addr (ws.length + 2) (islandLists ℓ t)
      (10 + graftOffset ℓ t.grafts j + 4 * graftLength t.grafts j) <
        (ws₀ ++ crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)).length := by
    rw [List.length_append, l₀]
    exact hlt.2
  refine ⟨?_, by omega, by omega, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ hlt']
    exact key
  · rw [List.length_append, List.length_singleton]
    omega
  · rw [WordProgram.word_append _ _ (by omega), key', ← hws₀, WordProgram.word_append _ _ hℓ]

/-- **The decoder word of a graft at the enlarged island program** (Lemma 14.37): the enlarged program writes its
words after those of the plain one, so the node at the decoder word and the word just before it are those of the plain
program. -/
theorem islandProgramE_decWord (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (j : ℕ)
    (g : GraftedDecoder) (hj : t.grafts[j]? = some g) (hin : addr g.input < ws.length) (hℓ : addr ℓ < ws.length) :
    (ws ++ islandProgramE addr ws.length N ℓ t).getD ((treeAddrs addr ws.length ℓ t).decWord j) .empty =
        .cat (addr g.input) ((treeAddrs addr ws.length ℓ t).decWord j - 1) ∧
      addr g.input < (treeAddrs addr ws.length ℓ t).decWord j ∧
      (treeAddrs addr ws.length ℓ t).decWord j - 1 < (treeAddrs addr ws.length ℓ t).decWord j ∧
      (ws ++ islandProgramE addr ws.length N ℓ t).word ((treeAddrs addr ws.length ℓ t).decWord j - 1) =
        ws.word (addr ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := islandProgram_decWord ws addr N ℓ t j g hj hin hℓ
  refine ⟨?_, h2, h3, ?_⟩
  · rw [islandProgramE_eq ws addr N ℓ t, List.getD_append _ _ _ _ h4]
    exact h1
  · rw [islandProgramE_word_plain ws addr N ℓ t (by omega)]
    exact h5

/-- **The target of the decoder of a graft is a word followed by the one letter of the strand** (Lemma 14.37): at the
enlarged island program, with the ribbons of the tree read at their addresses and the strand `A` on the leg ribbon `ℓ`,
the node at the decoder word is the concatenation of two earlier nodes, the second of word `[(A, false)]`. This is the
shape asked of a decoder at its words (`RouteCoupons.IslandDecOK`). -/
theorem islandProgramE_decWord_cat (ws : WordProgram) (word : ℕ → Word) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree)
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hA : word ℓ = [(A, false)]) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g) :
    ∃ c r, (ws ++ islandProgramE addr ws.length N ℓ t).getD ((treeAddrs addr ws.length ℓ t).decWord j) .empty =
        .cat c r ∧ c < (treeAddrs addr ws.length ℓ t).decWord j ∧ r < (treeAddrs addr ws.length ℓ t).decWord j ∧
      (ws ++ islandProgramE addr ws.length N ℓ t).word r = [(A, false)] := by
  have hmem : [(g.input, false), (ℓ, false)] ∈ islandLists ℓ t :=
    List.mem_of_getElem? (islandLists_decWord ℓ t j g hj)
  obtain ⟨hin, -⟩ := good _ hmem g.input (by simp)
  obtain ⟨hℓ, hw⟩ := good _ hmem ℓ (by simp)
  obtain ⟨h1, h2, h3, h5⟩ := islandProgramE_decWord ws addr N ℓ t j g hj hin hℓ
  exact ⟨_, _, h1, h2, h3, by rw [h5, hw, hA]⟩

end SymPlGH.Record.Direct
