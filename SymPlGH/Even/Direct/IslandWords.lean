module

public import SymPlGH.Even.Direct.CrossWords

/-!
# The words of an island owner in the word program

Lemma 14.23 (a writer adds word nodes by `Cat` and `Dual`). Every word read by the recipe of an island owner
is the concatenated word of a list of ports of ribbons of the drawing (`crossWord`): the contour word of the tree, the
parts of its strips and decoders, and the strand and its dual read at a leg of the tree. These words are written one
after another (`crossNodesSeq`), each at its address (`crossSeqAddress`, `word_crossNodesSeq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The concatenated words of the port lists `ξs`, written one after another after `n` nodes. -/
def crossNodesSeq (addr : ℕ → ℕ) : ℕ → List (List (ℕ × Bool)) → WordProgram
  | _, [] => []
  | n, ξ :: ξs => crossNodes addr n ξ ++ crossNodesSeq addr (n + (crossNodes addr n ξ).length) ξs

/-- The address of the `k`-th written word. -/
def crossSeqAddress (addr : ℕ → ℕ) : ℕ → List (List (ℕ × Bool)) → ℕ → ℕ
  | _, [], _ => 0
  | n, ξ :: _, 0 => crossAddress addr n ξ
  | n, ξ :: ξs, k + 1 => crossSeqAddress addr (n + (crossNodes addr n ξ).length) ξs k

/-- The written words lie in the new nodes. -/
theorem crossSeqAddress_lt (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ), k < ξs.length →
    n ≤ crossSeqAddress addr n ξs k ∧ crossSeqAddress addr n ξs k < n + (crossNodesSeq addr n ξs).length
  | _, [], k, hk => absurd hk (Nat.not_lt_zero k)
  | n, ξ :: ξs, 0, _ => by
      have := crossNodes_ne_nil addr n ξ
      simp only [crossSeqAddress,crossAddress,crossNodesSeq,List.length_append]
      omega
  | n, ξ :: ξs, k + 1, hk => by
      have ih := crossSeqAddress_lt addr (n + (crossNodes addr n ξ).length) ξs k (by simpa using hk)
      simp only [crossSeqAddress,crossNodesSeq,List.length_append]
      omega

/-- **The written words are the concatenated words of the port lists** (Section 14). -/
theorem word_crossNodesSeq (word : ℕ → Word) (addr : ℕ → ℕ) :
    ∀ (ξs : List (List (ℕ × Bool))) (ws : WordProgram),
      (∀ ξ ∈ ξs, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e) →
      ∀ (k : ℕ) (ξ : List (ℕ × Bool)), ξs[k]? = some ξ →
        (ws ++ crossNodesSeq addr ws.length ξs).word (crossSeqAddress addr ws.length ξs k) = crossWord word ξ
  | [], _, _, k, ξ, hk => by simp at hk
  | ξ' :: ξs, ws, good, 0, ξ, hk => by
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hk
      subst hk
      have nz := crossNodes_ne_nil addr ws.length ξ'
      simp only [crossNodesSeq,crossSeqAddress]
      rw [← List.append_assoc,WordProgram.word_append]
      · exact word_crossNodes word addr ξ' ws (good ξ' List.mem_cons_self)
      · simp only [crossAddress,List.length_append]
        omega
  | ξ' :: ξs, ws, good, k + 1, ξ, hk => by
      simp only [List.getElem?_cons_succ] at hk
      simp only [crossNodesSeq,crossSeqAddress]
      set ws' := ws ++ crossNodes addr ws.length ξ' with hws'
      have len : ws'.length = ws.length + (crossNodes addr ws.length ξ').length := by simp [hws']
      have good' : ∀ ξ'' ∈ ξs, ∀ e ∈ ξ''.map Prod.fst, addr e < ws'.length ∧ ws'.word (addr e) = word e := by
        intro ξ'' hξ'' e he
        obtain ⟨lt,w⟩ := good ξ'' (List.mem_cons_of_mem _ hξ'') e he
        exact ⟨by rw [len]; omega,by rw [hws',WordProgram.word_append _ _ lt]; exact w⟩
      rw [← List.append_assoc,← len]
      exact word_crossNodesSeq word addr ξs ws' good' k ξ hk

end SymPlGH.Record.Direct
