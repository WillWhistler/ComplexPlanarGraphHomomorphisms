module

public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.Seed.SeedWords

/-!
# The concatenated word of the crossings in the word program

Lemma 14.23: a writer adds word nodes only by `Cat`
and `Dual`. The concatenated word of the crossings `ξ` (`crossWord`) is written after a word program
of length `n` by one `Dual` node for each crossing `(e, true)`, one `Cat` node for
each crossing and one empty node (`crossNodes`); its address is `crossAddress`. The number of new
nodes is at most `2|ξ| + 1`.

* `crossNodes`, `crossAddress`, `crossNodes_length_le`, `word_crossNodes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The nodes writing the concatenated word of the crossings `ξ` after `n` nodes, each ribbon read
at its address `addr e`. -/
def crossNodes (addr : ℕ → ℕ) : ℕ → List (ℕ × Bool) → WordProgram
  | _, [] => [.empty]
  | n, (e,b) :: ξ =>
      if b then (.dual (addr e) :: crossNodes addr (n + 1) ξ) ++
        [.cat n (n + 1 + (crossNodes addr (n + 1) ξ).length - 1)]
      else crossNodes addr n ξ ++ [.cat (addr e) (n + (crossNodes addr n ξ).length - 1)]

/-- The address of the concatenated word: the last of the new nodes. -/
def crossAddress (addr : ℕ → ℕ) (n : ℕ) (ξ : List (ℕ × Bool)) : ℕ := n + (crossNodes addr n ξ).length - 1

/-- The crossing nodes are nonempty. -/
theorem crossNodes_ne_nil (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξ : List (ℕ × Bool)), (crossNodes addr n ξ).length ≠ 0
  | _, [] => by simp [crossNodes]
  | n, (e,b) :: ξ => by cases b <;> simp [crossNodes]

/-- There are at most two crossing nodes per port plus one. -/
theorem crossNodes_length_le (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξ : List (ℕ × Bool)), (crossNodes addr n ξ).length ≤ 2 * ξ.length + 1
  | _, [] => by simp [crossNodes]
  | n, (e,b) :: ξ => by
      cases b
      · have := crossNodes_length_le addr n ξ
        simp [crossNodes]; omega
      · have := crossNodes_length_le addr (n + 1) ξ
        simp [crossNodes]; omega

/-- **The written word is the concatenated word of the crossings** (Section 14). -/
theorem word_crossNodes (word : ℕ → Word) (addr : ℕ → ℕ) :
    ∀ (ξ : List (ℕ × Bool)) (ws : WordProgram), (∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e) →
      (ws ++ crossNodes addr ws.length ξ).word (crossAddress addr ws.length ξ) = crossWord word ξ
  | [], ws, _ => by
      simp only [crossAddress,crossNodes,List.length_singleton,Nat.add_sub_cancel]
      rw [word_snoc]
      rfl
  | (e,b) :: ξ, ws, good => by
      have ge := good e (by simp)
      have rest : ∀ e' ∈ ξ.map Prod.fst, addr e' < ws.length ∧ ws.word (addr e') = word e' :=
        fun e' he' => good e' (by simp [he'])
      cases b
      · -- a crossing `(e, false)`: the word of `e`
        have ih := word_crossNodes word addr ξ ws rest
        have nz := crossNodes_ne_nil addr ws.length ξ
        set N := crossNodes addr ws.length ξ with hN
        have eq : ws ++ crossNodes addr ws.length ((e,false) :: ξ) = (ws ++ N) ++ [.cat (addr e) (ws.length + N.length - 1)] := by
          simp [crossNodes,hN]
        have addrEq : ws.length + (crossNodes addr ws.length ((e,false) :: ξ)).length - 1 = (ws ++ N).length := by
          simp [crossNodes,← hN]
        rw [crossAddress,eq,addrEq,word_snoc]
        simp only [WordNode.read]
        rw [WordProgram.word_append ws N ge.1,ge.2]
        rw [crossAddress] at ih
        rw [ih]
        simp [crossWord,portWord]
      · -- a crossing `(e, true)`: the dual word of `e`
        set ws₁ := ws ++ [WordNode.dual (addr e)] with h₁
        have len₁ : ws₁.length = ws.length + 1 := by simp [h₁]
        have rest₁ : ∀ e' ∈ ξ.map Prod.fst, addr e' < ws₁.length ∧ ws₁.word (addr e') = word e' := fun e' he' =>
          ⟨by rw [len₁]; exact Nat.lt_succ_of_lt (rest e' he').1,
            by rw [h₁,WordProgram.word_append _ _ (rest e' he').1]; exact (rest e' he').2⟩
        have ih := word_crossNodes word addr ξ ws₁ rest₁
        rw [len₁] at ih
        have nz := crossNodes_ne_nil addr (ws.length + 1) ξ
        set N := crossNodes addr (ws.length + 1) ξ with hN
        have eq : ws ++ crossNodes addr ws.length ((e,true) :: ξ) = (ws₁ ++ N) ++ [.cat ws.length (ws.length + 1 + N.length - 1)] := by
          simp [crossNodes,h₁,hN]
        have addrEq : crossAddress addr ws.length ((e,true) :: ξ) = (ws₁ ++ N).length := by
          simp [crossAddress,crossNodes,len₁,← hN]; omega
        rw [crossAddress] at addrEq ⊢
        rw [eq,show ws.length + (crossNodes addr ws.length ((e,true) :: ξ)).length - 1 = (ws₁ ++ N).length from addrEq,
          word_snoc]
        simp only [WordNode.read]
        have first : (ws₁ ++ N).word ws.length = WordNode.dualWord (word e) := by
          rw [WordProgram.word_append ws₁ N (by rw [len₁]; omega),h₁,word_snoc]
          simp [WordNode.read,ge.2]
        have second : (ws₁ ++ N).word (ws.length + 1 + N.length - 1) = crossWord word ξ := by
          rw [crossAddress] at ih
          exact ih
        rw [first,second]
        simp [crossWord,portWord]

end SymPlGH.Record.Direct
