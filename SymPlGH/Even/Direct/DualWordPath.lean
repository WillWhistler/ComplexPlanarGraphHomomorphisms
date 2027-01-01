module

public import SymPlGH.Even.Direct.PassageTable
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.StripCat

/-!
# The source path of a dual word

See Theorem 14.1. The source path of the dual word is the reversed path
(`PathSpan.dualWord`), so the dual of a word based at the source one is based at the source one
(`pathChain_dualWord`). The passage of a dual word is the mate of the passage of the word
(`wordBlock_dualWord`, Theorem 14.1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The passage of a dual word is the mate of the passage of the word** (Theorem 14.1): if the
blocks of every dual letter are the mates of those of the letter, then
`h^{W^v}_{j i}(ā, b̄) = h^W_{i j}(b, a)`, `ā` the reversed index list. -/
theorem wordBlock_dualWord {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) :
    ∀ (W : Word), (∀ x ∈ W, ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) →
      ∀ (j i : ℕ) (a b : List ℕ), j < n → i < n → a.length = W.length → b.length = W.length →
        wordBlock n h (WordNode.dualWord W) j i a.reverse b.reverse = wordBlock n h W i j b a
  | [], _, j, i, a, b, _, _, la, lb => by
      have ea : a = [] := List.eq_nil_of_length_eq_zero la
      have eb : b = [] := List.eq_nil_of_length_eq_zero lb
      subst ea; subst eb
      simp only [WordNode.dualWord,List.reverse_nil,List.map_nil,wordBlock]
      by_cases e : j = i
      · simp [e]
      · simp [e,Ne.symm e]
  | x :: W, mate, j, i, a, b, hj, hi, la, lb => by
      obtain ⟨a₀,a',rfl⟩ : ∃ a₀ a', a = a₀ :: a' := by
        cases a with
        | nil => simp at la
        | cons a₀ a' => exact ⟨a₀,a',rfl⟩
      obtain ⟨b₀,b',rfl⟩ : ∃ b₀ b', b = b₀ :: b' := by
        cases b with
        | nil => simp at lb
        | cons b₀ b' => exact ⟨b₀,b',rfl⟩
      simp only [List.length_cons,Nat.add_right_cancel_iff] at la lb
      have dual : WordNode.dualWord (x :: W) = WordNode.dualWord W ++ [(x.1,!x.2)] := by
        simp [WordNode.dualWord]
      rw [dual,List.reverse_cons,List.reverse_cons]
      have lenD : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
      rw [wordBlock_append n h [(x.1,!x.2)] j [a₀] [b₀] (WordNode.dualWord W) i a'.reverse b'.reverse hi
        (by simp [la,lenD]) (by simp [lb,lenD])]
      simp only [wordBlock]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [wordBlock_dualWord n h W (fun y hy => mate y (List.mem_cons_of_mem _ hy)) k.val i a' b' k.isLt hi la lb]
      rw [Finset.sum_eq_single ⟨j,hj⟩ (fun m _ hm => by
        have : j ≠ m.val := fun e => hm (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp only [↓reduceIte,mul_one]
      rw [mate x List.mem_cons_self]
      ring

/-- An index list valid for a word, reversed, is valid for the dual word. -/
theorem valid_dualWord_reverse {dim : ℕ → ℕ} {W : Word} {l : List ℕ} (v : Valid dim W l) :
    Valid dim (WordNode.dualWord W) l.reverse := by
  unfold Valid at *
  simp only [WordNode.dualWord]
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_reverse_iff.mpr v

/-- The source path of a dual letter is the reversed path of the letter. -/
theorem letterPathOf_flip (letterPath : ℕ → ℕ × ℕ) (x : Letter) :
    letterPathOf letterPath (x.1,!x.2) = (letterPathOf letterPath x).swap := by
  obtain ⟨a,b⟩ := x
  cases b <;> simp [letterPathOf]

/-- The source paths of the letters of a word chain from the source `a` to the source `b`. -/
def PathSpan (letterPath : ℕ → ℕ × ℕ) : ℕ → Word → ℕ → Prop
  | a, [], b => a = b
  | a, x :: w, b => (letterPathOf letterPath x).1 = a ∧ PathSpan letterPath (letterPathOf letterPath x).2 w b

/-- A path chain from `a` is a path span from `a` to `1`. -/
theorem pathChain_iff_pathSpan (letterPath : ℕ → ℕ × ℕ) :
    ∀ (a : ℕ) (W : Word), PathChain letterPath a W ↔ PathSpan letterPath a W 1
  | a, [] => Iff.rfl
  | a, x :: W => by
      simp only [PathChain,PathSpan]
      exact and_congr_right fun _ => pathChain_iff_pathSpan letterPath _ W

/-- A path span over a concatenation splits at an intermediate point. -/
theorem pathSpan_append (letterPath : ℕ → ℕ × ℕ) :
    ∀ (a : ℕ) (U V : Word) (b : ℕ),
      PathSpan letterPath a (U ++ V) b ↔ ∃ m, PathSpan letterPath a U m ∧ PathSpan letterPath m V b
  | a, [], V, b => by
      simp only [List.nil_append,PathSpan]
      exact ⟨fun h => ⟨a,rfl,h⟩,fun ⟨m,e,h⟩ => e ▸ h⟩
  | a, x :: U, V, b => by
      simp only [List.cons_append,PathSpan]
      rw [pathSpan_append letterPath _ U V b]
      exact ⟨fun ⟨e,m,h₁,h₂⟩ => ⟨m,⟨e,h₁⟩,h₂⟩,fun ⟨m,⟨e,h₁⟩,h₂⟩ => ⟨e,m,h₁,h₂⟩⟩

/-- **The path of a dual word is the reversed path** (Theorem 14.1). -/
theorem PathSpan.dualWord (letterPath : ℕ → ℕ × ℕ) :
    ∀ (a : ℕ) (W : Word) (b : ℕ), PathSpan letterPath a W b →
      PathSpan letterPath b (WordNode.dualWord W) a
  | a, [], b, h => by
      simp only [PathSpan] at h
      subst h
      simp [WordNode.dualWord,PathSpan]
  | a, x :: W, b, ⟨e,h⟩ => by
      rw [dualWord_cons,pathSpan_append]
      refine ⟨(letterPathOf letterPath x).2,PathSpan.dualWord letterPath _ W b h,?_⟩
      simp only [PathSpan,letterPathOf_flip,Prod.fst_swap,Prod.snd_swap,e,and_self]

/-- **The dual of a word based at the source one is based at the source one** (Theorem 14.1). -/
theorem pathChain_dualWord (letterPath : ℕ → ℕ × ℕ) (W : Word) (based : PathChain letterPath 1 W) :
    PathChain letterPath 1 (WordNode.dualWord W) := by
  rw [pathChain_iff_pathSpan] at based ⊢
  exact PathSpan.dualWord letterPath 1 W 1 based

end SymPlGH.Record.Direct
