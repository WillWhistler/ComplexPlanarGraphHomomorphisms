module

public import SymPlGH.Paper.Section14PlusDiscLetterMap

/-!
# Reading the letter map at an entry (Section 14.10, Lemma 14.47)

The letter map `Record.letterMapD'` reads the first root entry covering a letter. Where every root entry covering a
letter gives the same letter of the disc, the map is read at any covering entry (`letterMapD'_eq_of_entry`); for a
local tensor it moves the letters of its leaf interval by the difference of the leaves (`letterMapD'_loc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- The first value of a search is any value, when all values found agree. -/
theorem findSome?_eq_of_agree {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (a : α) (b : β), a ∈ l → f a = some b → (∀ a' ∈ l, ∀ b', f a' = some b' → b' = b) →
      l.findSome? f = some b
  | [], _, _, h, _, _ => by cases h
  | a₀ :: l, a, b, h, hf, hagree => by
      rw [List.findSome?_cons]
      cases h₀ : f a₀ with
      | some b₀ => exact congrArg some (hagree a₀ (List.mem_cons_self) b₀ h₀)
      | none =>
          rcases List.mem_cons.mp h with rfl | h
          · rw [hf] at h₀; cases h₀
          · exact findSome?_eq_of_agree f l a b h hf (fun a' ha' => hagree a' (List.mem_cons_of_mem _ ha'))

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The letter map read at a covering entry**, when all root entries covering the letter agree. -/
theorem letterMapD'_eq_of_entry (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (c : CExpr P.R.signature) {e : LetterEntry} {x y : ℕ × ℕ}
    (he : e ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1) (hy : letterAtEntry (Cat.plusProgram r.program) c extMap e x = some y)
    (hagree : ∀ e' ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1, ∀ y',
      letterAtEntry (Cat.plusProgram r.program) c extMap e' x = some y' → y' = y) :
    Record.letterMapD' Cat K r leg cands ext extMap c x = y := by
  unfold Record.letterMapD'
  rw [findSome?_eq_of_agree _ _ e y he hy hagree]
  rfl

/-- **The letter map at a local tensor**: for a root entry of a local tensor of `n` leaves standing at the leaf `oT` of
`D⁺`, a letter of its leaf interval is moved to the leaf interval at the position of the entry, when all root entries
covering the letter agree. -/
theorem letterMapD'_loc (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (c : CExpr P.R.signature) {pos q : List Step} {w : Word} {oT n : ℕ}
    (he : (pos, w, (q, oT, LetterPart.loc n)) ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1)
    {x : ℕ × ℕ} (hlo : oT ≤ x.1) (hhi : x.1 < oT + n)
    (hagree : ∀ e' ∈ (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1, ∀ y',
      letterAtEntry (Cat.plusProgram r.program) c extMap e' x = some y' → y' = (compressedBase c (pos ++ q) 0 + (x.1 - oT), x.2)) :
    Record.letterMapD' Cat K r leg cands ext extMap c x = (compressedBase c (pos ++ q) 0 + (x.1 - oT), x.2) :=
  letterMapD'_eq_of_entry Cat K r leg cands ext extMap c he
    (by simp [letterAtEntry, hlo, hhi]) hagree

end SymPlGH.Paper.Section14Composite
