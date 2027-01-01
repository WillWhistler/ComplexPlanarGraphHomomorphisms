module

public import SymPlGH.Paper.Section14PlusDiscNodeInvChild
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRun

/-! # The middle of the front carried through seams, wraps and cups at either end -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- The front of F at path q occupies the interval beginning at i in G. -/
inductive FrontSeg : Disc W A → List Step → Disc W A → ℕ → Prop
  | self (d : Disc W A) : FrontSeg d [] d 0
  | left {a F : Disc W A} {q : List Step} {i : ℕ} (p : List W) (b : Disc W A) :
      FrontSeg a q F i → FrontSeg (cupFrame p a b) (.tens_l :: q) F i
  | right {b F : Disc W A} {q : List Step} {i : ℕ} (p : List W) (a : Disc W A) :
      FrontSeg b q F i → FrontSeg (cupFrame p a b) (.tens_r :: .tens_l :: q) F ((a.front K).length + i)
  | seam {a F : Disc W A} {q : List Step} {i : ℕ} (p : List W) (l : Term W A) :
      FrontSeg a q F i → FrontSeg (.local p (some l) (.disc a .nil)) (.compR :: .tens_l :: q) F i
  | wrap {a F : Disc W A} {q : List Step} {i : ℕ} (p Y : List W) (l : Term W A) :
      FrontSeg a q F i → FrontSeg (.wrap p Y l a)
        (.compR :: .compR :: .tens_r :: .tens_l :: q) F (Y.length + i)

variable {K} {G F J : Disc W A} {P Q : List Step} {i j : ℕ}

theorem FrontSeg.fam (h : FrontSeg K G P F i) : FamDiscAt G P F := by
  induction h with
  | self => exact .self
  | left _ _ _ ih => exact .body (.disc ih)
  | right _ _ _ ih => exact .body (.discR (.disc ih))
  | seam _ _ _ ih => exact .bodyL (.disc ih)
  | wrap _ _ _ _ ih => exact .wrap ih

theorem FrontSeg.bound (h : FrontSeg K G P F i) :
    i + (F.front K).length ≤ (G.front K).length := by
  induction h <;> simp only [cupFrame, Disc.front, Body.front, Nat.zero_add, List.length_append, List.length_nil] <;> omega

theorem FrontSeg.trans (h : FrontSeg K G P F i) (h' : FrontSeg K F Q J j) :
    FrontSeg K G (P ++ Q) J (i + j) := by
  induction h with
  | self => simpa using h'
  | left _ _ _ ih => exact .left _ _ (ih h')
  | right _ _ _ ih => rw [Nat.add_assoc]; exact .right _ _ (ih h')
  | seam _ _ _ ih => exact .seam _ _ (ih h')
  | wrap _ _ _ _ ih => rw [Nat.add_assoc]; exact .wrap _ _ _ (ih h')

/-- Either the insertion enters the child, or its entire front moves together. -/
def FrontChange (K : Kinds W A) (G : Disc W A) (P : List Step) (F : Disc W A) (i n : ℕ) (X : List W) : Prop :=
  (∃ m, InsRoute K G n P F m ∧ FrontSeg K (G.insertCup K n X) P (F.insertCup K m X) i ∧ n = i + m) ∨
    (InsMiss K G n X P F ∧ ∃ i', FrontSeg K (G.insertCup K n X) (G.insT K n X P) F i' ∧
      ∀ j < (F.front K).length, insShift n (2 * X.length) (i + j) = i' + j)

end SymPlGH.Paper.Section14Composite
