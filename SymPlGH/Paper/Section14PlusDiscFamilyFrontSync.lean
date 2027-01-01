module

public import SymPlGH.Paper.Section14PlusDiscFamilyPairInner
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontSeg

/-! # An occurrence whose left boundary stays fixed when later cups enter on its right -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- Two paths to a child with the same surrounding seams and wraps.
    The second path may pass new groups of cups on its right. -/
inductive FrontSync : Disc W A → List Step → Disc W A → ℕ → Disc W A → List Step → Disc W A → Prop
  | self (d F : Disc W A) : FrontSync d [] d 0 F [] F
  | left {d a b c F J : Disc W A} {P q : List Step} {i : ℕ} {τ : ℕ → ℕ} (p : List W) :
      FrontSync d P J i a q F → DiscInsAt K b c τ →
      FrontSync (cupFrame p d b) (.tens_l :: P) J i (cupFrame p a c) (.tens_l :: q) F
  | right {d b F J : Disc W A} {P q : List Step} {i : ℕ} (p : List W) (a : Disc W A) :
      FrontSync d P J i b q F →
      FrontSync (cupFrame p a d) (.tens_r :: .tens_l :: P) J ((a.front K).length + i)
        (cupFrame p a b) (.tens_r :: .tens_l :: q) F
  | seam {d a F J : Disc W A} {P q : List Step} {i : ℕ} (p : List W) (l : Term W A) :
      FrontSync d P J i a q F → FrontSync (.local p (some l) (.disc d .nil)) (.compR :: .tens_l :: P) J i
        (.local p (some l) (.disc a .nil)) (.compR :: .tens_l :: q) F
  | wrap {d a F J : Disc W A} {P q : List Step} {i : ℕ} (p Y : List W) (l : Term W A) :
      FrontSync d P J i a q F → FrontSync (.wrap p Y l d) (.compR :: .compR :: .tens_r :: .tens_l :: P)
        J (Y.length + i) (.wrap p Y l a) (.compR :: .compR :: .tens_r :: .tens_l :: q) F
  | pad {d a F J : Disc W A} {P q : List Step} {i : ℕ} (p : List W) (b : Disc W A) :
      FrontSync d P J i a q F → CupImg K b →
      FrontSync d P J i (cupFrame p a b) (.tens_l :: q) F

variable {K} {G0 G F0 F : Disc W A} {P0 P : List Step} {i : ℕ}

theorem FrontSync.seg (h : FrontSync K G0 P0 F0 i G P F) : FrontSeg K G P F i := by
  induction h with
  | self => exact .self _
  | left _ _ _ ih | pad _ _ _ _ ih => exact .left _ _ ih
  | right _ _ _ ih => exact .right _ _ ih
  | seam _ _ _ ih => exact .seam _ _ ih
  | wrap _ _ _ _ ih => exact .wrap _ _ _ ih

theorem FrontSeg.sync (h : FrontSeg K G P F i) : FrontSync K G P F i G P F := by
  induction h with
  | self => exact .self _ _
  | left _ _ _ ih => exact .left _ ih (.refl _)
  | right _ _ _ ih => exact .right _ _ ih
  | seam _ _ _ ih => exact .seam _ _ ih
  | wrap _ _ _ _ ih => exact .wrap _ _ _ ih

def SyncChange (K : Kinds W A) (G0 : Disc W A) (P0 : List Step) (F0 : Disc W A) (i : ℕ)
    (G : Disc W A) (P : List Step) (F : Disc W A) (n : ℕ) (X : List W) : Prop :=
  (∃ m, InsRoute K G n P F m ∧ FrontSync K G0 P0 F0 i (G.insertCup K n X) P (F.insertCup K m X) ∧
    n = i + m ∧ m < (F.front K).length) ∨
  (InsMiss K G n X P F ∧ FrontSync K G0 P0 F0 i (G.insertCup K n X) (G.insT K n X P) F ∧
    i + (F.front K).length ≤ n)


end SymPlGH.Paper.Section14Composite
