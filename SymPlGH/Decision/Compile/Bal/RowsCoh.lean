module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Diagram.WordDecode

/-!
# Literal coherence maps

The coherence maps of a word category have the identity as literal matrix: every word `W` is related to
the right-nested word `canonL` of its letters by a literal expression with the identity as matrix
(`litGen_canon`), in both directions. Used to read a literal expression on any bracketing of the letters
of a listed word (Theorem 43.4: the words of the rows are words of carrier letters).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsCoh

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Diagram

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

local notation "ws" => SymPlGH.Decision.Diagram.wsize nL

/-- The size of a word is the product of the sizes of its letters. -/
theorem wsize_eq_prod : ∀ W : Word (Λ ⊕ κ), ws W = ((wlistL W).map nL).prod
  | .empty => rfl
  | .letter _ => by simp [SymPlGH.Decision.Diagram.wsize, wlistL]
  | .tensor X Y => by
    simp [SymPlGH.Decision.Diagram.wsize, wlistL, wsize_eq_prod X, wsize_eq_prod Y, List.prod_append]

/-- The size of the right-nested word of a list is the product of the letter sizes. -/
theorem wsize_canonL (l : List (Λ ⊕ κ)) : ws (canonL l) = (l.map nL).prod := by
  rw [wsize_eq_prod, wlistL_canonL]

/-- Right-nesting the letters of a word keeps its size. -/
theorem wsize_canon_wlistL (W : Word (Λ ⊕ κ)) : ws (canonL (wlistL W)) = ws W := by
  rw [wsize_canonL, wsize_eq_prod]

variable (nL base) in
/-- A literal coherence map: a literal expression from `X` to `Y` with the identity as matrix, between
words of equal literal size. -/
def Coh (X Y : Word (Λ ⊕ κ)) : Prop := ws X = ws Y ∧ LitGen nL base X Y (fid (ws X))

/-- A literal generator transfers along an equality of matrices. -/
theorem litGen_congr {X Y : Word (Λ ⊕ κ)} {t t' : FM} (h : LitGen nL base X Y t) (e : t = t') :
    LitGen nL base X Y t' := e ▸ h

/-- Coherence maps are closed under composition. -/
theorem Coh.comp {X Y Z : Word (Λ ⊕ κ)} (h₁ : Coh nL base X Y) (h₂ : Coh nL base Y Z) : Coh nL base X Z := by
  refine ⟨h₁.1.trans h₂.1, litGen_congr (LitGen.comp h₁.2 h₂.2) ?_⟩
  rw [← h₁.1, ← h₂.1, ← h₁.1]
  exact fmul_fid_left (boxed_fid _)

/-- Coherence maps are closed under tensor products. -/
theorem Coh.tensor {X Y X' Y' : Word (Λ ⊕ κ)} (h₁ : Coh nL base X Y) (h₂ : Coh nL base X' Y') :
    Coh nL base (.tensor X X') (.tensor Y Y') := by
  refine ⟨by simp [SymPlGH.Decision.Diagram.wsize, h₁.1, h₂.1], litGen_congr (LitGen.tensor h₁.2 h₂.2) ?_⟩
  rw [← h₁.1, ← h₂.1, fkron_fid]
  rfl

/-- Coherence maps are closed under reversal. -/
theorem Coh.symm {X Y : Word (Λ ⊕ κ)} (h : Coh nL base X Y) : Coh nL base Y X := by
  refine ⟨h.1.symm, litGen_congr (LitGen.adjoint h.2) ?_⟩
  rw [← h.1, fadj_fid]

/-- Every word is coherently related to itself. -/
theorem Coh.refl (X : Word (Λ ⊕ κ)) : Coh nL base X X := ⟨rfl, LitGen.id X⟩

/-- The identification of a tensor of canonical words with the canonical word of the append is
    coherent. -/
theorem coh_append : ∀ l₁ l₂ : List (Λ ⊕ κ),
    Coh nL base (.tensor (canonL l₁) (canonL l₂)) (canonL (l₁ ++ l₂))
  | [], l₂ => ⟨by simp [SymPlGH.Decision.Diagram.wsize, canonL], litGen_congr (LitGen.lunitor _)
      (by simp [SymPlGH.Decision.Diagram.wsize, canonL])⟩
  | [a], [] => ⟨by simp [SymPlGH.Decision.Diagram.wsize, canonL], litGen_congr (LitGen.runitor _)
      (by simp [SymPlGH.Decision.Diagram.wsize, canonL])⟩
  | [a], b :: l => Coh.refl _
  | a :: b :: l, l₂ => by
    have h1 : Coh nL base (.tensor (canonL (a :: b :: l)) (canonL l₂))
        (.tensor (.letter a) (.tensor (canonL (b :: l)) (canonL l₂))) :=
      ⟨by simp [SymPlGH.Decision.Diagram.wsize, canonL, Nat.mul_assoc],
        litGen_congr (LitGen.assoc _ _ _) (by simp [SymPlGH.Decision.Diagram.wsize, canonL, Nat.mul_assoc])⟩
    have h2 := Coh.tensor (Coh.refl (nL := nL) (base := base) (.letter a)) (coh_append (b :: l) l₂)
    exact h1.comp h2

/-- **Every word is coherently the right-nested word of its letters.** -/
theorem litGen_canon : ∀ W : Word (Λ ⊕ κ), Coh nL base W (canonL (wlistL W))
  | .empty => Coh.refl _
  | .letter _ => Coh.refl _
  | .tensor X Y => (Coh.tensor (litGen_canon X) (litGen_canon Y)).comp (coh_append _ _)

/-- Two words with the same letters are coherent. -/
theorem coh_of_wlistL {X Y : Word (Λ ⊕ κ)} (h : wlistL X = wlistL Y) : Coh nL base X Y :=
  (litGen_canon X).comp (h ▸ (litGen_canon Y).symm)

end SymPlGH.Decision.Compile.Bal.RowsCoh
