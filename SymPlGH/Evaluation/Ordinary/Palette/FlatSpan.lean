module

public import SymPlGH.Evaluation.Ordinary.Palette.LibRep
public import SymPlGH.Evaluation.Symmetric.Extension
public import SymPlGH.Evaluation.Structural.CodeAlphabet
public import SymPlGH.Decision.Spaces.Symmetric

/-!
# Reading a generated map between words with the same flat ports

Lemma 17.7 (the coupons of the palette are read between words of
the strand with the same ports). In the code alphabet with any extras, the reindexing of two words
with the same number of flat ports that keeps the order of the ports is generated
(`flatEquiv_mem`): every word is joined to its right-nested normal form by associators and unitors.
So a generated map read between two other words with the same flat ports is generated
(`retype_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Parity

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {E : Word Unit → Word Unit → Type} {t : ∀ {X Y : Word Unit}, E X Y → Mat (codeAlphabet D PK).dim X Y}

local notation "F" => extendAlphabet (codeAlphabet D PK) E t
local notation "I[" X "]" => Index (fun _ : Unit => n) X

/-- A reindexing of two words that keeps the order of the flat ports. -/
def FlatPres {X Y : Word Unit} (h : wlen X = wlen Y) (e : I[X] ≃ I[Y]) : Prop :=
  ∀ x, flat n Y (e x) = flat n X x ∘ Fin.cast h.symm

/-- An equivalence of word indices preserving the flat ports is unique. -/
theorem flatPres_unique {X Y : Word Unit} {h : wlen X = wlen Y} {e e' : I[X] ≃ I[Y]}
    (he : FlatPres h e) (he' : FlatPres h e') : e = e' := by
  ext x
  exact (flat n Y).injective ((he x).trans (he' x).symm)

/-- The right-nested normal word of `k` letters. -/
def normW : ℕ → Word Unit
  | 0 => .empty
  | k + 1 => .tensor (.letter ()) (normW k)

/-- Appending two tuples commutes with casting their lengths. -/
theorem append_cast {α : Type} {m m' k k' : ℕ} (h₁ : m = m') (h₂ : k = k') (a : Fin m → α) (b : Fin k → α) :
    Fin.append (a ∘ Fin.cast h₁.symm) (b ∘ Fin.cast h₂.symm) =
      Fin.append a b ∘ Fin.cast (by rw [h₁, h₂]) := by
  subst h₁ h₂
  funext i
  simp

/-- Flat-port-preserving equivalences compose. -/
theorem flatPres_trans {X Y Z : Word Unit} {h₁ : wlen X = wlen Y} {h₂ : wlen Y = wlen Z}
    {e : I[X] ≃ I[Y]} {f : I[Y] ≃ I[Z]} (he : FlatPres h₁ e) (hf : FlatPres h₂ f) :
    FlatPres (h₁.trans h₂) (e.trans f) := fun x => by
  rw [Equiv.trans_apply, hf, he]
  funext i
  rfl

/-- The inverse of a flat-port-preserving equivalence preserves flat ports. -/
theorem flatPres_symm {X Y : Word Unit} {h : wlen X = wlen Y} {e : I[X] ≃ I[Y]} (he : FlatPres h e) :
    FlatPres h.symm e.symm := fun y => by
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Equiv.symm_apply_apply, he]
  funext i
  simp

/-- Products of flat-port-preserving equivalences preserve flat ports. -/
theorem flatPres_prod {X X' Y Y' : Word Unit} {h₁ : wlen X = wlen X'} {h₂ : wlen Y = wlen Y'}
    {e : I[X] ≃ I[X']} {f : I[Y] ≃ I[Y']} (he : FlatPres h₁ e) (hf : FlatPres h₂ f) :
    FlatPres (X := .tensor X Y) (Y := .tensor X' Y') (by change wlen X + wlen Y = wlen X' + wlen Y'; rw [h₁, h₂])
      (e.prodCongr f) := fun ⟨x, y⟩ => by
  change Fin.append (flat n X' (e x)) (flat n Y' (f y)) = Fin.append (flat n X x) (flat n Y y) ∘ _
  rw [he, hf, append_cast h₁ h₂]
  rfl

/-- The associativity equivalence preserves flat ports. -/
theorem flatPres_assoc (X Y Z : Word Unit) :
    FlatPres (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z)) (Nat.add_assoc _ _ _)
      (Equiv.prodAssoc I[X] I[Y] I[Z]) := fun x => by
  have h := flat_assoc n X Y Z (flat n (.tensor (.tensor X Y) Z) x)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The left unit equivalence preserves flat ports. -/
theorem flatPres_unitL (X : Word Unit) :
    FlatPres (X := .tensor .empty X) (Y := X) (Nat.zero_add _) (Equiv.uniqueProd I[X] Unit) := fun x => by
  have h := flat_unitL n X (flat n (.tensor .empty X) x)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The right unit equivalence preserves flat ports. -/
theorem flatPres_unitR (X : Word Unit) :
    FlatPres (X := .tensor X .empty) (Y := X) (Nat.add_zero _) (Equiv.prodUnique I[X] Unit) := fun x => by
  have h := flat_unitR n X (flat n (.tensor X .empty) x)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The identity preserves flat ports. -/
theorem flatPres_refl (X : Word Unit) : FlatPres rfl (Equiv.refl I[X]) := fun x => by
  funext i
  rfl

/-- A flat-preserving reindexing with a generated matrix. -/
def FlatGen (X Y : Word Unit) : Prop :=
  ∃ (h : wlen X = wlen Y) (e : I[X] ≃ I[Y]), FlatPres h e ∧ ofEquiv e ∈ (F).homSpan X Y

/-- Flat generated maps compose. -/
theorem flatGen_trans {X Y Z : Word Unit} (h₁ : FlatGen (D := D) (PK := PK) (E := E) (t := t) X Y)
    (h₂ : FlatGen (D := D) (PK := PK) (E := E) (t := t) Y Z) :
    FlatGen (D := D) (PK := PK) (E := E) (t := t) X Z := by
  obtain ⟨h, e, he, me⟩ := h₁
  obtain ⟨h', f, hf, mf⟩ := h₂
  exact ⟨h.trans h', e.trans f, flatPres_trans he hf, (F).ofEquiv_mem_trans me mf⟩

/-- The inverse of a flat generated map is flat generated. -/
theorem flatGen_symm {X Y : Word Unit} (h₁ : FlatGen (D := D) (PK := PK) (E := E) (t := t) X Y) :
    FlatGen (D := D) (PK := PK) (E := E) (t := t) Y X := by
  obtain ⟨h, e, he, me⟩ := h₁
  exact ⟨h.symm, e.symm, flatPres_symm he, (F).ofEquiv_mem_symm me⟩

/-- Kronecker products of flat generated maps are flat generated. -/
theorem flatGen_prod {X X' Y Y' : Word Unit} (h₁ : FlatGen (D := D) (PK := PK) (E := E) (t := t) X X')
    (h₂ : FlatGen (D := D) (PK := PK) (E := E) (t := t) Y Y') :
    FlatGen (D := D) (PK := PK) (E := E) (t := t) (.tensor X Y) (.tensor X' Y') := by
  obtain ⟨h, e, he, me⟩ := h₁
  obtain ⟨h', f, hf, mf⟩ := h₂
  exact ⟨_, e.prodCongr f, flatPres_prod he hf, (F).ofEquiv_mem_prod me mf⟩

/-- The identity is flat generated. -/
theorem flatGen_refl (X : Word Unit) : FlatGen (D := D) (PK := PK) (E := E) (t := t) X X :=
  ⟨rfl, Equiv.refl _, flatPres_refl X, (F).ofEquiv_refl_mem X⟩

/-- Normal words of equal lengths are related by a flat generated map. -/
theorem flatGen_normW_eq {k k' : ℕ} (h : k = k') :
    FlatGen (D := D) (PK := PK) (E := E) (t := t) (normW k) (normW k') := by
  subst h
  exact flatGen_refl _

/-- Two normal words concatenate to a normal word. -/
theorem flatGen_concat : ∀ a b : ℕ,
    FlatGen (D := D) (PK := PK) (E := E) (t := t) (.tensor (normW a) (normW b)) (normW (a + b))
  | 0, b => flatGen_trans ⟨_, _, flatPres_unitL _, (F).unitL_mem _⟩ (flatGen_normW_eq (Nat.zero_add b).symm)
  | a + 1, b => flatGen_trans ⟨_, _, flatPres_assoc _ _ _, (F).assoc_mem _ _ _⟩
      (flatGen_trans (flatGen_prod (flatGen_refl (.letter ())) (flatGen_concat a b))
        (flatGen_normW_eq (Nat.succ_add a b).symm))

/-- **Every word is joined to its normal word** by a generated flat-preserving reindexing. -/
theorem flatGen_normW : ∀ X : Word Unit, FlatGen (D := D) (PK := PK) (E := E) (t := t) X (normW (wlen X))
  | .empty => flatGen_refl _
  | .letter _ => flatGen_symm ⟨_, _, flatPres_unitR _, (F).unitR_mem _⟩
  | .tensor X Y => flatGen_trans (flatGen_prod (flatGen_normW X) (flatGen_normW Y))
      (flatGen_concat (wlen X) (wlen Y))

/-- **A flat-preserving reindexing is generated.** -/
theorem flatPres_mem {X Y : Word Unit} {h : wlen X = wlen Y} {e : I[X] ≃ I[Y]} (he : FlatPres h e) :
    ofEquiv e ∈ (F).homSpan X Y := by
  obtain ⟨h', f, hf, mf⟩ := flatGen_trans (flatGen_normW (D := D) (PK := PK) (E := E) (t := t) X)
    (flatGen_trans (flatGen_normW_eq h) (flatGen_symm (flatGen_normW Y)))
  rw [flatPres_unique he hf]
  exact mf

/-- The reindexing of a word by the flat ports of another word with the same number of ports. -/
def flatEquiv {X X' : Word Unit} (h : wlen X' = wlen X) : I[X'] ≃ I[X] :=
  ((flat n X').trans ((finCongr h).arrowCongr (Equiv.refl (Fin n)))).trans (flat n X).symm

/-- The flat equivalence between words of equal lengths preserves flat ports. -/
theorem flatEquiv_pres {X X' : Word Unit} (h : wlen X' = wlen X) : FlatPres h (flatEquiv (n := n) h) := fun x => by
  simp only [flatEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  funext i
  simp [Equiv.arrowCongr_apply]

/-- Retyping a matrix is conjugating by the flat equivalences. -/
theorem retype_eq_ofEquiv {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    (M : Matrix I[Y] I[X] ℂ) :
    retype hX hY M = ofEquiv (flatEquiv (n := n) hY).symm * M * ofEquiv (flatEquiv (n := n) hX) := by
  ext y' x'
  simp only [Matrix.mul_apply, ofEquiv_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single ((flatEquiv (n := n) hY) y')]
  · simp only [Equiv.symm_apply_apply, ite_true]
    rfl
  · intro b _ hb
    have : ¬ y' = (flatEquiv (n := n) hY).symm b := fun h => hb (by rw [h, Equiv.apply_symm_apply])
    simp [this]
  · simp

/-- **A generated map read between two other words with the same flat ports is generated.** -/
theorem retype_mem {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    {M : Matrix I[Y] I[X] ℂ} (hM : M ∈ (F).homSpan X Y) :
    retype hX hY M ∈ (F).homSpan X' Y' := by
  rw [retype_eq_ofEquiv]
  exact (F).comp_mem (flatPres_mem (flatEquiv_pres hX))
    ((F).comp_mem hM (flatPres_mem (flatPres_symm (flatEquiv_pres hY))))

end SymPlGH.Evaluation.Ordinary.Palette
