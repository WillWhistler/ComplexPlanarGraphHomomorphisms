module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionReads

/-!
# The root, the copy and the counit on transition coordinates

See Lemma 17.27.
An `A` letter has two strands `[row, col]` with transition coordinates.
* root `[] → [A]`: the cup of the unit at the identity transition (configuration-free);
* counit `[A] → []`: the cap of the counit at the identity transition;
* copy `(g; g₁, g₂)`: `[r, c] → [r₁, c₁, r₂, c₂]`; the row goes from `g` to `g₁`, the column from `g`
  to `g₂`, and the new pair `c₁ r₂` is the cup at `(g₁, g₂)`. At a configuration with `g ≠ g₂ g₁` its
  letters are zero.
The matrix-index parts of the letters (`η`, `ε`, `Mr`, `Mc`, `Ecup`) are the frame readings fixed by the
family side. For each program: its width (`*_range`), and the transitions its nonzero kernel entries
carry (`*_tr`): the output letters carry transitions of the same product as the input letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix SymPlGH.Evaluation.Odd.Record

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K]

/-! ## The programs as moves -/

/-- The unit cup at the identity transition, with the matrix-index pairing `η`. -/
def rootMoves (η : Matrix (Fin n) (Fin n) K) : List (Move K sd) := [.cup 0 (gradedL crd (moveL 1 1 η))]

/-- The admissibility of a copy configuration. -/
abbrev CopyOK (g g₁ g₂ : G) : Prop := g = g₂ * g₁

/-- **The copy at `(g; g₁, g₂)`**, zero letters when inadmissible. -/
def copyMoves (g g₁ g₂ : G) (Mr Mc E : Matrix (Fin n) (Fin n) K) : List (Move K sd) :=
  if CopyOK g g₁ g₂ then
    [.mat 0 (gradedL crd (moveL g₁ g Mr)), .mat 1 (gradedL crd (moveL g₂ g Mc)), .cup 1 (gradedL crd (moveL g₂ g₁ E))]
  else [.mat 0 0, .mat 1 0, .cup 1 0]

/-! ## Widths -/

/-- The moves of the copy are in range. -/
theorem copyMoves_range (g g₁ g₂ : G) (Mr Mc E : Matrix (Fin n) (Fin n) K) :
    InRange (copyMoves crd g g₁ g₂ Mr Mc E) 2 ∧ widthOut (copyMoves crd g g₁ g₂ Mr Mc E) 2 = 4 := by
  unfold copyMoves
  split_ifs <;> simp [InRange, MoveInRange, widthOut, widthAfter]

/-! ## Transitions carried by the kernels -/

/-- The transition of a coordinate is its group component. -/
theorem trOf_crd (g : G) (i : Fin n) : trOf crd (crd (g, i)) = some g := by
  simp [trOf, dec_crd]

variable (par : Fin sd → ZMod 2)

/-- **The kernel of a copy-shaped program**: a nonzero entry from `[x₀, x₁]` to `[y₀, y₁, y₂, y₃]` has
nonzero letter entries `A y₀ x₀`, `B y₃ x₁` and cup entry `C y₂ y₁`. -/
theorem kern_copyShape (A B C : Matrix (Fin sd) (Fin sd) K) (x y : List (Fin sd)) (hx2 : x.length = 2)
    (hk : kern par [.mat 0 A, .mat 1 B, .cup 1 C] y x ≠ 0) :
    ∃ y₀ y₁ y₂ y₃ x₀ x₁, y = [y₀, y₁, y₂, y₃] ∧ x = [x₀, x₁] ∧ A y₀ x₀ ≠ 0 ∧ B y₃ x₁ ≠ 0 ∧ C y₂ y₁ ≠ 0 := by
  have hS := suppIn_cup par (suppIn_mat par (suppIn_mat par (suppIn_delta (K := K) x) 0 A) 1 B) 1 C
  obtain ⟨hlen, hC, h1, u, hB, h0, v, hA, hx⟩ := hS y hk
  rcases y with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, rest⟩⟩⟩⟩ <;> simp [eraseTwo] at hlen h1 h0
  rcases rest with _ | ⟨y₄, rest⟩
  · simp [eraseTwo, at'] at hC hB hA hx
    exact ⟨y₀, y₁, y₂, y₃, v, u, rfl, hx.symm, hA, hB, hC⟩
  · have := congrArg List.length hx
    simp [eraseTwo] at this
    omega

/-- A nonzero kernel of the cup shape has output a pair `[y₀, y₁]` with `C y₁ y₀ ≠ 0`. -/
theorem kern_cupShape (C : Matrix (Fin sd) (Fin sd) K) (x y : List (Fin sd)) (hx0 : x.length = 0)
    (hk : kern par [.cup 0 C] y x ≠ 0) : ∃ y₀ y₁, y = [y₀, y₁] ∧ C y₁ y₀ ≠ 0 := by
  obtain ⟨hlen, hC, hx⟩ := suppIn_cup par (suppIn_delta (K := K) x) 0 C y hk
  rcases y with _ | ⟨y₀, _ | ⟨y₁, rest⟩⟩ <;> simp at hlen
  rcases rest with _ | ⟨y₂, rest⟩
  · exact ⟨y₀, y₁, rfl, by simpa [at'] using hC⟩
  · have := congrArg List.length hx
    simp [eraseTwo] at this
    omega

/-- A nonzero kernel of the cap shape has input a pair `[x₀, x₁]` with `C x₁ x₀ ≠ 0`. -/
theorem kern_capShape (C : Matrix (Fin sd) (Fin sd) K) (x y : List (Fin sd)) (hy0 : y.length = 0)
    (hk : kern par [.cap 0 C] y x ≠ 0) : ∃ x₀ x₁, x = [x₀, x₁] ∧ C x₁ x₀ ≠ 0 := by
  obtain ⟨-, a, b, hC, hx⟩ := suppIn_cap par (suppIn_delta (K := K) x) 0 C y hk
  rw [List.length_eq_zero_iff] at hy0
  subst hy0
  exact ⟨a, b, by simpa [insertTwo] using hx.symm, hC⟩

/-! ## Readers -/

variable (parI : Fin n → ZMod 2)

/-- **A graded letter is homogeneous** when the parity of a real coordinate is that of its matrix index
and every block is homogeneous of the same shift. -/
theorem homogMat_gradedL (hpar : ∀ g i, par (crd (g, i)) = parI i) (F : G → G → Matrix (Fin n) (Fin n) K)
    (sh : ZMod 2) (hF : ∀ g' g, HomogMat parI (F g' g) sh) : HomogMat par (gradedL crd F) sh := by
  intro x y h
  obtain ⟨g', i', g, i, rfl, rfl, hne⟩ := gradedL_ne_zero crd h
  rw [hpar, hpar]
  exact hF g' g i i' hne

/-! ## From kernels on strands to consistent atoms -/

section Consistent

variable {m' : ℕ} (s : Fin m' → ℕ)

end Consistent

/-! ## The programs as local entries -/

section Entries

variable {m R D : ℕ} [NeZero m] [NeZero R] [NeZero D]

/-- An entry whose letter and shift are read from the table `κ` at the configuration. -/
def tabEntry (kind : Fin 4) (pos : ℕ) (κ : Fin R) : LocalEntry m R := ((kind, pos, 0, 0), (true, κ))

/-- An entry with a fixed letter and shift. -/
def plainEntry (kind : Fin 4) (pos : ℕ) (a : Fin m) (sh : ZMod 2) : LocalEntry m R := ((kind, pos, a, sh), (false, 0))

variable (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The local move of a table entry. -/
theorem localMove_tabEntry (kind : Fin 4) (pos : ℕ) (κ : Fin R) (τ : Config D) :
    (localMove Tab tab τ (tabEntry kind pos κ)).1 =
      (if kind = 0 then Move.cross pos else if kind = 1 then .mat pos (Tab (tab κ τ).1)
        else if kind = 2 then .cup pos (Tab (tab κ τ).1) else .cap pos (Tab (tab κ τ).1)) := by
  simp only [localMove, tabEntry, instLocal, codeMove, MoveCode.decode]
  split_ifs <;> rfl

/-- The local move of a plain entry. -/
theorem localMove_plainEntry (kind : Fin 4) (pos : ℕ) (a : Fin m) (sh : ZMod 2) (τ : Config D) :
    (localMove Tab tab τ (plainEntry (R := R) kind pos a sh)).1 =
      (if kind = 0 then Move.cross pos else if kind = 1 then .mat pos (Tab a)
        else if kind = 2 then .cup pos (Tab a) else .cap pos (Tab a)) := by
  simp only [localMove, plainEntry, instLocal, codeMove, MoveCode.decode, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- The root: one cup of the fixed letter `a`. -/
def rootProg (a : Fin m) : List (LocalEntry m R) := [plainEntry 2 0 a 0]

end Entries

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
