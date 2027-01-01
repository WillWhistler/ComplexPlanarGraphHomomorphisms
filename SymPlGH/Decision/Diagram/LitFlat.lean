module

public import SymPlGH.Decision.Diagram.WordDecode
public import SymPlGH.Decision.Diagram.FlatList

/-!
# Literal expressions as maps on colour lists

The literal expressions `LitGen` between words of one strand letter `a` of literal size
`q = card Col`, read as maps on colour lists (`LitF`): composition is the sum over the colours of
the middle word, the Kronecker product is concatenation, the coherence maps are identities
(`LitF.comp`, `LitF.tensor`, `LitF.id`, …).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces

variable {κ Λ Col : Type} [Fintype Col] [ColNum Col] [DecidableEq Col] [Nonempty Col] {nL : Λ ⊕ κ → ℕ}
  {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

local notation "q" => Fintype.card Col

variable (nL base) in
/-- A literal expression from `X` (lists of length `n`) to `Y` (lists of length `m`) whose
literal matrix is the flat matrix of `T`. -/
def LitF (X Y : Word (Λ ⊕ κ)) (n m : ℕ) (T : List Col → List Col → ℂ) : Prop :=
  wsize nL X = q ^ n ∧ wsize nL Y = q ^ m ∧ LitGen nL base X Y (flat m n T)

/-- The identity map on colour lists. -/
def deltaL (y x : List Col) : ℂ := if y = x then 1 else 0

/-- Summing `δ(y, z) G z` over colour lists `z` of the length of `y` gives `G y`. -/
theorem lsum_delta_left {k : ℕ} (y : List Col) (hy : y.length = k) (G : List Col → ℂ) :
    lsum k (fun z => deltaL y z * G z) = G y := by
  simp only [lsum, deltaL]
  rw [Finset.sum_eq_single (idx y)]
  · subst hy; simp [dec_idx]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have : y ≠ dec k j := fun e => hne (by rw [e, idx_dec hj'])
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr (hy ▸ idx_lt y)) h

/-- Summing `G z δ(z, x)` over colour lists `z` of the length of `x` gives `G x`. -/
theorem lsum_delta_right {k : ℕ} (x : List Col) (hx : x.length = k) (G : List Col → ℂ) :
    lsum k (fun z => G z * deltaL z x) = G x := by
  have : (fun z => G z * deltaL z x) = fun z => deltaL x z * G z := by
    funext z; simp only [deltaL, eq_comm (a := z)]; ring
  rw [this, lsum_delta_left x hx]

/-- Flattened kernels agreeing on lists of the right lengths are equal. -/
theorem flat_congr {m n : ℕ} {T T' : List Col → List Col → ℂ}
    (h : ∀ y x, y.length = m → x.length = n → T y x = T' y x) : flat m n T = flat m n T' := by
  funext i j
  simp only [flat]
  split_ifs with hij
  · exact h _ _ (length_dec _ _) (length_dec _ _)
  · rfl

namespace LitF

/-- The literal form is invariant under changing the kernel on lists of other lengths. -/
theorem congr {X Y : Word (Λ ⊕ κ)} {n m : ℕ} {T T' : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) (hT : ∀ y x, y.length = m → x.length = n → T y x = T' y x) :
    LitF nL base X Y n m T' := ⟨h.1, h.2.1, by rw [← flat_congr hT]; exact h.2.2⟩

/-- Literal forms are closed under composition, with the contracted kernel. -/
theorem comp {X Y Z : Word (Λ ⊕ κ)} {n k m : ℕ} {T S : List Col → List Col → ℂ}
    (h₁ : LitF nL base X Y n k T) (h₂ : LitF nL base Y Z k m S) :
    LitF nL base X Z n m fun y x => lsum k fun z => S y z * T z x := by
  refine ⟨h₁.1, h₂.2.1, ?_⟩
  have := LitGen.comp h₁.2.2 h₂.2.2
  rw [h₁.1, h₁.2.1, h₂.2.1, fmul_flat] at this
  exact this

/-- Literal forms are closed under tensor products, with the product kernel. -/
theorem tensor {X Y X' Y' : Word (Λ ⊕ κ)} {n m n' m' : ℕ} {T S : List Col → List Col → ℂ}
    (h₁ : LitF nL base X Y n m T) (h₂ : LitF nL base X' Y' n' m' S) :
    LitF nL base (.tensor X X') (.tensor Y Y') (n + n') (m + m')
      fun y x => T (y.take m) (x.take n) * S (y.drop m) (x.drop n) := by
  refine ⟨by simp only [wsize, h₁.1, h₂.1, pow_add], by simp only [wsize, h₁.2.1, h₂.2.1, pow_add], ?_⟩
  have := LitGen.tensor h₁.2.2 h₂.2.2
  rw [h₁.1, h₁.2.1, h₂.1, h₂.2.1, fkron_flat] at this
  exact this

/-- The identity of a word of size `q^n` is the literal form of the delta kernel. -/
theorem id {X : Word (Λ ⊕ κ)} {n : ℕ} (hX : wsize nL X = q ^ n) :
    LitF nL base X X n n (deltaL (Col := Col)) := by
  refine ⟨hX, hX, ?_⟩
  have := LitGen.id (nL' := nL) (base := base) X
  rw [hX, fid_flat] at this
  exact this

/-- Literal forms are closed under adjoints, with the conjugate transposed kernel. -/
theorem adjoint {X Y : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ}
    (h : LitF nL base X Y n m T) : LitF nL base Y X m n fun y x => star (T x y) := by
  refine ⟨h.2.1, h.1, ?_⟩
  have := LitGen.adjoint h.2.2
  rw [h.1, h.2.1, fadj_flat] at this
  exact this

/-- Literal forms are closed under scalar multiplication. -/
theorem smul {X Y : Word (Λ ⊕ κ)} {n m : ℕ} {T : List Col → List Col → ℂ} (c : ℂ)
    (h : LitF nL base X Y n m T) : LitF nL base X Y n m fun y x => c * T y x := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := LitGen.smul c h.2.2
  convert this using 1
  funext i j
  simp only [flat, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The associator of words of sizes `q^n₁, q^n₂, q^n₃` is the literal form of the delta kernel. -/
theorem assoc {X Y Z : Word (Λ ⊕ κ)} {n₁ n₂ n₃ : ℕ} (h₁ : wsize nL X = q ^ n₁)
    (h₂ : wsize nL Y = q ^ n₂) (h₃ : wsize nL Z = q ^ n₃) :
    LitF nL base (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) (n₁ + n₂ + n₃) (n₁ + (n₂ + n₃))
      (deltaL (Col := Col)) := by
  refine ⟨by simp only [wsize, h₁, h₂, h₃, pow_add], by simp only [wsize, h₁, h₂, h₃, pow_add], ?_⟩
  have := LitGen.assoc (nL' := nL) (base := base) X Y Z
  rw [h₁, h₂, h₃, ← pow_add, ← pow_add, fid_flat] at this
  convert this using 2 <;> first | rfl | simp [Nat.add_assoc]

/-- The left unitor of a word of size `q^n` is the literal form of the delta kernel. -/
theorem lunitor {X : Word (Λ ⊕ κ)} {n : ℕ} (hX : wsize nL X = q ^ n) :
    LitF nL base (.tensor .empty X) X (0 + n) n (deltaL (Col := Col)) := by
  refine ⟨by simp only [wsize, hX, pow_add, pow_zero, one_mul], hX, ?_⟩
  have := LitGen.lunitor (nL' := nL) (base := base) X
  rw [hX, fid_flat] at this
  convert this using 2 <;> first | rfl | simp

/-- The right unitor of a word of size `q^n` is the literal form of the delta kernel. -/
theorem runitor {X : Word (Λ ⊕ κ)} {n : ℕ} (hX : wsize nL X = q ^ n) :
    LitF nL base (.tensor X .empty) X (n + 0) n (deltaL (Col := Col)) := by
  refine ⟨by simp only [wsize, hX, pow_add, pow_zero, mul_one], hX, ?_⟩
  have := LitGen.runitor (nL' := nL) (base := base) X
  rw [hX, fid_flat] at this
  convert this using 2
  rfl

end LitF

end SymPlGH.Decision.Diagram
