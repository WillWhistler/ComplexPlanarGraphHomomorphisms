module

public import SymPlGH.Even.Support.LocalOpening

/-!
# Transports and products on opened words

Theorem 42.2 (the two identities: `X_i ⊗_K M_i ≃ (X·M)_i`
and `X_i ⊗_K F(M) ≃ F(Y) ⊗_K X_i` if `β_{X,M} : XM → YX`; the first selected `X_i` moves to the right across
the intervening whole currents by the second identity, and the two selected factors then combine by the
first).

`OpeningMoves O` collects, for the opening `O` of the letters: the transports `beta b c : M_b M_c → M_t M_b`
(`t = tr b c`, Section 14), native unitaries natural for the passage of the frame (`beta_pass`) and carrying the copy
of the first factor to the copy of the second (`beta_theta`, the identity (4b)); and the products
`Rp b c: M_b M_c → M_(prod b c)` (Section 13), native maps isometric on the matching copies (`Rp_match`, the
identity (4a)).

On words, the transport at the factor `a` (`trMat`) and the product at the factors `a, a + 1` (`prodMat`) act on the
word part of `K W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace LetterOpening

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} (O : LetterOpening Mi M)

/-- **The passage of the frame through a two-letter word**: `(K M_b) M_c → M_b (M_c K)`. -/
def passPair (b c : β) : Matrix ((M b).X × ((M c).X × O.K.X)) ((O.K.X × (M b).X) × (M c).X) ℂ :=
  ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ O.pass c) * assocMat (M b) O.K (M c) *
    (O.pass b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))

/-- The passage through the first letter of a two-letter word: `(K M_b) M_c → M_b (K M_c)`. -/
def passFirst (b c : β) : Matrix ((M b).X × (O.K.X × (M c).X)) ((O.K.X × (M b).X) × (M c).X) ℂ :=
  assocMat (M b) O.K (M c) * (O.pass b ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ))

/-- **The copy projection of the second factor of a two-letter word.** -/
def theta2 (b c : β) (i : Fin O.r) : Matrix ((O.K.X × (M b).X) × (M c).X) ((O.K.X × (M b).X) × (M c).X) ℂ :=
  (O.passFirst b c)ᴴ * ((1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ O.theta c i) * O.passFirst b c

/-- A map of two-letter words extended by the frame on the left: `1_K ⊗ X` read on `(K M_b) M_c`. -/
def liftPair {b c b' c' : β} (X : Matrix ((M b').X × (M c').X) ((M b).X × (M c).X) ℂ) :
    Matrix ((O.K.X × (M b').X) × (M c').X) ((O.K.X × (M b).X) × (M c).X) ℂ :=
  (assocMat O.K (M b') (M c'))ᴴ * ((1 : Matrix O.K.X O.K.X ℂ) ⊗ₖ X) * assocMat O.K (M b) (M c)

/-- A map from a two-letter word to a letter extended by the frame on the left. -/
def liftOne {b c d : β} (X : Matrix (M d).X ((M b).X × (M c).X) ℂ) :
    Matrix (O.K.X × (M d).X) ((O.K.X × (M b).X) × (M c).X) ℂ :=
  ((1 : Matrix O.K.X O.K.X ℂ) ⊗ₖ X) * assocMat O.K (M b) (M c)

end LetterOpening

/-- **The transports and products of the letters** (Theorem 42.2, the identities). -/
structure OpeningMoves {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} (O : LetterOpening Mi M) where
  tr : β → β → β
  beta : ∀ b c, Matrix ((M (tr b c)).X × (M b).X) ((M b).X × (M c).X) ℂ
  beta_mem : ∀ b c, beta b c ∈ ((M b).tensor (M c)).Hom ((M (tr b c)).tensor (M b))
  beta_iso : ∀ b c, (beta b c)ᴴ * beta b c = 1
  beta_coiso : ∀ b c, beta b c * (beta b c)ᴴ = 1
  /-- The transport is natural for the passage of the frame. -/
  beta_pass : ∀ b c, O.passPair (tr b c) b * O.liftPair (beta b c) =
    assocMat (M (tr b c)) (M b) O.K * (beta b c ⊗ₖ (1 : Matrix O.K.X O.K.X ℂ)) *
      (assocMat (M b) (M c) O.K)ᴴ * O.passPair b c
  /-- **The identity (4b)**: the transport carries the copy of the first factor to the copy of the second. -/
  beta_theta : ∀ b c i, O.liftPair (beta b c) * (O.theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) =
    O.theta2 (tr b c) b i * O.liftPair (beta b c)
  prod : β → β → β
  Rp : ∀ b c, Matrix (M (prod b c)).X ((M b).X × (M c).X) ℂ
  Rp_mem : ∀ b c, Rp b c ∈ ((M b).tensor (M c)).Hom (M (prod b c))
  /-- **The identity (4a)**: the product is isometric on the matching copies of the two factors. -/
  Rp_match : ∀ b c i, (O.liftOne (Rp b c))ᴴ * O.liftOne (Rp b c) *
      ((O.theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) * O.theta2 b c i) =
    (O.theta b i ⊗ₖ (1 : Matrix (M c).X (M c).X ℂ)) * O.theta2 b c i

namespace OpeningMoves

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} {O : LetterOpening Mi M} (Q : OpeningMoves O)

/-- The word after the transport at the factor `a`. -/
@[reducible] def trWord : List β → ℕ → List β
  | [], _ => []
  | [b], _ => [b]
  | b :: c :: w, 0 => Q.tr b c :: b :: w
  | b :: c :: w, a + 1 => b :: trWord (c :: w) a

/-- The word after the product at the factors `a`, `a + 1`. -/
@[reducible] def prodWord : List β → ℕ → List β
  | [], _ => []
  | [b], _ => [b]
  | b :: c :: w, 0 => Q.prod b c :: w
  | b :: c :: w, a + 1 => b :: prodWord (c :: w) a

/-- Transporting a word keeps its length. -/
theorem trWord_length : ∀ (w : List β) (a : ℕ), (Q.trWord w a).length = w.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | b :: c :: w, a + 1 => by
      change ((Q.trWord (c :: w) a).length + 1) = (c :: w).length + 1
      rw [trWord_length (c :: w) a]

/-- The product of a word has one fewer letter. -/
theorem prodWord_length : ∀ (w : List β) (a : ℕ), a + 1 < w.length → (Q.prodWord w a).length + 1 = w.length
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | _ :: _ :: _, 0, _ => rfl
  | b :: c :: w, a + 1, h => by
      have h' : a + 1 < (c :: w).length := by simpa using h
      change (Q.prodWord (c :: w) a).length + 1 + 1 = (c :: w).length + 1
      rw [prodWord_length (c :: w) a h']

/-- **The transport at the factor `a`** on the word part. -/
def trMat : (w : List β) → (a : ℕ) → Matrix (wordObj M (Q.trWord w a)).X (wordObj M w).X ℂ
  | [], _ => (1 : Matrix Unit Unit ℂ)
  | [b], _ => (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)
  | b :: c :: w, 0 => assocMat (M (Q.tr b c)) (M b) (wordObj M w) *
      (Q.beta b c ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * (assocMat (M b) (M c) (wordObj M w))ᴴ
  | b :: c :: w, a + 1 => (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ trMat (c :: w) a

/-- **The product at the factors `a`, `a + 1`** on the word part. -/
def prodMat : (w : List β) → (a : ℕ) → Matrix (wordObj M (Q.prodWord w a)).X (wordObj M w).X ℂ
  | [], _ => (1 : Matrix Unit Unit ℂ)
  | [b], _ => (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)
  | b :: c :: w, 0 => (Q.Rp b c ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) *
      (assocMat (M b) (M c) (wordObj M w))ᴴ
  | b :: c :: w, a + 1 => (1 : Matrix (M b).X (M b).X ℂ) ⊗ₖ prodMat (c :: w) a

/-- The transport matrix of a word is a native map. -/
theorem trMat_mem : ∀ (w : List β) (a : ℕ), Q.trMat w a ∈ (wordObj M w).Hom (wordObj M (Q.trWord w a))
  | [], _ => (wordObj M []).one_mem
  | [b], _ => (wordObj M [b]).one_mem
  | b :: c :: w, 0 => comp_mem (adjoint_mem Mi (assocMat_mem _ _ _))
      (comp_mem (tensor_mem (Q.beta_mem b c) (wordObj M w).one_mem) (assocMat_mem _ _ _))
  | b :: c :: w, a + 1 => tensor_mem (M b).one_mem (trMat_mem (c :: w) a)

/-- The transport matrix of a word is an isometry. -/
theorem trMat_iso : ∀ (w : List β) (a : ℕ), (Q.trMat w a)ᴴ * Q.trMat w a = 1
  | [], _ => by
      show (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ)
      simp
  | [b], _ => by
      show (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)ᴴ * (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ) =
        (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)
      simp
  | b :: c :: w, 0 => iso_mul (iso_mul (assocMat_iso _ _ _) (kron_one_iso (Q.beta_iso b c)))
      (by rw [conjTranspose_conjTranspose]; exact assocMat_coiso _ _ _)
  | b :: c :: w, a + 1 => one_kron_iso (trMat_iso (c :: w) a)

/-- The transport matrix of a word is a coisometry. -/
theorem trMat_coiso : ∀ (w : List β) (a : ℕ), Q.trMat w a * (Q.trMat w a)ᴴ = 1
  | [], _ => by
      show (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = (1 : Matrix Unit Unit ℂ)
      simp
  | [b], _ => by
      show (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ) * (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)ᴴ =
        (1 : Matrix (wordObj M [b]).X (wordObj M [b]).X ℂ)
      simp
  | b :: c :: w, 0 => coiso_mul (coiso_mul (assocMat_coiso _ _ _) (kron_one_coiso (Q.beta_coiso b c)))
      (by rw [conjTranspose_conjTranspose]; exact assocMat_iso _ _ _)
  | b :: c :: w, a + 1 => one_kron_coiso (trMat_coiso (c :: w) a)

/-- The product matrix of a word is a native map. -/
theorem prodMat_mem : ∀ (w : List β) (a : ℕ), Q.prodMat w a ∈ (wordObj M w).Hom (wordObj M (Q.prodWord w a))
  | [], _ => (wordObj M []).one_mem
  | [b], _ => (wordObj M [b]).one_mem
  | b :: c :: w, 0 => comp_mem (adjoint_mem Mi (assocMat_mem _ _ _))
      (tensor_mem (Q.Rp_mem b c) (wordObj M w).one_mem)
  | b :: c :: w, a + 1 => tensor_mem (M b).one_mem (prodMat_mem (c :: w) a)

end OpeningMoves

end SymPlGH.Even.Support
