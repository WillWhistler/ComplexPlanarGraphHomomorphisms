module

public import SymPlGH.Even.Support.OpeningCoherence

/-!
# Shortening opened words at two equal copies

See Theorem 42.2.

For an opened word `K w` and two factors `a < b` with the same copy `i`:

* `OpeningMoves.tr_wordTheta`: the transport at the factor `a` carries the copy projection of the factor `a` to
  that of the factor `a + 1` (the identity (4b));
* `OpeningMoves.tr_wordTheta_far`: it fixes the copy projections of the factors after `a + 1`;
* `OpeningMoves.prod_wordTheta`: the product at the factors `a, a + 1` is isometric on their matching copies (the
  identity (4a));
* `OpeningMoves.shorten`: transports moving the factor `a` next to the factor `b`, then the product, give a native
  map into the opened word of a word shorter by one, isometric on the matching copies.

`OpeningMoves.toShoreOpening` is the opening of the currents of the shore (`ShoreOpening`), and
`OpeningMoves.dominated` the bound: every word of currents is dominated by the opened words of length `≤ r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The identity matrix on the coordinates of a native object. -/
local notation "𝕀[" Y "]" => (1 : Matrix (NativeObject.X Y) (NativeObject.X Y) ℂ)

namespace OpeningMoves

variable {Mi : MirrorData R} {β : Type} {M : β → NativeObject R} {O : LetterOpening Mi M} (Q : OpeningMoves O)

/-- **The transport at the factor `a` carries its copy projection to the factor `a + 1`** (the identity (4b)). -/
theorem tr_wordTheta : ∀ (w : List β) (a : ℕ), a + 1 < w.length → ∀ i : Fin O.r,
    (𝕀[O.K] ⊗ₖ Q.trMat w a) * O.wordTheta w a i * (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ =
      O.wordTheta (Q.trWord w a) (a + 1) i
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp at h
  | b :: c :: w, 0, _, i => Q.tr_wordTheta_zero b c w i
  | b :: c :: w, a + 1, h, i => by
      have h' : a + 1 < (c :: w).length := by simp at h ⊢; omega
      have ih := tr_wordTheta (c :: w) a h' i
      calc (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) (a + 1)) * O.wordTheta (b :: c :: w) (a + 1) i *
            (𝕀[O.K] ⊗ₖ Q.trMat (b :: c :: w) (a + 1))ᴴ
          = (O.shift b (Q.trWord (c :: w) a))ᴴ * (𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Q.trMat (c :: w) a) *
              O.wordTheta (c :: w) a i * (𝕀[O.K] ⊗ₖ Q.trMat (c :: w) a)ᴴ)) * O.shift b (Q.trWord (c :: w) a) :=
            O.conj_wordTheta_succ b (c :: w) (Q.trWord (c :: w) a) (Q.trMat (c :: w) a) a i
        _ = O.wordTheta (Q.trWord (b :: c :: w) (a + 1)) (a + 1 + 1) i := by rw [ih]; rfl

/-- **The transport at the factor `a` fixes the copy projections of the factors after `a + 1`.** -/
theorem tr_wordTheta_far : ∀ (w : List β) (a c : ℕ), a + 2 ≤ c → c < w.length → ∀ i : Fin O.r,
    (𝕀[O.K] ⊗ₖ Q.trMat w a) * O.wordTheta w c i * (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ = O.wordTheta (Q.trWord w a) c i
  | [], _, _, _, h', _ => by simp at h'
  | [_], _, _, h, h', _ => by simp at h'; omega
  | _ :: _ :: _, 0, 0, h, _, _ => by omega
  | _ :: _ :: _, 0, 1, h, _, _ => by omega
  | b :: d :: w, 0, c + 2, _, _, i => Q.tr_wordTheta_two b d w c i
  | _ :: _ :: _, _ + 1, 0, h, _, _ => by omega
  | b :: d :: w, a + 1, c + 1, h, h', i => by
      have hc : a + 2 ≤ c := by omega
      have hc' : c < (d :: w).length := by simp at h' ⊢; omega
      have ih := tr_wordTheta_far (d :: w) a c hc hc' i
      calc (𝕀[O.K] ⊗ₖ Q.trMat (b :: d :: w) (a + 1)) * O.wordTheta (b :: d :: w) (c + 1) i *
            (𝕀[O.K] ⊗ₖ Q.trMat (b :: d :: w) (a + 1))ᴴ
          = (O.shift b (Q.trWord (d :: w) a))ᴴ * (𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Q.trMat (d :: w) a) *
              O.wordTheta (d :: w) c i * (𝕀[O.K] ⊗ₖ Q.trMat (d :: w) a)ᴴ)) * O.shift b (Q.trWord (d :: w) a) :=
            O.conj_wordTheta_succ b (d :: w) (Q.trWord (d :: w) a) (Q.trMat (d :: w) a) c i
        _ = O.wordTheta (Q.trWord (b :: d :: w) (a + 1)) (c + 1) i := by rw [ih]; rfl

/-- **The product at the factors `a, a + 1` is isometric on their matching copies** (the identity (4a)). -/
theorem prod_wordTheta : ∀ (w : List β) (a : ℕ), a + 1 < w.length → ∀ i : Fin O.r,
    (𝕀[O.K] ⊗ₖ Q.prodMat w a)ᴴ * (𝕀[O.K] ⊗ₖ Q.prodMat w a) * (O.wordTheta w a i * O.wordTheta w (a + 1) i) =
      O.wordTheta w a i * O.wordTheta w (a + 1) i
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp at h
  | b :: c :: w, 0, _, i => Q.prod_wordTheta_zero b c w i
  | b :: c :: w, a + 1, h, i => by
      have h' : a + 1 < (c :: w).length := by simp at h ⊢; omega
      have ih := prod_wordTheta (c :: w) a h' i
      have e : O.wordTheta (b :: c :: w) (a + 1) i * O.wordTheta (b :: c :: w) (a + 1 + 1) i =
          (O.shift b (c :: w))ᴴ * (𝕀[M b] ⊗ₖ (O.wordTheta (c :: w) a i * O.wordTheta (c :: w) (a + 1) i)) *
            O.shift b (c :: w) := by
        rw [LetterOpening.wordTheta_succ, LetterOpening.wordTheta_succ,
          conj_mul_conj _ (O.shift_coiso b (c :: w)), one_kronecker_mul_one_kronecker]
      calc (𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) (a + 1))ᴴ * (𝕀[O.K] ⊗ₖ Q.prodMat (b :: c :: w) (a + 1)) *
            (O.wordTheta (b :: c :: w) (a + 1) i * O.wordTheta (b :: c :: w) (a + 1 + 1) i)
          = (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Q.prodMat (c :: w) a))ᴴ * (𝕀[O.K] ⊗ₖ (𝕀[M b] ⊗ₖ Q.prodMat (c :: w) a)) *
              ((O.shift b (c :: w))ᴴ * (𝕀[M b] ⊗ₖ (O.wordTheta (c :: w) a i * O.wordTheta (c :: w) (a + 1) i)) *
                O.shift b (c :: w)) := by rw [e]; rfl
        _ = (O.shift b (c :: w))ᴴ * (𝕀[M b] ⊗ₖ ((𝕀[O.K] ⊗ₖ Q.prodMat (c :: w) a)ᴴ *
              (𝕀[O.K] ⊗ₖ Q.prodMat (c :: w) a) * (O.wordTheta (c :: w) a i * O.wordTheta (c :: w) (a + 1) i))) *
              O.shift b (c :: w) :=
            O.kron_iso_wordTheta_succ b (c :: w) (Q.prodWord (c :: w) a) (Q.prodMat (c :: w) a) _
        _ = _ := by rw [ih, e]

include Q in
/-- **Shortening at two equal copies** (Theorem 42.2): for factors `a < b` and a copy `i`, transports moving the
factor `a` next to the factor `b` and then the product give a native map into the opened word of a word shorter
by one, isometric on the matching copies. -/
theorem shorten : ∀ (n : ℕ) (w : List β) (a b : ℕ), b = a + 1 + n → b < w.length → ∀ i : Fin O.r,
    ∃ (w' : List β) (V : Matrix (O.K.tensor (wordObj M w')).X (O.K.tensor (wordObj M w)).X ℂ),
      w'.length + 1 = w.length ∧ V ∈ (O.K.tensor (wordObj M w)).Hom (O.K.tensor (wordObj M w')) ∧
      Vᴴ * V * (O.wordTheta w a i * O.wordTheta w b i) = O.wordTheta w a i * O.wordTheta w b i
  | 0, w, a, b, hb, hlt, i => by
      subst hb
      exact ⟨Q.prodWord w a, 𝕀[O.K] ⊗ₖ Q.prodMat w a, Q.prodWord_length w a hlt,
        tensor_mem O.K.one_mem (Q.prodMat_mem w a), Q.prod_wordTheta w a hlt i⟩
  | n + 1, w, a, b, hb, hlt, i => by
      have hlt' : b < (Q.trWord w a).length := by rw [Q.trWord_length]; exact hlt
      obtain ⟨w', V, hlen, hV, hVθ⟩ := shorten n (Q.trWord w a) (a + 1) b (by omega) hlt' i
      have hT : (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ * (𝕀[O.K] ⊗ₖ Q.trMat w a) = 1 := one_kron_iso (Q.trMat_iso w a)
      have hT' : (𝕀[O.K] ⊗ₖ Q.trMat w a) * (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ = 1 := one_kron_coiso (Q.trMat_coiso w a)
      have hab : O.wordTheta w a i * O.wordTheta w b i =
          (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ * (O.wordTheta (Q.trWord w a) (a + 1) i * O.wordTheta (Q.trWord w a) b i) *
            (𝕀[O.K] ⊗ₖ Q.trMat w a) := by
        rw [← Q.tr_wordTheta w a (by omega) i, ← Q.tr_wordTheta_far w a b (by omega) hlt i,
          conj_mul_conj' _ hT, iso_conj_conj hT]
      refine ⟨w', V * (𝕀[O.K] ⊗ₖ Q.trMat w a), by rw [hlen, Q.trWord_length],
        comp_mem (tensor_mem O.K.one_mem (Q.trMat_mem w a)) hV, ?_⟩
      calc (V * (𝕀[O.K] ⊗ₖ Q.trMat w a))ᴴ * (V * (𝕀[O.K] ⊗ₖ Q.trMat w a)) *
            (O.wordTheta w a i * O.wordTheta w b i)
          = (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ * Vᴴ * V * ((𝕀[O.K] ⊗ₖ Q.trMat w a) * (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ) *
              (O.wordTheta (Q.trWord w a) (a + 1) i * O.wordTheta (Q.trWord w a) b i) *
              (𝕀[O.K] ⊗ₖ Q.trMat w a) := by
            rw [hab, conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (𝕀[O.K] ⊗ₖ Q.trMat w a)ᴴ *
              (Vᴴ * V * (O.wordTheta (Q.trWord w a) (a + 1) i * O.wordTheta (Q.trWord w a) b i)) *
              (𝕀[O.K] ⊗ₖ Q.trMat w a) := by
            rw [hT', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = O.wordTheta w a i * O.wordTheta w b i := by rw [hVθ, hab]

include Q in
/-- **The opening of the currents of the shore** (Theorem 42.2) from the opening of the letters and the
moves. -/
def toShoreOpening : ShoreOpening M where
  K := O.K
  r := O.r
  unit := O.unit
  unit_mem := O.unit_mem
  unit_iso := O.unit_iso
  theta w a i := O.wordTheta w a.val i
  theta_mem w a i := O.wordTheta_mem w a.val i
  theta_herm w a i := O.wordTheta_herm w a.val i
  theta_mul w a i j := O.wordTheta_mul w a.val a.isLt i j
  theta_comm w a b i j := O.wordTheta_comm w a.val b.val i j
  theta_sum w a := O.wordTheta_sum w a.val a.isLt
  shorten w a b hab i := by
    have h : a.val < b.val := hab
    exact Q.shorten (b.val - a.val - 1) w a.val b.val (by omega) b.isLt i

include Q in
/-- **Every word of currents of the shore is dominated by the opened words of length at most `r`** (Theorem 42.2:
all current words on this shore are dominated by `B_s = ⊕_{j=0}^r K (⊕_{M∈𝓑_s} M)^j`). -/
theorem dominated (w : List β) :
    Dominated (wordObj M w) (fun v : {v : List β // v.length ≤ O.r} => O.K.tensor (wordObj M v.1)) :=
  Q.toShoreOpening.dominated w

end OpeningMoves

end SymPlGH.Even.Support
