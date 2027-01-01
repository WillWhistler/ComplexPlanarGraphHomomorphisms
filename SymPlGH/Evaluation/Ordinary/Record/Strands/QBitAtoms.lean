module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitConfig

/-!
# The bit split of a family of atoms from their port laws

See Lemma 17.27.

Every atom of a family carries a list of port laws and a hub, a port of two bits from which its port laws toggle every
other port of two bits. Its twist at a pair of matrix parts is the sector at the hub (`hubSec`). When the Kronecker
form of every atom satisfies its port laws, the nonzero bit blocks have a fixed total (the parity of the atom at its
outer labels) and the sectors of all its ports of type `X` equal to the twist plus a fixed offset of the port (`0` at
the hub; Lemma 17.27), while the other letters
carry the sector `0`, the bit blocks are multiples of the normalized solutions of the bit relations of the port laws
with the sectors of the template of the twist and the offsets (`qSecTmpl`, `qAtomRel`), and the family has its bit
split (`bitBlocks_of_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

section Tmpl

variable {n : ℕ} (isX : Fin n → Prop) [DecidablePred isX]

/-- **The sectors of the template of a twist** on a word with offsets `δ` at the positions: the twist plus the offset
at the letters of type `X`, `0` elsewhere. -/
def qSecTmpl (w : List (Fin n)) (δ : ℕ → Fin 2) (τ : Fin 2) : ℕ → Fin 2 :=
  fun m => if h : m < w.length then (if isX (w[m]'h) then τ + δ m else 0) else 0

/-- The values of a function on the positions of a bit pair at the output positions (`0` past the end). -/
def posOut {α : Type} [Zero α] {wo wi : List (Fin n)} (f : Fin wo.length ⊕ Fin wi.length → α) (k : ℕ) : α :=
  if h : k < wo.length then f (Sum.inl ⟨k, h⟩) else 0

/-- The values at the input positions. -/
def posIn {α : Type} [Zero α] {wo wi : List (Fin n)} (f : Fin wo.length ⊕ Fin wi.length → α) (k : ℕ) : α :=
  if h : k < wi.length then f (Sum.inr ⟨k, h⟩) else 0

variable {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- The position sector vanishes beyond the word. -/
theorem posSec_of_ge : ∀ (w : List (Fin n)) (m : ℕ), w.length ≤ m → ∀ j : WordIdx dim₀ w, posSec sec w m j = 0
  | [], _, _, _ => rfl
  | _ :: _, 0, hm, _ => absurd hm (by simp)
  | _ :: w, m + 1, hm, j => posSec_of_ge w m (by simpa using hm) j.2

/-- The sector at a position is the sector of the letter there. -/
theorem posSec_lt : ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length) (j : WordIdx dim₀ w),
    ∃ t, posSec sec w m j = sec (w[m]'hm) t
  | [], _, hm, _ => absurd hm (by simp)
  | _ :: _, 0, _, j => ⟨j.1, rfl⟩
  | _ :: w, m + 1, hm, j => posSec_lt w m (by simpa using hm) j.2

/-- **The sectors of a pair of matrix parts are those of the template** when the letters not of type `X` carry the
sector `0` and the letters of type `X` the twist plus the offset. -/
theorem posSec_eq_qSecTmpl (hsec0 : ∀ x t, ¬ isX x → sec x t = 0) (w : List (Fin n)) (j : WordIdx dim₀ w)
    (δ : ℕ → Fin 2) (τ : Fin 2)
    (hX : ∀ (m : ℕ) (hm : m < w.length), isX (w[m]'hm) → posSec sec w m j = τ + δ m) :
    (fun m => posSec sec w m j) = qSecTmpl isX w δ τ := by
  funext m
  unfold qSecTmpl
  by_cases hm : m < w.length
  · by_cases hx : isX (w[m]'hm)
    · simp only [hm, hx, ↓reduceDIte, ↓reduceIte]
      exact hX m hm hx
    · simp only [hm, hx, ↓reduceDIte, ↓reduceIte]
      obtain ⟨t, ht⟩ := posSec_lt sec w m hm j
      rw [ht, hsec0 _ t hx]
  · simp only [hm, ↓reduceDIte]
    exact posSec_of_ge sec w m (not_lt.mp hm) j

end Tmpl

section Family

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
  (C : QCoordsK K) (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool) (isX : Fin n → Prop) [DecidablePred isX]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)
  (rels : A → List QRel) (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length)
  (δ : ∀ k, Fin (out k).length ⊕ Fin (inp k).length → Fin 2)

/-- **The sector of a pair of matrix parts at a position** of the output or of the input. -/
def secAt {k : A} (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    Fin (out k).length ⊕ Fin (inp k).length → Fin 2 :=
  Sum.elim (fun p => posSec sec (out k) p j) (fun p => posSec sec (inp k) p i)

/-- **The twist of a pair of matrix parts**: its sector at the hub. -/
def hubSec (k : A) (_ _ : J₀) (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) : Fin 2 :=
  secAt C sec j i (hub k)

/-- **The hub reaches the bit pairs of a total**: by the moves toggling it with the other ports of two bits, or
trivially when no port has two bits. -/
theorem q_atom_reach (k : A)
    (hlive : C.μx (posLetter (out k) (inp k) (hub k)) = 2 ∨ ∀ p, ¬ C.μx (posLetter (out k) (inp k) p) = 2)
    (hmove : ∀ p, C.μx (posLetter (out k) (inp k) p) = 2 → p ≠ hub k → ∃ m : Fin (rels k).length,
      ∀ (x : WordIdx C.μx (out k) × WordIdx C.μx (inp k)) q,
      pairBits (out k) (inp k) (qMove (out k) (inp k) (rels k)[m] x) q =
        pairBits (out k) (inp k) x q + (if q = hub k then 1 else 0) + (if q = p then 1 else 0))
    (off : Fin 2) (y : WordIdx C.μx (out k) × WordIdx C.μx (inp k)) (hy : bitSum (out k) (inp k) y = off) :
    Relation.ReflTransGen (fun y z => ∃ m : Fin (rels k).length, z = qMove (out k) (inp k) (rels k)[m] y)
      (baseBits hμ (out k) (inp k) (hub k) off) y := by
  rcases hlive with h2 | hdead
  · exact q_reach hμ (fun m => qMove (out k) (inp k) (rels k)[m]) (hub k) h2 hmove off y hy
  · have hoff : off = 0 := by
      rw [← hy, bitSum]
      exact Finset.sum_eq_zero fun p _ => pairBits_dead hμ (out k) (inp k) y p (hdead p)
    subst hoff
    rw [eq_base_of_dead hμ (out k) (inp k) (hub k) hdead y]

variable (hlive : ∀ k, C.μx (posLetter (out k) (inp k) (hub k)) = 2 ∨
    ∀ p, ¬ C.μx (posLetter (out k) (inp k) p) = 2)
  (hmove : ∀ k p, C.μx (posLetter (out k) (inp k) p) = 2 → p ≠ hub k → ∃ m : Fin (rels k).length,
      ∀ (x : WordIdx C.μx (out k) × WordIdx C.μx (inp k)) q,
    pairBits (out k) (inp k) (qMove (out k) (inp k) (rels k)[m] x) q =
      pairBits (out k) (inp k) x q + (if q = hub k then 1 else 0) + (if q = p then 1 else 0))
  (off : A → J₀ → J₀ → Fin 2)

/-- **The bit relations of an atom at a twist** (Lemma 17.27, type Q): the bit relations of its port laws with the
sectors of the template of the twist and the offsets of the atom and the parity of the atom at the outer labels,
based at the hub. -/
def qAtomRel (k : A) (a c : J₀) (τ : Fin 2) : BitRel (WordIdx C.μx (out k) × WordIdx C.μx (inp k)) :=
  qBitRel (out k) (inp k) (rels k) (posRS rS (out k)) (posRS rS (inp k)) (qSecTmpl isX (out k) (posOut (δ k)) τ)
    (qSecTmpl isX (inp k) (posIn (δ k)) τ) (off k a c)
    (baseBits hμ (out k) (inp k) (hub k) (off k a c))
    (q_atom_reach C hμ rels hub k (hlive k) (hmove k) (off k a c))

variable (hsec0 : ∀ x t, ¬ isX x → sec x t = 0)
  (hX : ∀ k a c, ∀ r ∈ rels k, KHolds C sec rS (Ψk k a c) r)
  (hpar : ∀ k a c j i (y : WordIdx C.μx (out k) × WordIdx C.μx (inp k)),
    bitBlk C.sp (Ψk k a c) j i y.1 y.2 ≠ 0 → bitSum (out k) (inp k) y = off k a c)
  (hsecX : ∀ k a c j i, bitBlk C.sp (Ψk k a c) j i ≠ 0 → ∀ p, isX (posLetter (out k) (inp k) p) →
    secAt C sec j i p = hubSec C sec hub k a c j i + δ k p)

include hsec0 hX hpar hsecX in
/-- **Every nonzero bit block satisfies the bit relations of its atom at the twist of its hub**
(Lemma 17.27, type Q). -/
theorem qAtom_rel (k : A) (a c : J₀) (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    bitBlk C.sp (Ψk k a c) j i = 0 ∨
      (qAtomRel C rS isX hμ rels hub δ hlive hmove off k a c (hubSec C sec hub k a c j i)).Sat
        fun p => bitBlk C.sp (Ψk k a c) j i p.1 p.2 := by
  classical
  by_cases h0 : bitBlk C.sp (Ψk k a c) j i = 0
  · exact Or.inl h0
  · refine Or.inr (sat_qBitRel C sec rS _ (rels k) (hX k a c) j i _ _ ?_ ?_ (off k a c) (hpar k a c j i) _ _)
    · refine posSec_eq_qSecTmpl isX sec hsec0 (out k) j _ _ fun m hm hx => ?_
      simp only [posOut, hm, ↓reduceDIte]
      exact hsecX k a c j i h0 (Sum.inl ⟨m, hm⟩) hx
    · refine posSec_eq_qSecTmpl isX sec hsec0 (inp k) i _ _ fun m hm hx => ?_
      simp only [posIn, hm, ↓reduceDIte]
      exact hsecX k a c j i h0 (Sum.inr ⟨m, hm⟩) hx

end Family

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
