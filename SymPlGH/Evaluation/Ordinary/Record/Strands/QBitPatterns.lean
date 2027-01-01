module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitAtoms

/-!
# The port patterns of the atoms of type Q

See Lemma 17.27.

The atoms of a type Q record have four port patterns, with the hub of their bit relations:
* **a pair** (`pairRels`: edges, fields, exchanges, collected blocks, readers): the two generators at one output and
  one input port commute with the atom up to the scalars `i ^ e₁`, `i ^ e₂` (and, at an edge, the parity of the input),
  either both alike or exchanged. A nonzero bit block has the sum of the sectors at the two ports equal to half the
  difference of the exponents (`pair_sec`): equal sectors when the scalars agree, and at an edge with
  `e = 1 + 2u'` the shift `u' + v'` of rule 3.
* **a product** (`prodRels`: copy, split, cup): the left generators at the first output and the input, the right ones
  at the second output and the input, and the balance of the two outputs. A nonzero bit block has the sector of the
  first output equal to the sum of the others (`prod_sec`).
* **a cap** (`capRels`): the balance of the two inputs in both orders. A nonzero bit block has equal sectors at the
  two inputs (`cap_sec`).
* **a single port** (counit, root, odd leaf), and no port of two bits (line swaps).
In each pattern the hub reaches the bit pairs (`pair_hmove`, `prod_hmove`, `cap_hmove`, `single_hmove`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-- The sign map on `Fin 2` is injective. -/
theorem sgnOf_inj {s t : Fin 2} (h : sgnOf s = sgnOf t) : s = t := by
  fin_cases s <;> fin_cases t <;> first | rfl | (norm_num [sgnOf] at h)

/-- `z + z = 0` in `Fin 2`. -/
theorem fin2_add_self (z : Fin 2) : z + z = 0 := by fin_cases z <;> rfl

/-! ## Signs as fourth roots of unity -/

/-- A bit as an exponent modulo four. -/
def f4 (s : Fin 2) : Fin 4 := ⟨s.val, by omega⟩

/-- **Half an even exponent** modulo four, as a bit. -/
def eHalf (d : Fin 4) : Fin 2 := ⟨d.val / 2, by omega⟩

/-- The sign of `s` is `i` to the power `2 s`. -/
theorem sgnOf_eq_iPow (s : Fin 2) : sgnOf s = iPow (2 * f4 s) := by
  fin_cases s
  · simp [sgnOf, iPow, f4]
  · show sgnOf 1 = Complex.I ^ 2
    simp [sgnOf]

/-- The diagonal sign at a position as a power of `i`. -/
theorem qdAt_eq_iPow (P r : Bool) (s : Fin 2) : qdAt P r s = iPow (if P = r then 2 * f4 s else 0) := by
  unfold qdAt
  split_ifs
  · exact sgnOf_eq_iPow s
  · exact iPow_zero.symm

/-- Powers of `i` with exponents in `Fin 4` are distinct. -/
theorem iPow_inj {a b : Fin 4} (h : iPow a = iPow b) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [iPow, Complex.ext_iff, pow_succ] at h)

/-- The pattern signs are nonzero. -/
theorem zSign_ne_zero {n : ℕ} {μ : Fin n → ℕ} (wo wi : List (Fin n)) (r : QRel) (x : WordIdx μ wo × WordIdx μ wi) :
    zSign wo wi r x ≠ 0 := by
  cases r with
  | comm _ _ _ z _ _ =>
    simp only [zSign]
    split_ifs
    · exact sgnOf_ne_zero _
    · exact one_ne_zero
  | out => exact one_ne_zero
  | inn => exact one_ne_zero

/-! ## The lists of port laws -/

/-- **The port laws of a pair**: the generators `P₁`, `Q₁` and `P₂`, `Q₂` at the output `m` and the input `m'`, with
the scalars `i ^ e₁`, `i ^ e₂` and the parity flag `z`. -/
def pairRels (P₁ Q₁ P₂ Q₂ : Bool) (e₁ e₂ : Fin 4) (z : Bool) (m m' : ℕ) : List QRel :=
  [.comm P₁ Q₁ e₁ z m m', .comm P₂ Q₂ e₂ z m m']

/-- **The port laws of a product** (Lemma 17.27): the left generators at the first output and the input, the
right ones at the second output and the input, and the right generator at the first output balanced with the left one
at the second. -/
def prodRels : List QRel := [.comm false false 0 false 0 0, .comm true true 0 false 1 0, .out true false 0 0 1]

/-- **The port laws of a cap**: the right generator at the first input balanced with the left one at the second, and
the left one at the first with the right one at the second. -/
def capRels : List QRel := [.inn true false 0 0 1, .inn false true 0 0 1]

section Patterns

variable {n : ℕ} {μ : Fin n → ℕ} (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

include hμ in
/-- **The hub of a pair reaches the bit pairs**: its other live port is the other port of the pair. -/
theorem pair_hmove {wo wi : List (Fin n)} (P₁ Q₁ P₂ Q₂ : Bool) (e₁ e₂ : Fin 4) (z : Bool) (m m' : ℕ)
    (hm : m < wo.length) (hm' : m' < wi.length) (h2 : μ (wo[m]'hm) = 2) (h2' : μ (wi[m']'hm') = 2)
    (hdead : ∀ p, p ≠ Sum.inl ⟨m, hm⟩ → p ≠ Sum.inr ⟨m', hm'⟩ → ¬ μ (posLetter wo wi p) = 2)
    (side : Bool) :
    ∀ p, μ (posLetter wo wi p) = 2 →
      p ≠ (if side then Sum.inl ⟨m, hm⟩ else Sum.inr ⟨m', hm'⟩) →
        ∃ r : Fin (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m').length,
        ∀ (x : WordIdx μ wo × WordIdx μ wi) q,
          pairBits wo wi (qMove wo wi (pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m')[r] x) q =
          pairBits wo wi x q + (if q = (if side then Sum.inl ⟨m, hm⟩ else Sum.inr ⟨m', hm'⟩) then 1 else 0) +
            (if q = p then 1 else 0) := by
  intro p hp hph
  refine ⟨⟨0, by show 0 < 2; omega⟩, fun x q => ?_⟩
  have e := pairBits_qMove_comm hμ wo wi P₁ Q₁ e₁ z m m' hm hm' h2 h2' x q
  show pairBits wo wi (qMove wo wi (.comm P₁ Q₁ e₁ z m m') x) q = _
  rw [e]
  cases side
  · have : p = Sum.inl ⟨m, hm⟩ := by
      by_contra hne
      exact hdead p hne (by simpa using hph) hp
    subst this
    simp only [Bool.false_eq_true, ↓reduceIte]
    abel_nf
  · have : p = Sum.inr ⟨m', hm'⟩ := by
      by_contra hne
      exact hdead p (by simpa using hph) hne hp
    subst this
    simp only [↓reduceIte]

include hμ in
/-- **The hub of a product reaches the bit pairs**: the first output, toggled with the input by the left generators
and with the second output by the balance. -/
theorem prod_hmove {wo wi : List (Fin n)} (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : μ (wo[0]'h0) = 2) (h21 : μ (wo[1]'h1) = 2) (h2i : μ (wi[0]'hi) = 2)
    (hdead : ∀ p, p ≠ Sum.inl ⟨0, h0⟩ → p ≠ Sum.inl ⟨1, h1⟩ → p ≠ Sum.inr ⟨0, hi⟩ → ¬ μ (posLetter wo wi p) = 2) :
    ∀ p, μ (posLetter wo wi p) = 2 → p ≠ Sum.inl ⟨0, h0⟩ → ∃ r : Fin prodRels.length,
      ∀ (x : WordIdx μ wo × WordIdx μ wi) q, pairBits wo wi (qMove wo wi prodRels[r] x) q =
        pairBits wo wi x q + (if q = Sum.inl ⟨0, h0⟩ then 1 else 0) + (if q = p then 1 else 0) := by
  intro p hp hph
  by_cases hp1 : p = Sum.inl ⟨1, h1⟩
  · subst hp1
    exact ⟨⟨2, by show 2 < 3; omega⟩, fun x q => pairBits_qMove_out hμ wo wi true false 0 0 1 h0 h1 h20 h21 x q⟩
  · have : p = Sum.inr ⟨0, hi⟩ := by
      by_contra hne
      exact hdead p hph hp1 hne hp
    subst this
    exact ⟨⟨0, by show 0 < 3; omega⟩,
      fun x q => pairBits_qMove_comm hμ wo wi false false 0 false 0 0 h0 hi h20 h2i x q⟩

include hμ in
/-- **The hub of a cap reaches the bit pairs**: the first input, toggled with the second by the balance. -/
theorem cap_hmove {wo wi : List (Fin n)} (h0 : 0 < wi.length) (h1 : 1 < wi.length)
    (h20 : μ (wi[0]'h0) = 2) (h21 : μ (wi[1]'h1) = 2)
    (hdead : ∀ p, p ≠ Sum.inr ⟨0, h0⟩ → p ≠ Sum.inr ⟨1, h1⟩ → ¬ μ (posLetter wo wi p) = 2) :
    ∀ p, μ (posLetter wo wi p) = 2 → p ≠ Sum.inr ⟨0, h0⟩ → ∃ r : Fin capRels.length,
      ∀ (x : WordIdx μ wo × WordIdx μ wi) q, pairBits wo wi (qMove wo wi capRels[r] x) q =
        pairBits wo wi x q + (if q = Sum.inr ⟨0, h0⟩ then 1 else 0) + (if q = p then 1 else 0) := by
  intro p hp hph
  have : p = Sum.inr ⟨1, h1⟩ := by
    by_contra hne
    exact hdead p hph hne hp
  subst this
  exact ⟨⟨0, by show 0 < 2; omega⟩, fun x q => pairBits_qMove_inn hμ wo wi true false 0 0 1 h0 h1 h20 h21 x q⟩

/-- **A single live port, or none, needs no move.** -/
theorem single_hmove {wo wi : List (Fin n)} (rels : List QRel) (hub : Fin wo.length ⊕ Fin wi.length)
    (hdead : ∀ p, p ≠ hub → ¬ μ (posLetter wo wi p) = 2) :
    ∀ p, μ (posLetter wo wi p) = 2 → p ≠ hub → ∃ r : Fin rels.length,
      ∀ (x : WordIdx μ wo × WordIdx μ wi) q, pairBits wo wi (qMove wo wi rels[r] x) q =
        pairBits wo wi x q + (if q = hub then 1 else 0) + (if q = p then 1 else 0) :=
  fun p hp hph => absurd hp (hdead p hph)

end Patterns

/-! ## The sector laws of the patterns -/

/-- **The signs of a pair**, both generators alike or exchanged, with the scalars `i ^ e₁`, `i ^ e₂`, agree only when
the sum of the sectors is half the difference of the exponents. -/
theorem pair_signs (P₁ Q₁ P₂ Q₂ : Bool) (hPQ : (P₁ = false ∧ Q₁ = false ∧ P₂ = true ∧ Q₂ = true) ∨
      (P₁ = false ∧ Q₁ = true ∧ P₂ = true ∧ Q₂ = false)) (e₁ e₂ : Fin 4) (r r' : Bool) (so si : Fin 2)
    (h : iPow e₁ * (qdAt Q₁ r' si * qdAt P₁ r so) = iPow e₂ * (qdAt Q₂ r' si * qdAt P₂ r so)) :
    so + si = eHalf (e₁ - e₂) := by
  simp only [qdAt_eq_iPow, ← iPow_add] at h
  have h' := iPow_inj h
  clear h
  revert h'
  rcases hPQ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> cases r <;> cases r' <;> revert e₁ e₂ so si <;>
    decide

/-- The signs of a product agree only when the sector of the first output is the sum of the others. -/
theorem prod_signs (r₀ r₁ r : Bool) (s₀ s₁ s : Fin 2)
    (h : qdAt true r s * qdAt true r₁ s₁ = qdAt false r₁ s₁ * qdAt true r₀ s₀ * (qdAt false r s * qdAt false r₀ s₀)) :
    s₀ = s₁ + s := by
  cases r₀ <;> cases r₁ <;> cases r <;> fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s <;>
    first | rfl | (norm_num [qdAt, sgnOf] at h)

/-- The signs of a cap agree only at equal sectors. -/
theorem cap_signs (r₀ r₁ : Bool) (s₀ s₁ : Fin 2)
    (h : qdAt false r₁ s₁ * qdAt true r₀ s₀ = qdAt true r₁ s₁ * qdAt false r₀ s₀) : s₀ = s₁ := by
  cases r₀ <;> cases r₁ <;> fin_cases s₀ <;> fin_cases s₁ <;> first | rfl | (norm_num [qdAt, sgnOf] at h)

section Sec

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool) (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

/-- A port law with no parity sign moves the bit block with the sign of the law. -/
theorem bitBlk_qMove_one {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (r : QRel) (h : KHolds C sec rS X r) (hz : ∀ x : WordIdx C.μx wo × WordIdx C.μx wi, zSign wo wi r x = 1)
    (j : WordIdx C.dim₀ wo)
    (i : WordIdx C.dim₀ wi) (x : WordIdx C.μx wo × WordIdx C.μx wi) :
    bitBlk C.sp X j i (qMove wo wi r x).1 (qMove wo wi r x).2 =
      qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i) r *
        bitBlk C.sp X j i x.1 x.2 := by
  rw [bitBlk_qMove C sec rS X r h j i x, hz, mul_one]

/-- **The sector law of a pair** (Lemma 17.27): a nonzero bit block of a matrix satisfying the port laws of a
pair, both alike or exchanged, with the scalars `i ^ e₁`, `i ^ e₂`, has the sum of the sectors at its two ports equal
to half the difference of the exponents. -/
theorem pair_sec {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (P₁ Q₁ P₂ Q₂ : Bool) (hPQ : (P₁ = false ∧ Q₁ = false ∧ P₂ = true ∧ Q₂ = true) ∨
      (P₁ = false ∧ Q₁ = true ∧ P₂ = true ∧ Q₂ = false)) (e₁ e₂ : Fin 4) (z : Bool) (m m' : ℕ)
    (hX : ∀ r ∈ pairRels P₁ Q₁ P₂ Q₂ e₁ e₂ z m m', KHolds C sec rS X r) (j : WordIdx C.dim₀ wo)
    (i : WordIdx C.dim₀ wi) (hne : bitBlk C.sp X j i ≠ 0) :
    posSec sec wo m j + posSec sec wi m' i = eHalf (e₁ - e₂) := by
  by_contra hs
  apply hne
  refine bitBlk_eq_zero_of_two C X j i (qMove wo wi (.comm P₁ Q₁ e₁ z m m'))
    (fun y => qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i)
      (.comm P₁ Q₁ e₁ z m m') * zSign wo wi (.comm P₁ Q₁ e₁ z m m') y)
    (fun y => qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i)
      (.comm P₂ Q₂ e₂ z m m') * zSign wo wi (.comm P₂ Q₂ e₂ z m m') y)
    ?_ (fun y => bitBlk_qMove C sec rS X _ (hX (.comm P₁ Q₁ e₁ z m m') (by simp [pairRels])) j i y)
    (fun y => bitBlk_qMove C sec rS X _ (hX (.comm P₂ Q₂ e₂ z m m') (by simp [pairRels])) j i y)
  intro y h
  have h' := mul_right_cancel₀ (zSign_ne_zero wo wi (.comm P₁ Q₁ e₁ z m m') y) h
  exact hs (pair_signs P₁ Q₁ P₂ Q₂ hPQ e₁ e₂ _ _ _ _ h')

include hμ in
/-- **The sector law of a product** (Lemma 17.27): a nonzero bit block of a matrix satisfying the port laws of a product
with two-bit ports has the sector of its first output equal to the sum of the sectors of its second output and its
input. -/
theorem prod_sec {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (h0 : 0 < wo.length) (h1 : 1 < wo.length) (hi : 0 < wi.length)
    (h20 : C.μx (wo[0]'h0) = 2) (h21 : C.μx (wo[1]'h1) = 2) (h2i : C.μx (wi[0]'hi) = 2)
    (hX : ∀ r ∈ prodRels, KHolds C sec rS X r) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (hne : bitBlk C.sp X j i ≠ 0) : posSec sec wo 0 j = posSec sec wo 1 j + posSec sec wi 0 i := by
  classical
  set sO := fun m => posSec sec wo m j
  set sI := fun m => posSec sec wi m i
  have hcomp : ∀ y, qMove wo wi (.out true false 0 0 1) (qMove wo wi (.comm false false 0 false 0 0) y) =
      qMove wo wi (.comm true true 0 false 1 0) y := fun y => by
    refine pairBits_injective (hμ_le hμ) wo wi (funext fun q => ?_)
    rw [pairBits_qMove_out hμ wo wi true false 0 0 1 h0 h1 h20 h21,
      pairBits_qMove_comm hμ wo wi false false 0 false 0 0 h0 hi h20 h2i,
      pairBits_qMove_comm hμ wo wi true true 0 false 1 0 h1 hi h21 h2i]
    generalize pairBits wo wi y q = z
    split_ifs <;> simp_all [add_assoc, fin2_add_self]
  by_contra hs
  apply hne
  refine bitBlk_eq_zero_of_two C X j i (qMove wo wi (.comm true true 0 false 1 0))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) sO sI (.comm true true 0 false 1 0))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) sO sI (.out true false 0 0 1) *
      qSign (posRS rS wo) (posRS rS wi) sO sI (.comm false false 0 false 0 0))
    ?_ (fun y => bitBlk_qMove_one C sec rS X _ (hX (.comm true true 0 false 1 0) (by simp [prodRels]))
      (fun _ => rfl) j i y) (fun y => ?_)
  · intro _ h
    simp only [qSign, iPow_zero, one_mul] at h
    exact hs (prod_signs _ _ _ _ _ _ h)
  · rw [← hcomp, bitBlk_qMove_one C sec rS X _ (hX (.out true false 0 0 1) (by simp [prodRels])) (fun _ => rfl) j i,
      bitBlk_qMove_one C sec rS X _ (hX (.comm false false 0 false 0 0) (by simp [prodRels])) (fun _ => rfl) j i,
      mul_assoc]

/-- **The sector law of a cap**: a nonzero bit block of a matrix satisfying the port laws of a cap has equal sectors at
its two inputs. -/
theorem cap_sec {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (hX : ∀ r ∈ capRels, KHolds C sec rS X r) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (hne : bitBlk C.sp X j i ≠ 0) : posSec sec wi 0 i = posSec sec wi 1 i := by
  by_contra hs
  apply hne
  refine bitBlk_eq_zero_of_two C X j i (qMove wo wi (.inn true false 0 0 1))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i)
      (.inn true false 0 0 1))
    (fun _ => qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i)
      (.inn false true 0 0 1)) ?_
    (fun y => bitBlk_qMove_one C sec rS X _ (hX (.inn true false 0 0 1) (by simp [capRels])) (fun _ => rfl) j i y)
    (fun y => bitBlk_qMove_one C sec rS X _ (hX (.inn false true 0 0 1) (by simp [capRels])) (fun _ => rfl) j i y)
  intro _ h
  simp only [qSign, iPow_zero, one_mul] at h
  exact hs (cap_signs _ _ _ _ h)

end Sec

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
