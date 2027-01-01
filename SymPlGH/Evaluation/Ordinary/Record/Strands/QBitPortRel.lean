module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPorts

/-!
# The bit relations of a list of port laws

See Lemma 17.27.

The bits of a bit pair of an atom at its output and input positions (`pairBits`, with their total `bitSum`) determine
it (`pairBits_injective`) when every letter has one or two bits. The move of a port law toggles the bits at its two
ports (`pairBits_qMove_comm`, `pairBits_qMove_out`, `pairBits_qMove_inn`). The **bit relations of a list of port laws**
with the sectors `sO`, `sI` and the parity `off` (`qBitRel`) have the moves and signs of the port laws, the bit pairs
of total `off` as support and the base point at the hub (`baseBits`), which reaches the support when the port laws
toggle the hub with every other position of two bits (`q_reach`). A bit block of a matrix satisfying the port laws, with
the sectors `sO`, `sI` and its nonzero entries of total `off`, satisfies these relations (`sat_qBitRel`). Two port laws
with the same move and different signs force the block to vanish (`bitBlk_eq_zero_of_two`).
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

section Bits

variable {n : ℕ} {μ : Fin n → ℕ}

/-- The bits are `0` or `1`. -/
theorem bitAt_lt (hμ : ∀ x, μ x ≤ 2) : ∀ (w : List (Fin n)) (m : ℕ) (b : WordIdx μ w), bitAt w m b < 2
  | [], _, _ => by simp [bitAt]
  | x :: _, 0, b => lt_of_lt_of_le b.1.isLt (hμ x)
  | _ :: w, m + 1, b => bitAt_lt hμ w m b.2

/-- The bit at a position of multiplicity one is zero. -/
theorem bitAt_of_one : ∀ (w : List (Fin n)) (m : ℕ) (hm : m < w.length), μ (w[m]'hm) = 1 → ∀ b : WordIdx μ w,
    bitAt w m b = 0
  | [], _, hm, _, _ => absurd hm (by simp)
  | x :: _, 0, _, h1, b => by
    show b.1.val = 0
    have := b.1.isLt
    simp only [List.getElem_cons_zero] at h1
    omega
  | _ :: w, m + 1, hm, h1, b => bitAt_of_one w m (by simpa using hm) h1 b.2

/-- The bit past the word is `0`. -/
theorem bitAt_of_ge : ∀ (w : List (Fin n)) (m : ℕ), w.length ≤ m → ∀ b : WordIdx μ w, bitAt w m b = 0
  | [], _, _, _ => rfl
  | _ :: _, 0, hm, _ => absurd hm (by simp)
  | _ :: w, m + 1, hm, b => bitAt_of_ge w m (by simpa using hm) b.2

/-- **The toggles are involutions** when every letter has one or two bits. -/
theorem togAt_togAt (hμ : ∀ x, μ x = 1 ∨ μ x = 2) (w : List (Fin n)) (m : ℕ) (b : WordIdx μ w) :
    togAt μ w m (togAt μ w m b) = b := by
  by_cases hm : m < w.length
  · rcases hμ (w[m]'hm) with h1 | h2
    · rw [togAt_of_one w m hm h1, togAt_of_one w m hm h1]
    · refine wordBits_ext w _ _ fun k => ?_
      have e1 := bitAt_togAt w m hm h2 k (togAt μ w m b)
      have e2 := bitAt_togAt w m hm h2 m b
      have e3 := bitAt_togAt w m hm h2 k b
      have := bitAt_lt (fun x => by rcases hμ x with h | h <;> omega) w m b
      by_cases hk : k = m
      · subst hk
        simp only [↓reduceIte] at e1 e2
        omega
      · simp only [hk, ↓reduceIte] at e1 e3
        rw [e1, e3]
  · rw [togAt_of_ge w m (not_lt.mp hm), togAt_of_ge w m (not_lt.mp hm)]

/-- Toggling at a position is an involution. -/
theorem togAt_symm (hμ : ∀ x, μ x = 1 ∨ μ x = 2) (w : List (Fin n)) (m : ℕ) :
    (togAt μ w m).symm = togAt μ w m :=
  Equiv.ext fun b => (Equiv.symm_apply_eq _).mpr (togAt_togAt hμ w m b).symm


/-- **The bits of a bit pair** at the output and the input positions. -/
def pairBits (wo wi : List (Fin n)) (x : WordIdx μ wo × WordIdx μ wi) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  Sum.elim (fun p => fin2 (bitAt wo p x.1)) (fun p => fin2 (bitAt wi p x.2))

/-- **The total bit of a bit pair.** -/
def bitSum (wo wi : List (Fin n)) (x : WordIdx μ wo × WordIdx μ wi) : Fin 2 := ∑ p, pairBits wo wi x p

/-- `fin2 0 = 0`. -/
@[simp] theorem fin2_zero : fin2 0 = 0 := rfl

/-- The value of `fin2 k` is `k` for `k < 2`. -/
theorem fin2_val {k : ℕ} (h : k < 2) : (fin2 k).val = k := Nat.mod_eq_of_lt h

/-- When every multiplicity is at most two, the pair bits are injective. -/
theorem pairBits_injective (hμ : ∀ x, μ x ≤ 2) (wo wi : List (Fin n)) :
    Function.Injective (pairBits (μ := μ) wo wi) := by
  intro x y h
  have key : ∀ (w : List (Fin n)) (b b' : WordIdx μ w), (∀ p : Fin w.length, fin2 (bitAt w p b) = fin2 (bitAt w p b')) →
      b = b' := fun w b b' hp => wordBits_ext w b b' fun m => by
    by_cases hm : m < w.length
    · have e := congrArg Fin.val (hp ⟨m, hm⟩)
      rwa [fin2_val (bitAt_lt hμ w m b), fin2_val (bitAt_lt hμ w m b')] at e
    · rw [bitAt_of_ge w m (not_lt.mp hm), bitAt_of_ge w m (not_lt.mp hm)]
  exact Prod.ext (key wo x.1 y.1 fun p => congrFun h (Sum.inl p)) (key wi x.2 y.2 fun p => congrFun h (Sum.inr p))

/-- `fin2 (1 - k) = fin2 k + 1` for `k < 2`. -/
theorem fin2_one_sub {k : ℕ} (h : k < 2) : fin2 (1 - k) = fin2 k + 1 := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · omega

/-- The bit at a toggled position of two bits, as a bit. -/
theorem bitAt_togAt_fin (hμ : ∀ x, μ x ≤ 2) (w : List (Fin n)) (m : ℕ) (hm : m < w.length)
    (h2 : μ (w[m]'hm) = 2) (k : ℕ) (b : WordIdx μ w) :
    fin2 (bitAt w k (togAt μ w m b)) = fin2 (bitAt w k b) + if k = m then 1 else 0 := by
  rw [bitAt_togAt w m hm h2]
  split_ifs with hk
  · subst hk
    exact fin2_one_sub (bitAt_lt hμ w k b)
  · rw [add_zero]

variable (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

include hμ in
/-- Every multiplicity is at most two. -/
theorem hμ_le (x : Fin n) : μ x ≤ 2 := by rcases hμ x with h | h <;> omega

include hμ in
/-- **The move of a commuting port law toggles its output and its input bit.** -/
theorem pairBits_qMove_comm (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (z : Bool) (m m' : ℕ) (hm : m < wo.length)
    (hm' : m' < wi.length) (h2 : μ (wo[m]'hm) = 2) (h2' : μ (wi[m']'hm') = 2)
    (x : WordIdx μ wo × WordIdx μ wi) (q : Fin wo.length ⊕ Fin wi.length) :
    pairBits wo wi (qMove wo wi (.comm P Q e z m m') x) q =
      pairBits wo wi x q + (if q = Sum.inl ⟨m, hm⟩ then 1 else 0) + (if q = Sum.inr ⟨m', hm'⟩ then 1 else 0) := by
  rcases q with p | p
  · simp only [qMove, pairBits, Sum.elim_inl, bitAt_togAt_fin (hμ_le hμ) wo m hm h2, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, add_zero, Fin.ext_iff]
  · simp only [qMove, pairBits, Sum.elim_inr, bitAt_togAt_fin (hμ_le hμ) wi m' hm' h2', Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte, add_zero, Fin.ext_iff]

include hμ in
/-- **The move of an output port law toggles its two output bits.** -/
theorem pairBits_qMove_out (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (m m' : ℕ) (hm : m < wo.length)
    (hm' : m' < wo.length) (h2 : μ (wo[m]'hm) = 2) (h2' : μ (wo[m']'hm') = 2)
    (x : WordIdx μ wo × WordIdx μ wi) (q : Fin wo.length ⊕ Fin wi.length) :
    pairBits wo wi (qMove wo wi (.out P Q e m m') x) q =
      pairBits wo wi x q + (if q = Sum.inl ⟨m, hm⟩ then 1 else 0) + (if q = Sum.inl ⟨m', hm'⟩ then 1 else 0) := by
  rcases q with p | p
  · simp only [qMove, pairBits, Sum.elim_inl, togAt_symm hμ, bitAt_togAt_fin (hμ_le hμ) wo m hm h2,
      bitAt_togAt_fin (hμ_le hμ) wo m' hm' h2', Sum.inl.injEq, Fin.ext_iff]
    abel_nf
  · simp [qMove, pairBits]

include hμ in
/-- **The move of an input port law toggles its two input bits.** -/
theorem pairBits_qMove_inn (wo wi : List (Fin n)) (P Q : Bool) (e : Fin 4) (m m' : ℕ) (hm : m < wi.length)
    (hm' : m' < wi.length) (h2 : μ (wi[m]'hm) = 2) (h2' : μ (wi[m']'hm') = 2)
    (x : WordIdx μ wo × WordIdx μ wi) (q : Fin wo.length ⊕ Fin wi.length) :
    pairBits wo wi (qMove wo wi (.inn P Q e m m') x) q =
      pairBits wo wi x q + (if q = Sum.inr ⟨m, hm⟩ then 1 else 0) + (if q = Sum.inr ⟨m', hm'⟩ then 1 else 0) := by
  rcases q with p | p
  · simp [qMove, pairBits]
  · simp only [qMove, pairBits, Sum.elim_inr, togAt_symm hμ, bitAt_togAt_fin (hμ_le hμ) wi m hm h2,
      bitAt_togAt_fin (hμ_le hμ) wi m' hm' h2', Sum.inr.injEq, Fin.ext_iff]
    abel_nf

end Bits

/-! ## Base points and reaching the support -/

section Reach

variable {n : ℕ} {μ : Fin n → ℕ} (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

/-- The bit tuple with every bit `0`. -/
def zeroBits (h1 : ∀ x, 0 < μ x) : ∀ w : List (Fin n), WordIdx μ w
  | [] => ()
  | x :: w => (⟨0, h1 x⟩, zeroBits h1 w)

/-- The zero bits are zero at every position. -/
theorem bitAt_zeroBits (h1 : ∀ x, 0 < μ x) : ∀ (w : List (Fin n)) (m : ℕ), bitAt w m (zeroBits h1 w) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: w, m + 1 => bitAt_zeroBits h1 w m

include hμ in
/-- Every multiplicity is positive. -/
theorem pos_of_hμ (x : Fin n) : 0 < μ x := by rcases hμ x with h | h <;> omega

/-- **The base point at a hub**: every bit `0`, and the bit at the hub `1` for the odd parity. -/
def baseBits (wo wi : List (Fin n)) (hub : Fin wo.length ⊕ Fin wi.length) (off : Fin 2) :
    WordIdx μ wo × WordIdx μ wi :=
  if off = 0 then (zeroBits (pos_of_hμ hμ) wo, zeroBits (pos_of_hμ hμ) wi)
  else Sum.elim (fun p : Fin wo.length => (togAt μ wo p (zeroBits (pos_of_hμ hμ) wo), zeroBits (pos_of_hμ hμ) wi))
    (fun p : Fin wi.length => (zeroBits (pos_of_hμ hμ) wo, togAt μ wi p (zeroBits (pos_of_hμ hμ) wi))) hub

/-- The length-indexed letter of a position. -/
def posLetter (wo wi : List (Fin n)) : Fin wo.length ⊕ Fin wi.length → Fin n :=
  Sum.elim (fun p => wo[p]) (fun p => wi[p])

include hμ in
/-- The pair bits at a position of multiplicity one vanish. -/
theorem pairBits_dead (wo wi : List (Fin n)) (x : WordIdx μ wo × WordIdx μ wi) (p : Fin wo.length ⊕ Fin wi.length)
    (hp : ¬ μ (posLetter wo wi p) = 2) : pairBits wo wi x p = 0 := by
  have h1 : μ (posLetter wo wi p) = 1 := by rcases hμ (posLetter wo wi p) with h | h <;> simp_all
  rcases p with p | p
  · simp only [pairBits, Sum.elim_inl, bitAt_of_one wo p p.isLt h1, fin2_zero]
  · simp only [pairBits, Sum.elim_inr, bitAt_of_one wi p p.isLt h1, fin2_zero]

include hμ in
/-- The pair bits of the base bits at the hub. -/
theorem pairBits_baseBits (wo wi : List (Fin n)) (hub : Fin wo.length ⊕ Fin wi.length)
    (hhub : μ (posLetter wo wi hub) = 2) (off : Fin 2) (q : Fin wo.length ⊕ Fin wi.length) :
    pairBits wo wi (baseBits hμ wo wi hub off) q = if q = hub then off else 0 := by
  unfold baseBits
  split_ifs with h0 hq hq
  · rw [hq, h0]
    rcases hub with p | p <;> simp [pairBits, bitAt_zeroBits]
  · rcases q with p | p <;> simp [pairBits, bitAt_zeroBits]
  · have hoff : off = 1 := by fin_cases off <;> simp_all
    subst hq hoff
    rcases q with p | p
    · simp only [Sum.elim_inl, pairBits, bitAt_togAt_fin (hμ_le hμ) wo p p.isLt hhub, bitAt_zeroBits]
      simp
    · simp only [Sum.elim_inr, pairBits, bitAt_togAt_fin (hμ_le hμ) wi p p.isLt hhub, bitAt_zeroBits]
      simp
  · rcases hub with p | p <;> rcases q with q | q
    · simp only [Sum.elim_inl, pairBits, bitAt_togAt_fin (hμ_le hμ) wo p p.isLt hhub, bitAt_zeroBits]
      have : (q : ℕ) ≠ p := fun e => hq (congrArg Sum.inl (Fin.ext e))
      simp [this]
    · simp [pairBits, bitAt_zeroBits]
    · simp [pairBits, bitAt_zeroBits]
    · simp only [Sum.elim_inr, pairBits, bitAt_togAt_fin (hμ_le hμ) wi p p.isLt hhub, bitAt_zeroBits]
      have : (q : ℕ) ≠ p := fun e => hq (congrArg Sum.inr (Fin.ext e))
      simp [this]

include hμ in
/-- The bit sum of the base bits at the hub. -/
theorem bitSum_baseBits (wo wi : List (Fin n)) (hub : Fin wo.length ⊕ Fin wi.length)
    (hhub : μ (posLetter wo wi hub) = 2) (off : Fin 2) : bitSum wo wi (baseBits hμ wo wi hub off) = off := by
  classical
  simp only [bitSum, pairBits_baseBits hμ wo wi hub hhub off, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

include hμ in
/-- **The base point reaches every bit pair of its total** when the hub has two bits and some move toggles the hub with
every other position of two bits. -/
theorem q_reach {wo wi : List (Fin n)} {ι : Type} (mv : ι → WordIdx μ wo × WordIdx μ wi → WordIdx μ wo × WordIdx μ wi)
    (hub : Fin wo.length ⊕ Fin wi.length) (hhub : μ (posLetter wo wi hub) = 2)
    (hmove : ∀ p, μ (posLetter wo wi p) = 2 → p ≠ hub → ∃ m, ∀ x q, pairBits wo wi (mv m x) q =
      pairBits wo wi x q + (if q = hub then 1 else 0) + (if q = p then 1 else 0))
    (off : Fin 2) (y : WordIdx μ wo × WordIdx μ wi) (hy : bitSum wo wi y = off) :
    Relation.ReflTransGen (fun y z => ∃ m, z = mv m y) (baseBits hμ wo wi hub off) y :=
  reach_of_hub mv (pairBits wo wi) (pairBits_injective (hμ_le hμ) wo wi) (fun p => μ (posLetter wo wi p) = 2)
    (pairBits_dead hμ wo wi) hub hmove _ y (by
      show bitSum wo wi y = bitSum wo wi (baseBits hμ wo wi hub off)
      rw [hy, bitSum_baseBits hμ wo wi hub hhub])

/-- When no position has two bits, every bit pair is the base point. -/
theorem eq_base_of_dead (wo wi : List (Fin n)) (hub : Fin wo.length ⊕ Fin wi.length)
    (hdead : ∀ p, ¬ μ (posLetter wo wi p) = 2) (y : WordIdx μ wo × WordIdx μ wi) :
    y = baseBits hμ wo wi hub 0 := by
  refine pairBits_injective (hμ_le hμ) wo wi (funext fun p => ?_)
  rw [pairBits_dead hμ wo wi y p (hdead p), pairBits_dead hμ wo wi _ p (hdead p)]

end Reach

/-! ## The bit relations of a list of port laws -/

section Rel

variable {n : ℕ} {μ : Fin n → ℕ} (hμ : ∀ x, μ x = 1 ∨ μ x = 2)

/-- **The bit relations of a list of port laws** (Lemma 17.27, type Q) with the sectors `sO`, `sI` and the parity
`off`: the moves and signs of the port laws (with their parity signs), the bit pairs of total `off`, and a base point
reaching them. -/
def qBitRel (wo wi : List (Fin n)) (rels : List QRel) (rO rI : ℕ → Bool) (sO sI : ℕ → Fin 2) (off : Fin 2)
    (x₀ : WordIdx μ wo × WordIdx μ wi)
    (hreach : ∀ y, bitSum wo wi y = off →
      Relation.ReflTransGen (fun y z => ∃ m : Fin rels.length, z = qMove wo wi rels[m] y) x₀ y) :
    BitRel (WordIdx μ wo × WordIdx μ wi) where
  ι := Fin rels.length
  mv m := qMove wo wi rels[m]
  s m y := qSign rO rI sO sI rels[m] * zSign wo wi rels[m] y
  S := {y | bitSum wo wi y = off}
  x₀ := x₀
  reach y hy := hreach y hy

end Rel

section Sat

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- **A bit block satisfies the bit relations of its port laws** (Lemma 17.27, type Q) when the matrix satisfies the
port laws, the sectors of the pair of matrix parts are `sO`, `sI`, and the nonzero entries of the block have total
`off`. -/
theorem sat_qBitRel {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (rels : List QRel) (hX : ∀ r ∈ rels, KHolds C sec rS X r) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (sO sI : ℕ → Fin 2) (hsO : (fun m => posSec sec wo m j) = sO) (hsI : (fun m => posSec sec wi m i) = sI)
    (off : Fin 2) (hoff : ∀ y, bitBlk C.sp X j i y.1 y.2 ≠ 0 → bitSum wo wi y = off)
    (x₀ : WordIdx C.μx wo × WordIdx C.μx wi)
    (hreach : ∀ y, bitSum wo wi y = off →
      Relation.ReflTransGen (fun y z => ∃ m : Fin rels.length, z = qMove wo wi rels[m] y) x₀ y) :
    (qBitRel wo wi rels (posRS rS wo) (posRS rS wi) sO sI off x₀ hreach).Sat fun y => bitBlk C.sp X j i y.1 y.2 := by
  refine ⟨fun (m : Fin rels.length) y => ?_, fun y hy => ?_⟩
  · have := bitBlk_qMove C sec rS X rels[m] (hX _ (List.getElem_mem m.isLt)) j i y
    rw [hsO, hsI] at this
    exact this
  · by_contra hne
    exact hy (hoff y hne)

/-- **Two port laws with the same move and different signs force the bit block to vanish** (Lemma 17.27: the
two action equations give the coefficient in two ways). -/
theorem bitBlk_eq_zero_of_two {wo wi : List (Fin n)}
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (f : WordIdx C.μx wo × WordIdx C.μx wi → WordIdx C.μx wo × WordIdx C.μx wi)
    (a a' : WordIdx C.μx wo × WordIdx C.μx wi → ℂ) (ha : ∀ y, a y ≠ a' y)
    (h1 : ∀ y, bitBlk C.sp X j i (f y).1 (f y).2 = a y * bitBlk C.sp X j i y.1 y.2)
    (h2 : ∀ y, bitBlk C.sp X j i (f y).1 (f y).2 = a' y * bitBlk C.sp X j i y.1 y.2) :
    bitBlk C.sp X j i = 0 := by
  have hz : ∀ y : WordIdx C.μx wo × WordIdx C.μx wi, bitBlk C.sp X j i y.1 y.2 = 0 := fun y => by
    have e := (h1 y).symm.trans (h2 y)
    have : (a y - a' y) * bitBlk C.sp X j i y.1 y.2 = 0 := by rw [sub_mul, e, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (ha y))
  ext b' b
  exact hz (b', b)

end Sat

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
