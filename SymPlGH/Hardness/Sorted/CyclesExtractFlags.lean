module

public import SymPlGH.Source.BipartiteDegreeTwoCompression
public import SymPlGH.Source.Permutation.PermutationOrbitSum
public import SymPlGH.Source.Permutation.PermutationFirstReturnOrbitCount

/-!
# The flag system of the extraction networks

Lemma 27.12: the network of one query. Start from a
bipartite map whose edges `e` join a variable end and a constraint end,
with rotations `nL` at the variables and `nR` at the constraints (both
read as permutations of the edges). Expand every variable into a ring:
each variable end of an edge becomes a three-port vertex with a tail, a
head and an inner port, consecutive ring vertices joined tail to head.
Replace every edge by a chain of `j` two-port seed vertices between the
inner port and the constraint end. Constraints keep their rotation.

The flags are `Fin E ⊕ (Fin E × Option (Fin (2j+2)))`: `inl e` is the
tail of the ring vertex of `e`, `inr (e, none)` its head, and
`inr (e, some p)` the `p`-th flag along the chain of `e` (`0` the inner
port, `2i+1, 2i+2` the two ports of the `i`-th seed, `2j+1` the
constraint end).

* `face_eq`: the face permutation is the sum of the inverse variable
  rotation on the tails (one ring face per variable) and a permutation
  of the chain flags;
* `alt_orbitCount`: the latter has exactly as many orbits as the face
  permutation `ρ ∘ flip` of the original map (each original face walk
  becomes one face walk of the expansion);
* `componentCount_eq`: the components agree with those of the original
  map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Source SymPlGH.Source.Permutation

variable {E : ℕ} (j : ℕ)

/-- The flags of the expansion. -/
abbrev Flag (E j : ℕ) := Fin E ⊕ (Fin E × Option (Fin (2 * j + 2)))

/-- The last chain position, the constraint end. -/
def qPos : Fin (2 * j + 2) := ⟨2 * j + 1, by omega⟩

/-- The inner port. -/
def iPos : Fin (2 * j + 2) := ⟨0, by omega⟩

/-- The other port of the same seed (positions `1, …, 2j`). -/
def seedSwap (p : Fin (2 * j + 2)) : Fin (2 * j + 2) :=
  if h : p.val % 2 = 1 ∧ p.val + 1 < 2 * j + 2 then ⟨p.val + 1, h.2⟩
  else ⟨p.val - 1, by have := p.isLt; omega⟩

/-- The other flag of the same chain edge. -/
def chainMate (p : Fin (2 * j + 2)) : Fin (2 * j + 2) :=
  if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.isLt; omega⟩
  else ⟨p.val - 1, by have := p.isLt; omega⟩

/-- The chain mate pairs each even position with the next one. -/
theorem chainMate_val (p : Fin (2 * j + 2)) :
    (chainMate j p).val = if p.val % 2 = 0 then p.val + 1 else p.val - 1 := by
  unfold chainMate; split_ifs <;> rfl

/-- The seed swap pairs each odd position with the next one, within range. -/
theorem seedSwap_val (p : Fin (2 * j + 2)) :
    (seedSwap j p).val = if p.val % 2 = 1 ∧ p.val + 1 < 2 * j + 2 then p.val + 1 else p.val - 1 := by
  unfold seedSwap; split_ifs <;> rfl

/-- The chain mate sends `2 t` to `2 t + 1`. -/
theorem chainMate_even (t : ℕ) (ht : 2 * t < 2 * j + 2) :
    (chainMate j ⟨2 * t, ht⟩).val = 2 * t + 1 := by
  rw [chainMate_val]; simp

/-- The chain mate sends `2 t + 1` to `2 t`. -/
theorem chainMate_odd (t : ℕ) (ht : 2 * t + 1 < 2 * j + 2) :
    (chainMate j ⟨2 * t + 1, ht⟩).val = 2 * t := by
  rw [chainMate_val]; simp [show (2 * t + 1) % 2 = 1 by omega]

/-- The chain mate is an involution. -/
theorem chainMate_chainMate (p : Fin (2 * j + 2)) : chainMate j (chainMate j p) = p := by
  apply Fin.ext
  rw [chainMate_val, chainMate_val]
  split_ifs <;> omega

/-- Away from the two ends, the seed swap is an involution. -/
theorem seedSwap_seedSwap (p : Fin (2 * j + 2)) (_h0 : p.val ≠ 0) (hq : p.val ≠ 2 * j + 1) :
    seedSwap j (seedSwap j p) = p := by
  have := p.isLt
  apply Fin.ext
  rw [seedSwap_val, seedSwap_val]
  split_ifs <;> omega

/-- Away from the two ends, the seed swap avoids zero. -/
theorem seedSwap_ne_zero (p : Fin (2 * j + 2)) (h0 : p.val ≠ 0) (hq : p.val ≠ 2 * j + 1) :
    (seedSwap j p).val ≠ 0 := by
  have := p.isLt
  rw [seedSwap_val]; split_ifs <;> omega

/-- Away from the two ends, the seed swap avoids the last position. -/
theorem seedSwap_ne_q (p : Fin (2 * j + 2)) (_h0 : p.val ≠ 0) (_hq : p.val ≠ 2 * j + 1) :
    (seedSwap j p).val ≠ 2 * j + 1 := by
  have := p.isLt
  rw [seedSwap_val]; split_ifs <;> omega

variable {j}

/-- The vertex rotation of a chain flag. -/
def chainLeft (nR : Equiv.Perm (Fin E)) (x : Fin E × Fin (2 * j + 2)) : Flag E j :=
  if x.2.val = 0 then .inr (x.1, none)
  else if x.2.val = 2 * j + 1 then .inr (nR x.1, some (qPos j))
  else .inr (x.1, some (seedSwap j x.2))

/-- The inverse vertex rotation of a chain flag. -/
def chainLeftInv (nR : Equiv.Perm (Fin E)) (x : Fin E × Fin (2 * j + 2)) : Flag E j :=
  if x.2.val = 0 then .inl x.1
  else if x.2.val = 2 * j + 1 then .inr (nR.symm x.1, some (qPos j))
  else .inr (x.1, some (seedSwap j x.2))

/-- **The vertex rotation**: tail, inner, head around each ring vertex;
the two ports of each seed exchanged; the constraint ends rotated by `nR`. -/
def leftFun (nR : Equiv.Perm (Fin E)) : Flag E j → Flag E j
  | .inl e => .inr (e, some (iPos j))
  | .inr (e, none) => .inl e
  | .inr (e, some p) => chainLeft nR (e, p)

/-- The inverse of the left permutation on the flags of the extraction network. -/
def leftInvFun (nR : Equiv.Perm (Fin E)) : Flag E j → Flag E j
  | .inl e => .inr (e, none)
  | .inr (e, none) => .inr (e, some (iPos j))
  | .inr (e, some p) => chainLeftInv nR (e, p)

/-- The inverse left map undoes the left map. -/
theorem leftInv_left (nR : Equiv.Perm (Fin E)) (x : Flag E j) :
    leftInvFun nR (leftFun nR x) = x := by
  rcases x with e | ⟨e, _ | p⟩
  · simp [leftFun, leftInvFun, chainLeftInv, iPos]
  · rfl
  · by_cases h0 : p.val = 0
    · have hp : p = iPos j := Fin.ext h0
      subst hp
      simp [leftFun, chainLeft, leftInvFun, iPos]
    · by_cases hq : p.val = 2 * j + 1
      · have hp : p = qPos j := Fin.ext hq
        subst hp
        simp [leftFun, chainLeft, leftInvFun, chainLeftInv, qPos]
      · simp only [leftFun, chainLeft, h0, hq, ite_false]
        simp only [leftInvFun, chainLeftInv, seedSwap_ne_zero j p h0 hq,
          seedSwap_ne_q j p h0 hq, ite_false, seedSwap_seedSwap j p h0 hq]

/-- The left map undoes the inverse left map. -/
theorem left_leftInv (nR : Equiv.Perm (Fin E)) (x : Flag E j) :
    leftFun nR (leftInvFun nR x) = x := by
  rcases x with e | ⟨e, _ | p⟩
  · rfl
  · simp [leftFun, leftInvFun, chainLeft, iPos]
  · by_cases h0 : p.val = 0
    · have hp : p = iPos j := Fin.ext h0
      subst hp
      simp [leftFun, leftInvFun, chainLeftInv, iPos]
    · by_cases hq : p.val = 2 * j + 1
      · have hp : p = qPos j := Fin.ext hq
        subst hp
        simp [leftFun, chainLeft, leftInvFun, chainLeftInv, qPos]
      · simp only [leftInvFun, chainLeftInv, h0, hq, ite_false]
        simp only [leftFun, chainLeft, seedSwap_ne_zero j p h0 hq,
          seedSwap_ne_q j p h0 hq, ite_false, seedSwap_seedSwap j p h0 hq]

/-- The vertex rotation as a permutation. -/
def leftPerm (nR : Equiv.Perm (Fin E)) : Equiv.Perm (Flag E j) where
  toFun := leftFun nR
  invFun := leftInvFun nR
  left_inv := leftInv_left nR
  right_inv := left_leftInv nR

/-- **The edge pairing**: tail of `e` with the head of the previous ring
vertex, consecutive flags along each chain. -/
def rightFun (nL : Equiv.Perm (Fin E)) : Flag E j → Flag E j
  | .inl e => .inr (nL.symm e, none)
  | .inr (e, none) => .inl (nL e)
  | .inr (e, some p) => .inr (e, some (chainMate j p))

/-- The right map on flags is an involution. -/
theorem right_right (nL : Equiv.Perm (Fin E)) (x : Flag E j) :
    rightFun nL (rightFun nL x) = x := by
  rcases x with e | ⟨e, _ | p⟩
  · simp [rightFun]
  · simp [rightFun]
  · simp [rightFun, chainMate_chainMate]

/-- The right permutation of the flags of the extraction network, an involution. -/
def rightPerm (nL : Equiv.Perm (Fin E)) : Equiv.Perm (Flag E j) where
  toFun := rightFun nL
  invFun := rightFun nL
  left_inv := right_right nL
  right_inv := right_right nL

/-- The flag system of the expansion. -/
def system (nL nR : Equiv.Perm (Fin E)) : PermutationSystem (Flag E j) :=
  ⟨leftPerm nR, rightPerm nL⟩

/-- The face step on chain flags and heads. -/
def altFun (nL nR : Equiv.Perm (Fin E)) : Fin E × Option (Fin (2 * j + 2)) →
    Fin E × Option (Fin (2 * j + 2))
  | (e, none) => (nL e, some (iPos j))
  | (e, some p) =>
      if (chainMate j p).val = 0 then (e, none)
      else if (chainMate j p).val = 2 * j + 1 then (nR e, some (qPos j))
      else (e, some (seedSwap j (chainMate j p)))

/-- The face permutation of the flag system sends the marked flag of an edge `e` to the marked flag
    of `nL⁻¹ e`. -/
theorem face_apply_inl (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    ((system (j := j) nL nR).left * (system (j := j) nL nR).right) (Sum.inl e) =
      Sum.inl (nL.symm e) := rfl

/-- The face permutation of the flag system sends a chain flag `x` to the chain flag `altFun x`. -/
theorem face_apply_inr (nL nR : Equiv.Perm (Fin E)) (x : Fin E × Option (Fin (2 * j + 2))) :
    ((system (j := j) nL nR).left * (system (j := j) nL nR).right) (Sum.inr x) =
      Sum.inr (altFun nL nR x) := by
  rcases x with ⟨e, _ | p⟩
  · rfl
  · change leftFun nR (.inr (e, some (chainMate j p))) = _
    simp only [leftFun, chainLeft, altFun]
    split_ifs <;> rfl

/-- The alternating map on flags is injective. -/
theorem altFun_injective (nL nR : Equiv.Perm (Fin E)) :
    Function.Injective (altFun (j := j) nL nR) := by
  intro x y hxy
  have h : ((system (j := j) nL nR).left * (system (j := j) nL nR).right) (Sum.inr x) =
      ((system (j := j) nL nR).left * (system (j := j) nL nR).right) (Sum.inr y) := by
    rw [face_apply_inr, face_apply_inr, hxy]
  exact Sum.inr_injective (Equiv.injective _ h)

/-- The face permutation on chain flags and heads. -/
def alt (nL nR : Equiv.Perm (Fin E)) : Equiv.Perm (Fin E × Option (Fin (2 * j + 2))) :=
  Equiv.ofBijective (altFun nL nR) (Finite.injective_iff_bijective.mp (altFun_injective nL nR))

/-- **The face permutation** splits into one ring face per variable
orbit and the faces through the chains. -/
theorem face_eq (nL nR : Equiv.Perm (Fin E)) :
    (system (j := j) nL nR).left * (system (j := j) nL nR).right =
      Equiv.Perm.sumCongr nL.symm (alt nL nR) := by
  ext x
  rcases x with e | x
  · rw [face_apply_inl]; rfl
  · rw [face_apply_inr]; rfl

/-! ### First return of the chain faces to the original darts -/

/-- The original face permutation `ρ ∘ flip` on darts `(e, side)`. -/
def origFace (nL nR : Equiv.Perm (Fin E)) : Equiv.Perm (Fin E × Bool) where
  toFun x := if x.2 then (nL x.1, false) else (nR x.1, true)
  invFun x := if x.2 then (nR.symm x.1, false) else (nL.symm x.1, true)
  left_inv x := by rcases x with ⟨e, _ | _⟩ <;> simp
  right_inv x := by rcases x with ⟨e, _ | _⟩ <;> simp

/-- The marks: the inner port for the variable end, the last chain
flag for the constraint end. -/
def mark (x : Fin E × Bool) : Fin E × Option (Fin (2 * j + 2)) :=
  if x.2 then (x.1, some (qPos j)) else (x.1, some (iPos j))

/-- The marking of flags is injective. -/
theorem mark_injective : Function.Injective (mark (E := E) (j := j)) := by
  rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ h <;> simp [mark, qPos, iPos, Fin.ext_iff] at h ⊢ <;> omega

/-- The alternating permutation applies the alternating map. -/
theorem alt_apply (nL nR : Equiv.Perm (Fin E)) (x) : alt (j := j) nL nR x = altFun nL nR x := rfl

/-- The alternating map at an even chain position moves up the chain. -/
theorem altFun_even (nL nR : Equiv.Perm (Fin E)) (e : Fin E) (t : ℕ) (ht : t < j) :
    altFun (j := j) nL nR (e, some ⟨2 * t, by omega⟩) = (e, some ⟨2 * t + 2, by omega⟩) := by
  have h1 := chainMate_even (j := j) t (by omega)
  simp only [altFun]
  split_ifs with ha hb
  · omega
  · omega
  · simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff, seedSwap_val, h1]
    split_ifs <;> omega

/-- The alternating map sends position `2 j` of an edge `e` to position `2 j + 1` of the edge `nR
    e`. -/
theorem altFun_last (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    altFun (j := j) nL nR (e, some ⟨2 * j, by omega⟩) = (nR e, some (qPos j)) := by
  have h1 := chainMate_even (j := j) j (by omega)
  simp only [altFun]
  split_ifs with ha
  · omega
  · rfl

/-- The alternating map at an odd chain position moves down the chain. -/
theorem altFun_odd (nL nR : Equiv.Perm (Fin E)) (e : Fin E) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ j) :
    altFun (j := j) nL nR (e, some ⟨2 * t + 1, by omega⟩) = (e, some ⟨2 * t - 1, by omega⟩) := by
  have h1 := chainMate_odd (j := j) t (by omega)
  simp only [altFun]
  split_ifs with ha hb
  · omega
  · omega
  · simp only [Prod.mk.injEq, Option.some.injEq, true_and, Fin.ext_iff, seedSwap_val, h1]
    split_ifs <;> omega

/-- The alternating map sends position one of an edge to the head flag of that edge. -/
theorem altFun_one (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    altFun (j := j) nL nR (e, some ⟨1, by omega⟩) = (e, none) := by
  have h1 : (chainMate j ⟨1, by omega⟩).val = 0 := chainMate_odd (j := j) 0 (by omega)
  simp only [altFun]
  split_ifs <;> rfl

/-- For `t ≤ j`, the `t`-th iterate of the alternating permutation sends position `0` of an edge to
    position `2 t` of that edge. -/
theorem alt_pow_even (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    ∀ t : ℕ, (ht : t ≤ j) → (alt (j := j) nL nR ^ t) (e, some (iPos j)) =
      (e, some ⟨2 * t, by omega⟩)
  | 0, _ => by simp [iPos]
  | t + 1, ht => by
    rw [pow_succ', Equiv.Perm.mul_apply, alt_pow_even nL nR e t (by omega), alt_apply,
      altFun_even nL nR e t (by omega)]
    congr 3

/-- For `t ≤ j`, the `t`-th iterate of the alternating permutation sends position `2 j + 1` of an
    edge to position `2 (j - t) + 1` of that edge. -/
theorem alt_pow_odd (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    ∀ t : ℕ, (ht : t ≤ j) → (alt (j := j) nL nR ^ t) (e, some (qPos j)) =
      (e, some ⟨2 * (j - t) + 1, by omega⟩)
  | 0, _ => by simp [qPos]
  | t + 1, ht => by
    rw [pow_succ', Equiv.Perm.mul_apply, alt_pow_odd nL nR e t (by omega), alt_apply,
      altFun_odd nL nR e (j - t) (by omega) (by omega)]
    congr 3
    omega

/-- The `(j + 1)`-st iterate of the alternating permutation sends position `0` of an edge `e` to
    position `2 j + 1` of the edge `nR e`. -/
theorem alt_mark_false (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    (alt (j := j) nL nR ^ (j + 1)) (e, some (iPos j)) = (nR e, some (qPos j)) := by
  rw [pow_succ', Equiv.Perm.mul_apply, alt_pow_even nL nR e j le_rfl, alt_apply, altFun_last]

/-- The `(j + 1)`-st iterate of the alternating permutation sends position `2 j + 1` of an edge to
    the head flag of that edge. -/
theorem alt_pow_head (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    (alt (j := j) nL nR ^ (j + 1)) (e, some (qPos j)) = (e, none) := by
  rw [pow_succ', Equiv.Perm.mul_apply, alt_pow_odd nL nR e j le_rfl, alt_apply]
  have h : (⟨2 * (j - j) + 1, by omega⟩ : Fin (2 * j + 2)) = ⟨1, by omega⟩ := by
    ext; simp
  rw [h, altFun_one]

/-- The `(j + 2)`-nd iterate of the alternating permutation sends position `2 j + 1` of an edge `e`
    to position `0` of the edge `nL e`. -/
theorem alt_mark_true (nL nR : Equiv.Perm (Fin E)) (e : Fin E) :
    (alt (j := j) nL nR ^ (j + 2)) (e, some (qPos j)) = (nL e, some (iPos j)) := by
  rw [pow_succ', Equiv.Perm.mul_apply, alt_pow_head, alt_apply]
  rfl

/-- The alternating flag system has the first-return property on the embedding. -/
theorem firstReturn (nL nR : Equiv.Perm (Fin E)) :
    FirstReturnOnEmbedding (alt (j := j) nL nR) (origFace nL nR) mark := by
  rintro ⟨e, _ | _⟩
  · refine ⟨j + 1, by omega, ?_, ?_⟩
    · simp only [mark, Bool.false_eq_true, ite_false, origFace, Equiv.coe_fn_mk]
      exact alt_mark_false nL nR e
    · intro t ht0 htj y
      simp only [mark, Bool.false_eq_true, ite_false]
      rw [alt_pow_even nL nR e t (by omega)]
      rcases y with ⟨e', _ | _⟩ <;> simp [qPos, iPos, Fin.ext_iff] <;> omega
  · refine ⟨j + 2, by omega, ?_, ?_⟩
    · simp only [mark, ite_true, origFace, Equiv.coe_fn_mk]
      exact alt_mark_true nL nR e
    · intro t ht0 htj y
      simp only [mark, ite_true]
      by_cases htle : t ≤ j
      · rw [alt_pow_odd nL nR e t htle]
        rcases y with ⟨e', _ | _⟩
        · simp [iPos, Fin.ext_iff]
        · simp only [ite_true, qPos, ne_eq, Prod.mk.injEq, Option.some.injEq, Fin.ext_iff, not_and]
          intro _
          omega
      · have ht : t = j + 1 := by omega
        subst ht
        rw [alt_pow_head]
        rcases y with ⟨e', _ | _⟩ <;> simp

/-- Every flag of an edge is an iterate of the alternating permutation from its mark. -/
theorem alt_cover (nL nR : Equiv.Perm (Fin E)) (x : Fin E × Option (Fin (2 * j + 2))) :
    ∃ m, (alt (j := j) nL nR).SameCycle x (mark m) := by
  rcases x with ⟨e, _ | p⟩
  · refine ⟨(nL e, false), ⟨1, ?_⟩⟩
    simp [alt_apply, altFun, mark]
  · obtain ⟨t, ht⟩ : ∃ t, p.val = 2 * t ∨ p.val = 2 * t + 1 := ⟨p.val / 2, by omega⟩
    rcases ht with ht | ht
    · refine ⟨(e, false), Equiv.Perm.SameCycle.symm ⟨t, ?_⟩⟩
      have htj : t ≤ j := by have := p.isLt; omega
      simp only [mark, Bool.false_eq_true, ite_false, zpow_natCast]
      rw [alt_pow_even nL nR e t htj]
      congr 2; exact Fin.ext ht.symm
    · refine ⟨(e, true), Equiv.Perm.SameCycle.symm ⟨(j - t : ℕ), ?_⟩⟩
      have htj : t ≤ j := by have := p.isLt; omega
      simp only [mark, ite_true, zpow_natCast]
      rw [alt_pow_odd nL nR e (j - t) (by omega)]
      congr 2; apply Fin.ext; simp only; omega

/-- **Each original face walk is one face walk of the expansion.** -/
theorem alt_orbitCount (nL nR : Equiv.Perm (Fin E)) :
    orbitCount (alt (j := j) nL nR) = orbitCount (origFace nL nR) :=
  (firstReturn nL nR).orbitCount_eq_of_cover mark_injective (alt_cover nL nR)

/-- **The faces of the expansion**: one per variable orbit, and one per
original face. -/
theorem face_orbitCount (nL nR : Equiv.Perm (Fin E)) :
    orbitCount ((system (j := j) nL nR).left * (system (j := j) nL nR).right) =
      orbitCount nL + orbitCount (origFace nL nR) := by
  rw [face_eq, orbitCount_sumCongr, alt_orbitCount]
  congr 1
  exact orbitCount_inv nL

/-! ### Components -/

/-- The rotation of the original map on darts `(e, side)`. -/
def origRot (nL nR : Equiv.Perm (Fin E)) : Equiv.Perm (Fin E × Bool) where
  toFun x := if x.2 then (nR x.1, true) else (nL x.1, false)
  invFun x := if x.2 then (nR.symm x.1, true) else (nL.symm x.1, false)
  left_inv x := by rcases x with ⟨e, _ | _⟩ <;> simp
  right_inv x := by rcases x with ⟨e, _ | _⟩ <;> simp

/-- The edge flip of the original map. -/
def flipSide : Equiv.Perm (Fin E × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The original map as a permutation system. -/
def origSystem (nL nR : Equiv.Perm (Fin E)) : PermutationSystem (Fin E × Bool) :=
  ⟨origRot nL nR, flipSide⟩

/-- The face permutation of the original map is the product of the left and right maps of its flag
    system. -/
theorem origFace_eq (nL nR : Equiv.Perm (Fin E)) :
    origFace nL nR = (origSystem nL nR).left * (origSystem nL nR).right := by
  ext ⟨e, _ | _⟩ <;> simp [origFace, origSystem, origRot, flipSide]

/-- The original dart of a flag. -/
def proj : Flag E j → Fin E × Bool
  | .inl e => (e, false)
  | .inr (e, none) => (e, false)
  | .inr (e, some p) => if p.val = 2 * j + 1 then (e, true) else (e, false)

/-- A step of the flag system projects to a step of the original system or stays on an edge. -/
theorem proj_step (nL nR : Equiv.Perm (Fin E)) (x y : Flag E j)
    (h : (system (j := j) nL nR).Step x y) :
    (origSystem nL nR).Connected (proj x) (proj y) := by
  have rotStep : ∀ d, (origSystem nL nR).Connected d (origRot nL nR d) :=
    fun d => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have rotStepInv : ∀ d, (origSystem nL nR).Connected d ((origRot nL nR).symm d) := by
    intro d
    have := rotStep ((origRot nL nR).symm d)
    rw [Equiv.apply_symm_apply] at this
    exact Relation.EqvGen.symm _ _ this
  rcases h with h | h <;> subst h
  · rcases x with e | ⟨e, _ | p⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
    · change (origSystem nL nR).Connected (proj (Sum.inr (e, some p))) (proj (chainLeft nR (e, p)))
      simp only [chainLeft]
      split_ifs with h0 hq
      · simp [proj, h0]; exact Relation.EqvGen.refl _
      · simp only [proj, hq, ite_true, qPos]
        exact rotStep (e, true)
      · simp only [proj, hq, ite_false, seedSwap_ne_q j p h0 hq]
        exact Relation.EqvGen.refl _
  · rcases x with e | ⟨e, _ | p⟩
    · change (origSystem nL nR).Connected (e, false) (nL.symm e, false)
      exact rotStepInv (e, false)
    · change (origSystem nL nR).Connected (e, false) (nL e, false)
      exact rotStep (e, false)
    · change (origSystem nL nR).Connected (proj (Sum.inr (e, some p)))
        (proj (Sum.inr (e, some (chainMate j p))))
      have hm := chainMate_val j p
      have hp := p.isLt
      simp only [proj]
      by_cases hq : p.val = 2 * j + 1
      · have hc : (chainMate j p).val ≠ 2 * j + 1 := by rw [hm]; split_ifs <;> omega
        simp only [hq, ite_true, hc, ite_false]
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · by_cases hc : (chainMate j p).val = 2 * j + 1
        · simp only [hq, ite_false, hc, ite_true]
          exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · simp only [hq, ite_false, hc]
          exact Relation.EqvGen.refl _

/-- The flag of an original dart. -/
def emb (d : Fin E × Bool) : Flag E j := .inr (mark d)

/-- Every chain flag is connected in the flag system to each of its iterates under the alternating
    permutation. -/
theorem face_pow_inr (nL nR : Equiv.Perm (Fin E)) :
    ∀ (n : ℕ) (y : Fin E × Option (Fin (2 * j + 2))), (system (j := j) nL nR).Connected (Sum.inr y)
      (Sum.inr ((alt nL nR ^ n) y)) := by
  have face : ∀ x, (system (j := j) nL nR).Connected x
      (((system (j := j) nL nR).left * (system (j := j) nL nR).right) x) := by
    intro x
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
      (Relation.EqvGen.rel _ _ (Or.inl rfl))
  intro n
  induction n with
  | zero => intro y; exact Relation.EqvGen.refl _
  | succ n ih =>
    intro y
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine Relation.EqvGen.trans _ _ _ (ih y) ?_
    have := face (Sum.inr ((alt nL nR ^ n) y))
    rwa [face_apply_inr] at this

/-- A step of the original system embeds as a connection of the flag system. -/
theorem emb_step (nL nR : Equiv.Perm (Fin E)) (a b : Fin E × Bool)
    (h : (origSystem nL nR).Step a b) :
    (system (j := j) nL nR).Connected (emb a) (emb b) := by
  have face_pow_inr := face_pow_inr (j := j) nL nR
  rcases h with h | h <;> subst h
  · rcases a with ⟨e, _ | _⟩
    · -- (e, false) to (nL e, false): through the face walk of the constraint end
      have h1 := face_pow_inr (j + 2) (e, some (qPos j))
      rw [alt_mark_true] at h1
      have h2 := face_pow_inr (j + 1) (e, some (iPos j))
      rw [alt_mark_false] at h2
      -- the inner port of `e` and its constraint end are on one chain
      have hchain : (system (j := j) nL nR).Connected (Sum.inr (e, some (iPos j)))
          (Sum.inr (e, some (qPos j))) := by
        have := face_pow_inr (j + 1) (e, some (qPos j))
        rw [alt_pow_head] at this
        have h3 : (system (j := j) nL nR).Connected (Sum.inr (e, none))
            (Sum.inr (e, some (iPos j))) :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ this h3)
      exact Relation.EqvGen.trans _ _ _ hchain h1
    · -- (e, true) to (nR e, true): one vertex rotation step
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      change leftFun nR (Sum.inr (e, some (qPos j))) = Sum.inr (nR e, some (qPos j))
      simp [leftFun, chainLeft, qPos]
  · rcases a with ⟨e, _ | _⟩
    · have := face_pow_inr (j + 1) (e, some (qPos j))
      rw [alt_pow_head] at this
      have h3 : (system (j := j) nL nR).Connected (Sum.inr (e, none))
          (Sum.inr (e, some (iPos j))) :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ this h3)
    · have := face_pow_inr (j + 1) (e, some (qPos j))
      rw [alt_pow_head] at this
      have h3 : (system (j := j) nL nR).Connected (Sum.inr (e, none))
          (Sum.inr (e, some (iPos j))) :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ this h3

/-- Every flag is connected to the embedding of its projection. -/
theorem connected_emb_proj (nL nR : Equiv.Perm (Fin E)) (x : Flag E j) :
    (system (j := j) nL nR).Connected x (emb (proj x)) := by
  have face_pow_inr := face_pow_inr (j := j) nL nR
  rcases x with e | ⟨e, _ | p⟩
  · -- tail to inner port: one vertex rotation step
    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · -- head to tail to inner port
    exact Relation.EqvGen.trans _ (Sum.inl e) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      (Relation.EqvGen.rel _ _ (Or.inl rfl))
  · obtain ⟨t, ht⟩ : ∃ t, p.val = 2 * t ∨ p.val = 2 * t + 1 := ⟨p.val / 2, by omega⟩
    have hp := p.isLt
    rcases ht with ht | ht
    · have htj : t ≤ j := by omega
      have h1 := face_pow_inr t (e, some (iPos j))
      rw [alt_pow_even nL nR e t htj] at h1
      have hpe : p = ⟨2 * t, by omega⟩ := Fin.ext ht
      have hq : p.val ≠ 2 * j + 1 := by omega
      simp only [emb, proj, hq, ite_false, mark, Bool.false_eq_true]
      rw [hpe]
      exact Relation.EqvGen.symm _ _ h1
    · have htj : t ≤ j := by omega
      have h1 := face_pow_inr (j - t) (e, some (qPos j))
      rw [alt_pow_odd nL nR e (j - t) (by omega)] at h1
      have hpe : p = ⟨2 * (j - (j - t)) + 1, by omega⟩ := Fin.ext (by simp only; omega)
      by_cases hq : p.val = 2 * j + 1
      · have : p = qPos j := Fin.ext hq
        subst this
        simp only [emb, proj, qPos, ite_true, mark]
        exact Relation.EqvGen.refl _
      · simp only [emb, proj, hq, ite_false, mark, Bool.false_eq_true]
        -- odd non-final positions lie on the walk from the constraint end to the inner port
        have hhead := face_pow_inr (j + 1) (e, some (qPos j))
        rw [alt_pow_head] at hhead
        have h3 : (system (j := j) nL nR).Connected (Sum.inr (e, none))
            (Sum.inr (e, some (iPos j))) :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        rw [hpe]
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
          (Relation.EqvGen.trans _ _ _ hhead h3)

/-- **The expansion has the components of the original map.** -/
noncomputable def componentQuotientEquiv (nL nR : Equiv.Perm (Fin E)) :
    (origSystem nL nR).ComponentQuotient ≃ (system (j := j) nL nR).ComponentQuotient := by
  let map : (origSystem nL nR).ComponentQuotient → (system (j := j) nL nR).ComponentQuotient :=
    Quotient.lift (fun d => ⟦emb d⟧) (by
      intro a b h
      exact Quotient.sound (Permutation.eqvGen_map_of_rel emb (emb_step nL nR) h))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro a b hab
    revert hab
    refine Quotient.inductionOn₂ a b ?_
    intro a b hab
    change (⟦emb a⟧ : (system (j := j) nL nR).ComponentQuotient) = ⟦emb b⟧ at hab
    apply Quotient.sound
    have h := Permutation.eqvGen_map_of_rel proj (proj_step nL nR) (Quotient.exact hab)
    have pa : proj (emb (j := j) a) = a := by
      rcases a with ⟨e, _ | _⟩ <;> simp [emb, proj, mark, qPos, iPos]
    have pb : proj (emb (j := j) b) = b := by
      rcases b with ⟨e, _ | _⟩ <;> simp [emb, proj, mark, qPos, iPos]
    rwa [pa, pb] at h
  · intro x
    refine Quotient.inductionOn x ?_
    intro x
    exact ⟨⟦proj x⟧, Quotient.sound (Relation.EqvGen.symm _ _ (connected_emb_proj nL nR x))⟩

/-- The flag system of the extraction network has as many components as the flag system of the
    original map. -/
theorem componentCount_eq (nL nR : Equiv.Perm (Fin E)) :
    (system (j := j) nL nR).componentCount = (origSystem nL nR).componentCount :=
  (Nat.card_congr (componentQuotientEquiv nL nR)).symm

end SymPlGH.Hardness.Sorted.Cycles.Extract
