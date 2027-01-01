module

public import SymPlGH.Hardness.Sorted.CyclesExtractFlags
public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# The code of one extraction query

See Lemma 27.12. From a complete bipartite incidence code `Ω`
(variables on the left, constraints on the right, every edge once on each
side) and a chain length `j`, the code `extractionCode` has

* one ternary left row per edge, the ring vertex of its variable end,
  with ports inner, head, tail;
* one left row per constraint of `Ω`, on the constraint ends of its edges
  in the original port order;
* `j` binary left seed rows on the chain of every edge;
* one nullary left row per isolated variable;
* binary right rows joining the tail of each ring vertex to the head of
  the previous one, and consecutive flags along each chain.

The right rows will carry the identity binary, so this is the binary
subdivision of the flag map of `CyclesExtractFlags`. It is plane whenever
`Ω` is (`extractionCode_isPlane`): its faces are the ring faces and the
original faces, its components those of `Ω`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Source
open SymPlGH.Source.Permutation

/-! ### Numbering of the flags -/

/-- The number of the code edge of a flag. -/
def flagNat {E j : ℕ} : Flag E j → ℕ
  | .inl e => e.val * (2 * j + 4)
  | .inr (e, none) => e.val * (2 * j + 4) + 1
  | .inr (e, some p) => e.val * (2 * j + 4) + 2 + p.val

/-- The number of a flag is below `E (2 j + 4)`. -/
theorem flagNat_lt {E j : ℕ} (x : Flag E j) : flagNat x < E * (2 * j + 4) := by
  have key : ∀ e : Fin E, ∀ r, r < 2 * j + 4 → e.val * (2 * j + 4) + r < E * (2 * j + 4) := by
    intro e r hr
    have := e.isLt
    nlinarith
  rcases x with e | ⟨e, _ | p⟩
  · simp [flagNat]
  · exact key e 1 (by omega)
  · have := p.isLt
    simpa [flagNat, Nat.add_assoc] using key e (2 + p.val) (by omega)

/-- The numbering of flags is injective. -/
theorem flagNat_injective {E j : ℕ} : Function.Injective (flagNat (E := E) (j := j)) := by
  have split : ∀ (e e' : Fin E) (r r' : ℕ), r < 2 * j + 4 → r' < 2 * j + 4 →
      e.val * (2 * j + 4) + r = e'.val * (2 * j + 4) + r' → e = e' ∧ r = r' := by
    intro e e' r r' hr hr' h
    have h1 : (e.val * (2 * j + 4) + r) / (2 * j + 4) = e.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    have h2 : (e'.val * (2 * j + 4) + r') / (2 * j + 4) = e'.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', zero_add]
    have he : e = e' := Fin.ext (by rw [← h1, ← h2, h])
    subst he
    exact ⟨rfl, by omega⟩
  intro x y h
  rcases x with e | ⟨e, _ | p⟩ <;> rcases y with e' | ⟨e', _ | p'⟩ <;>
    simp only [flagNat] at h
  · obtain ⟨rfl, -⟩ := split e e' 0 0 (by omega) (by omega) (by simpa using h); rfl
  · have := split e e' 0 1 (by omega) (by omega) (by simpa using h); omega
  · have := split e e' 0 (2 + p'.val) (by omega) (by have := p'.isLt; omega)
      (by simpa [Nat.add_assoc] using h); omega
  · have := split e e' 1 0 (by omega) (by omega) (by simpa using h); omega
  · obtain ⟨rfl, -⟩ := split e e' 1 1 (by omega) (by omega) h; rfl
  · have := split e e' 1 (2 + p'.val) (by omega) (by have := p'.isLt; omega)
      (by simpa [Nat.add_assoc] using h); omega
  · have := split e e' (2 + p.val) 0 (by have := p.isLt; omega) (by omega)
      (by simpa [Nat.add_assoc] using h); omega
  · have := split e e' (2 + p.val) 1 (by have := p.isLt; omega) (by omega)
      (by simpa [Nat.add_assoc] using h); omega
  · obtain ⟨rfl, h'⟩ := split e e' (2 + p.val) (2 + p'.val) (by have := p.isLt; omega)
      (by have := p'.isLt; omega) (by simpa [Nat.add_assoc] using h)
    have : p = p' := Fin.ext (by omega)
    subst this; rfl

/-- The code edge of a flag. -/
def flagEdge {E j : ℕ} (x : Flag E j) : Fin (E * (2 * j + 4)) := ⟨flagNat x, flagNat_lt x⟩

/-- There are `E (2 j + 4)` flags. -/
theorem card_flag (E j : ℕ) : Fintype.card (Flag E j) = E * (2 * j + 4) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

/-- The numbering of flags by code edges is bijective. -/
theorem flagEdge_bijective (E j : ℕ) : Function.Bijective (flagEdge (E := E) (j := j)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => flagNat_injective (congrArg Fin.val h), by rw [card_flag, Fintype.card_fin]⟩

/-- The numbering of the flags by the code edges. -/
def flagEquiv (E j : ℕ) : Flag E j ≃ Fin (E * (2 * j + 4)) :=
  Equiv.ofBijective flagEdge (flagEdge_bijective E j)

/-! ### The rotations of the incidence code -/

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (hright : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)

/-- The next edge around its variable. -/
def nL : Equiv.Perm (Fin Ω.edgeCount) :=
  SymPlGH.Bridge.transportPerm (sidePortEquiv Ω.left hleft) (rotateRowPorts Ω.left)

/-- The next edge around its constraint. -/
def nR : Equiv.Perm (Fin Ω.edgeCount) :=
  SymPlGH.Bridge.transportPerm (sidePortEquiv Ω.right hright) (rotateRowPorts Ω.right)

/-- The left rotation sends the edge at a left port to the edge at the next port of its row. -/
theorem nL_edgeAt (position : RowPort Ω.left) :
    nL Ω hleft (edgeAt Ω.left position) = edgeAt Ω.left (rotateRowPorts Ω.left position) := by
  change sidePortEquiv Ω.left hleft (rotateRowPorts Ω.left
    ((sidePortEquiv Ω.left hleft).symm (sidePortEquiv Ω.left hleft position))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The right rotation sends the edge at a right port to the edge at the next port of its row. -/
theorem nR_edgeAt (position : RowPort Ω.right) :
    nR Ω hright (edgeAt Ω.right position) = edgeAt Ω.right (rotateRowPorts Ω.right position) := by
  change sidePortEquiv Ω.right hright (rotateRowPorts Ω.right
    ((sidePortEquiv Ω.right hright).symm (sidePortEquiv Ω.right hright position))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- On a code with complete incidence, the matching rotation is `nL`
on the left darts and `nR` on the right darts. -/
theorem rotation_eq_origRot (rotation : Equiv.Perm (Dart Ω)) (hrotation : RotationMatches Ω rotation) :
    rotation = origRot (nL Ω hleft) (nR Ω hright) := by
  apply Equiv.ext
  rintro ⟨e, side⟩
  cases side
  · obtain ⟨position, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
    have h := rotation_left_port Ω rotation hrotation position
    change rotation (edgeAt Ω.left position, false) =
      origRot (nL Ω hleft) (nR Ω hright) (edgeAt Ω.left position, false)
    rw [h]
    simp only [origRot, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, nL_edgeAt]
  · obtain ⟨position, rfl⟩ := (sidePortEquiv Ω.right hright).surjective e
    have h := rotation_right_port Ω rotation hrotation position
    change rotation (edgeAt Ω.right position, true) =
      origRot (nL Ω hleft) (nR Ω hright) (edgeAt Ω.right position, true)
    rw [h]
    simp only [origRot, Equiv.coe_fn_mk, ite_true, nR_edgeAt]

/-! ### The code -/

variable (j : ℕ)

local notation "E" => Ω.edgeCount

/-- Ring vertex rows. -/
def ringRows (eqL : ℕ) : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  List.ofFn fun e : Fin Ω.edgeCount =>
    ⟨eqL, [flagEdge (.inr (e, some (iPos j))), flagEdge (.inr (e, none)), flagEdge (.inl e)]⟩

/-- Constraint rows, on the constraint ends of their edges. -/
def conRows (conL : ℕ → ℕ) : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  Ω.right.map fun r => ⟨conL r.label, r.ports.map fun e => flagEdge (.inr (e, some (qPos j)))⟩

/-- The two ports of the `i`-th seed of the chain of `e`. -/
def seedRow (seedL : ℕ) (e : Fin Ω.edgeCount) (i : Fin j) : Row (Ω.edgeCount * (2 * j + 4)) :=
  ⟨seedL, [flagEdge (.inr (e, some ⟨2 * i.val + 1, by omega⟩)),
    flagEdge (.inr (e, some ⟨2 * i.val + 2, by omega⟩))]⟩

/-- Seed rows. -/
def seedRows (seedL : ℕ) : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  (List.finRange Ω.edgeCount).flatMap fun e => List.ofFn (seedRow Ω j seedL e)

/-- Nullary rows for the isolated variables. -/
def isoRows (isoL : ℕ) : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  (Ω.left.filter fun r => r.ports.isEmpty).map fun _ => ⟨isoL, []⟩

/-- Ring edges: the tail of each ring vertex and the head of the previous. -/
def strandRows : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  List.ofFn fun e : Fin Ω.edgeCount =>
    ⟨0, [flagEdge (.inl e), flagEdge (.inr ((nL Ω hleft).symm e, none))]⟩

/-- The `t`-th edge of the chain of `e`. -/
def chainRow (e : Fin Ω.edgeCount) (t : Fin (j + 1)) : Row (Ω.edgeCount * (2 * j + 4)) :=
  ⟨0, [flagEdge (.inr (e, some ⟨2 * t.val, by omega⟩)),
    flagEdge (.inr (e, some ⟨2 * t.val + 1, by omega⟩))]⟩

/-- Chain edges. -/
def chainRows : List (Row (Ω.edgeCount * (2 * j + 4))) :=
  (List.finRange Ω.edgeCount).flatMap fun e => List.ofFn (chainRow Ω j e)

/-- **The code of one extraction query.** -/
def extractionCode (eqL isoL seedL : ℕ) (conL : ℕ → ℕ) : RawCode where
  edgeCount := Ω.edgeCount * (2 * j + 4)
  left := ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++ isoRows Ω j isoL
  right := strandRows Ω hleft j ++ chainRows Ω j

end SymPlGH.Hardness.Sorted.Cycles.Extract
