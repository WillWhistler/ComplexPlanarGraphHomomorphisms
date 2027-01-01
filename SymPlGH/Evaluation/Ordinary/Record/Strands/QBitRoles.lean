module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGood
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr

/-!
# The port laws of the roles and readers of a type Q record

See Lemma 17.27.

The port laws of every role (`roleRels`, read off the unit laws of `CutUnitLawProps` with the odd generators in place
of the matrix units; at an edge the scalars `i(-1)^{u'}` of rule 3 for the bits `u = (u'_R, u'_L)` of the two blocks
and the parity of the input) and of every reader (a pair, both generators alike), with their hubs (`roleSide`,
`roleM`, `hubPos`) and the offsets of the sectors (`roleδ`: the shift `u'_R + u'_L` at the output of an edge). On the
bit coordinates of type Q, with two bits on `A` and on the odd letters and one bit on the lines, the port data of
every atom are good (`role_good`, `atom_good`). So a family of atoms whose Kronecker forms satisfy their port laws
and whose nonzero bit blocks have the total of the atom has its bit split, with the sectors of the hubs as twists
(`bitBlocks_atoms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- **The exponent of the scalar `i(-1)^{u'}`** of an edge law (Lemma 17.27). -/
def qEdgeExp (u : Fin 2) : Fin 4 := 1 + 2 * f4 u

/-- Halving the difference of the edge exponents of `u` and `v` gives `u + v`. -/
theorem eHalf_qEdgeExp (u v : Fin 2) : eHalf (qEdgeExp u - qEdgeExp v) = u + v := by
  revert u v
  decide

/-- **The exponent of the sign of a line** in a port law (Lemma 17.27): `i ^ 2 = -1` at the bit `1`. -/
def qLineExp (v : Fin 2) : Fin 4 := 2 * f4 v

/-- The line exponent is even. -/
theorem qLineExp_val (v : Fin 2) : (qLineExp v).val % 2 = if false = true then 1 else 0 := by
  revert v
  decide

/-- Halving the difference of the line exponents of `v` and `w` gives `v + w`. -/
theorem eHalf_qLineExp (v w : Fin 2) : eHalf (qLineExp v - qLineExp w) = v + w := by
  revert v w
  decide

/-- Halving the line exponent of `v` returns `v`. -/
theorem eHalf_qLineExp_zero (v : Fin 2) : eHalf (qLineExp v) = v := by
  revert v
  decide

/-- Halving the line exponent of `v`, minus `0`, returns `v`. -/
theorem eHalf_qLineExp_sub_zero (v : Fin 2) : eHalf (qLineExp v - 0) = v := by
  revert v
  decide

/-- **The port laws of a role** (the unit laws of `CutUnitLawProps` with the odd generators, `false` the left one and
`true` the right one); at an edge (Lemma 17.27) the left output generator against the right input one with the
scalar `i(-1)^{u.1}`, the right against the left with `i(-1)^{u.2}`, both with the parity of the input bit. -/
def roleRels (u : Fin 2 × Fin 2) : CompiledRole N W → List QRel
  | .root => [.out false true 0 0 0]
  | .copy => prodRels
  | .counit => [.inn false true 0 0 0]
  | .split _ => prodRels
  | .cup _ => prodRels
  | .edge _ => pairRels false true true false (qEdgeExp u.1) (qEdgeExp u.2) true 0 0
  | .cap _ => capRels
  | .evenField _ => pairRels false false true true (qLineExp u.1) 0 false 0 1
  | .oddField _ _ => pairRels false false true true (qLineExp u.1) 0 false 0 1
  | .oddLeaf _ _ => [.inn false true (qLineExp u.1) 1 1]
  | .exch _ _ => pairRels false false true true (qLineExp u.1) (qLineExp u.2) false 0 1
  | .swap _ _ => []
  | .block w => pairRels false false true true (qLineExp u.1) 0 false (ρ.words w).length 0

/-- **The shift of the sector across a role**: `u' + v'` at an edge (the two odd action identities force
`σ_out = σ_in + u' + v'` there), `0` elsewhere. -/
def roleShift (u : Fin 2 × Fin 2) : CompiledRole N W → Fin 2
  | .edge _ => u.1 + u.2
  | .exch _ _ => u.1 + u.2
  | .evenField _ | .oddField _ _ | .block _ => u.1
  | _ => 0

/-- The side of the hub of a role: `true` at an output. -/
def roleSide : CompiledRole N W → Bool
  | .counit | .edge _ | .cap _ | .oddLeaf _ _ | .block _ => false
  | _ => true

/-- The position of the hub of a role. -/
def roleM : CompiledRole N W → ℕ
  | .oddLeaf _ _ => 1
  | _ => 0

/-- **The hub at a side and a position**, the first port when there is none there. -/
def hubPos {n : ℕ} (wo wi : List (Fin n)) (side : Bool) (m : ℕ) (hne : 0 < wo.length + wi.length) :
    Fin wo.length ⊕ Fin wi.length :=
  if h : side = true ∧ m < wo.length then .inl ⟨m, h.2⟩
  else if h' : side = false ∧ m < wi.length then .inr ⟨m, h'.2⟩
  else if h0 : 0 < wo.length then .inl ⟨0, h0⟩ else .inr ⟨0, by omega⟩

/-- **The offsets of the sectors of a role**: the shift of the role away from the hub. -/
def roleδ {n : ℕ} (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin n)) (hne : 0 < wo.length + wi.length) :
    Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  pairδ (hubPos wo wi (roleSide k) (roleM k) hne) (roleShift u k)

/-- The pair sector at zero vanishes. -/
theorem pairδ_zero {n : ℕ} {wo wi : List (Fin n)} (hub : Fin wo.length ⊕ Fin wi.length) :
    pairδ hub 0 = fun _ => 0 := funext fun p => by
  unfold pairδ
  split_ifs <;> rfl

/-- The hub position of the output at `m` is `.inl ⟨m, hm⟩`. -/
theorem hubPos_out {n : ℕ} (wo wi : List (Fin n)) (m : ℕ) (hm : m < wo.length) (hne : 0 < wo.length + wi.length) :
    hubPos wo wi true m hne = .inl ⟨m, hm⟩ := by
  simp [hubPos, hm]

/-- The hub position of the input at `m` is `.inr ⟨m, hm⟩`. -/
theorem hubPos_in {n : ℕ} (wo wi : List (Fin n)) (m : ℕ) (hm : m < wi.length) (hne : 0 < wo.length + wi.length) :
    hubPos wo wi false m hne = .inr ⟨m, hm⟩ := by
  simp [hubPos, hm]

/-- The letters of type `X`: the odd letters. -/
def QIsX (x : Fin T.letters) : Prop := ∃ o, x = ρ.letter (.odd o)

/-- Each odd letter is an odd letter of the record. -/
theorem qIsX_odd (o : Bool) : QIsX ρ (ρ.letter (.odd o)) := ⟨o, rfl⟩

/-- The strand letter is not odd. -/
theorem not_qIsX_even : ¬ QIsX ρ (ρ.letter .even) := fun ⟨o, h⟩ => by
  have := ρ.letter_injective h
  cases this

/-- No line letter is odd. -/
theorem not_qIsX_line (r : Fin N) (b : Bool) : ¬ QIsX ρ (ρ.letter (.line r b)) := fun ⟨o, h⟩ => by
  have := ρ.letter_injective h
  cases this

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)

include hXo in
/-- Odd letters have multiplicity two. -/
theorem qIsX_mu (x : Fin T.letters) (hx : QIsX ρ x) : C.μx x = 2 := by
  obtain ⟨o, rfl⟩ := hx
  exact hXo o

include hμ hA hXo hL hsec0 in
/-- **The port data of every role are good** (Lemma 17.27, type Q). -/
theorem role_good (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter)
    (hne : 0 < wo.length + wi.length) :
    PortGood C sec rS (QIsX ρ) wo wi (roleRels ρ u k) (hubPos wo wi (roleSide k) (roleM k) hne)
      (roleδ u k wo wi hne) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hwo hwi
  cases k with
  | root =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine single_good C sec rS (QIsX ρ) hXμ _ _ (by simpa [posLetter, CompiledRole.output] using hA) ?_
    intro p hp
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      subst hk
      exact absurd rfl hp
    · simp [CompiledRole.input] at hk
  | copy =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good C sec rS (QIsX ρ) hμ hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hA)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hA) ?_
      (Or.inl (by simpa [CompiledRole.output] using not_qIsX_even ρ))
    intro p h0 h1 h2
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h2
  | counit =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    refine single_good C sec rS (QIsX ρ) hXμ _ _ (by simpa [posLetter, CompiledRole.input] using hA) ?_
    intro p hp
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl hp
  | split o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good C sec rS (QIsX ρ) hμ hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hXo o) ?_
      (Or.inl (by simpa [CompiledRole.output] using not_qIsX_even ρ))
    intro p h0 h1 h2
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h2
  | cup o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good C sec rS (QIsX ρ) hμ hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hXo (!o)) (by simpa [CompiledRole.input] using hA) ?_
      (Or.inr (by simpa [CompiledRole.input] using not_qIsX_even ρ))
    intro p h0 h1 h2
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h2
  | edge o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false true true false (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (qEdgeExp u.1) (qEdgeExp u.2) true 0 0 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o⟩) ?_ false _
      (by simp [pairδ]) (by simp [pairδ, eHalf_qEdgeExp])
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      subst hk
      exact absurd rfl h0
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h1
  | cap o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    refine cap_good C sec rS (QIsX ρ) hμ hXμ (by simp [CompiledRole.input]) (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using hXo o) (by simpa [CompiledRole.input] using hXo (!o)) ?_
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
    · simp [CompiledRole.input] at hk
      interval_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
  | evenField r =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (qLineExp u.1) 0 false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hA, by simpa [CompiledRole.input] using hA⟩) ?_ true
      _ (by simp [pairδ]) (by simp [pairδ, eHalf_qLineExp, eHalf_qLineExp_zero, eHalf_qLineExp_sub_zero])
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      subst hk
      exact absurd rfl h0
    · simp [CompiledRole.input] at hk
      interval_cases k
      · simp [posLetter, CompiledRole.input, hL]
      · exact absurd rfl h1
  | oddField r o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (qLineExp u.1) 0 false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hA⟩) ?_ true
      _ (by simp [pairδ]) (by simp [pairδ, eHalf_qLineExp, eHalf_qLineExp_zero, eHalf_qLineExp_sub_zero])
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      subst hk
      exact absurd rfl h0
    · simp [CompiledRole.input] at hk
      interval_cases k
      · simp [posLetter, CompiledRole.input, hL]
      · exact absurd rfl h1
  | oddLeaf r o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 1 (by simp [CompiledRole.input])]
    refine single_good C sec rS (QIsX ρ) hXμ _ _ (by simpa [posLetter, CompiledRole.input] using hXo o) ?_
    intro p hp
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
    · simp [CompiledRole.input] at hk
      interval_cases k
      · simp [posLetter, CompiledRole.input, hL]
      · exact absurd rfl hp
  | exch ℓ o =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (qLineExp u.1) (qLineExp u.2) false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o⟩) ?_ true
      _ (by simp [pairδ]) (by simp [pairδ, eHalf_qLineExp, eHalf_qLineExp_zero, eHalf_qLineExp_sub_zero])
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k
      · exact absurd rfl h0
      · simp [posLetter, CompiledRole.output, hL]
    · simp [CompiledRole.input] at hk
      interval_cases k
      · simp [posLetter, CompiledRole.input, hL]
      · exact absurd rfl h1
  | swap ℓ ℓ' =>
    simp only [roleδ, roleShift, pairδ_zero]
    refine dead_good C sec rS (QIsX ρ) hXμ _ _ ?_
    intro p
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.output, hL]
    · simp [CompiledRole.input] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.input, hL]
  | block w =>
    simp only [roleSide, roleM, roleRels, roleδ, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    have hlen : (ρ.words w).length < ((CompiledRole.block w).output ρ.words |>.map ρ.letter).length := by
      simp [CompiledRole.output]
    have hlast : ((CompiledRole.block w).output ρ.words |>.map ρ.letter)[(ρ.words w).length]'hlen =
        ρ.letter .even := by
      simp [CompiledRole.output]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (qLineExp u.1) 0 false (ρ.words w).length 0 hlen (by simp [CompiledRole.input])
      (Or.inl ⟨by rw [hlast]; exact hA, by simpa [CompiledRole.input] using hA⟩) ?_ false _
      (by simp [pairδ]) (by simp [pairδ, eHalf_qLineExp_zero, eHalf_qLineExp_sub_zero])
    intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : k < (ρ.words w).length := by
        simp [CompiledRole.output] at hk
        rcases Nat.lt_or_eq_of_le hk with h | h
        · exact h
        · exact absurd (by subst h; rfl) h0
      show ¬ C.μx ((List.map ρ.letter ((CompiledRole.block w).output ρ.words))[k]'hk) = 2
      have e : (List.map ρ.letter ((CompiledRole.block w).output ρ.words))[k]'hk =
          ρ.letter (.ofLine ((ρ.words w)[k]'hk')) := by
        simp only [CompiledRole.output, List.map_append, List.map_map]
        rw [List.getElem_append_left (by simpa using hk')]
        simp
      rw [e, hL]
      decide
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h1

include hμ hXo hsec0 in
/-- **The port data of a reader are good**: a pair at its one letter, both generators alike. -/
theorem reader_good (x : Fin T.letters) (hne : 0 < [x].length + [x].length) :
    PortGood C sec rS (QIsX ρ) [x] [x] (pairRels false false true true 0 0 false 0 0) (hubPos [x] [x] false 0 hne)
      fun _ => 0 := by
  have hXμ := qIsX_mu ρ C hXo
  rw [hubPos_in _ _ 0 (by simp)]
  refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩) 0 0 false 0 0
    (by simp) (by simp) ?_ ?_ false (fun _ => 0) rfl rfl
  · rcases hμ x with h | h
    · exact Or.inr ⟨by simp [h], by simp [h]⟩
    · exact Or.inl ⟨by simpa using h, by simpa using h⟩
  · intro p h0 h1
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp at hk
      subst hk
      exact absurd rfl h0
    · simp at hk
      subst hk
      exact absurd rfl h1

include hμ hXo hsec0 in
/-- The reader atoms are good. -/
theorem reader_good' (x : Fin T.letters) (wo wi : List (Fin T.letters)) (hwo : wo = [x]) (hwi : wi = [x])
    (hne : 0 < wo.length + wi.length) :
    PortGood C sec rS (QIsX ρ) wo wi (pairRels false false true true 0 0 false 0 0) (hubPos wo wi false 0 hne)
      fun _ => 0 := by
  subst hwo hwi
  exact reader_good ρ C sec rS hμ hXo hsec0 x hne

/-! ## The atoms -/

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)

/-- **The port laws of an atom**: those of its role at a coupon, with the edge bits of the atom, those of a pair at a
reader. -/
def atomRels (a : RefAtom (withReaders T.signature)) : List QRel :=
  Fin.addCases (motive := fun _ => List QRel) (fun c => roleRels ρ (uE a) (roleOf c))
    (fun _ => pairRels false false true true 0 0 false 0 0) a.1

/-- The shift of the sector across an atom: that of its role at a coupon, `0` at a reader. -/
def atomShift (a : RefAtom (withReaders T.signature)) : Fin 2 :=
  Fin.addCases (motive := fun _ => Fin 2) (fun c => roleShift (uE a) (roleOf c)) (fun _ => 0) a.1

/-- The side of the hub of an atom. -/
def atomSide (a : RefAtom (withReaders T.signature)) : Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun c => roleSide (roleOf c)) (fun _ => false) a.1

/-- The position of the hub of an atom. -/
def atomM (a : RefAtom (withReaders T.signature)) : ℕ :=
  Fin.addCases (motive := fun _ => ℕ) (fun c => roleM (roleOf c)) (fun _ => 0) a.1

include hcoup in
/-- The output of the coupon of a role. -/
theorem coupon_output (c : Fin T.signature.coupons) :
    (withReaders T.signature).output (Fin.castAdd T.letters c) = ((roleOf c).output ρ.words).map ρ.letter := by
  rw [withReaders_output_coupon, ← ρ.output_eq, hcoup]

include hcoup in
/-- The input of the coupon of a role. -/
theorem coupon_input (c : Fin T.signature.coupons) :
    (withReaders T.signature).input (Fin.castAdd T.letters c) = (roleOf c).input.map ρ.letter := by
  rw [withReaders_input_coupon, ← ρ.input_eq, hcoup]

/-- Every role has a port. -/
theorem role_ne (k : CompiledRole N W) :
    0 < ((k.output ρ.words).map ρ.letter).length + (k.input.map ρ.letter).length := by
  cases k <;> simp [CompiledRole.output, CompiledRole.input]

include hcoup in
/-- Every atom has a port. -/
theorem atom_ne (a : RefAtom (withReaders T.signature)) :
    0 < ((withReaders T.signature).output a.1).length + ((withReaders T.signature).input a.1).length := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    rw [coupon_output ρ roleOf hcoup c, coupon_input ρ roleOf hcoup c]
    exact role_ne ρ (roleOf c)
  | right x =>
    simp [withReaders_output_reader, withReaders_input_reader]

/-- **The hub of an atom.** -/
def atomHub (a : RefAtom (withReaders T.signature)) :
    Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length :=
  hubPos _ _ (atomSide roleOf a) (atomM roleOf a) (atom_ne ρ roleOf hcoup a)

/-- **The offsets of the sectors of an atom**: the shift of the atom away from its hub. -/
def atomδ (a : RefAtom (withReaders T.signature)) :
    Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length → Fin 2 :=
  pairδ (atomHub ρ roleOf hcoup a) (atomShift roleOf uE a)

include hμ hA hXo hL hsec0 in
/-- **The port data of every atom are good** (Lemma 17.27, type Q). -/
theorem atom_good (a : RefAtom (withReaders T.signature)) :
    PortGood C sec rS (QIsX ρ) ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
      (atomRels ρ roleOf uE a) (atomHub ρ roleOf hcoup a) (atomδ ρ roleOf hcoup uE a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [atomδ, atomShift, atomHub, atomRels, atomSide, atomM, Fin.addCases_left]
    exact role_good ρ C sec rS hμ hA hXo hL hsec0 (uE (Fin.castAdd _ c, r)) (roleOf c) _ _
      (coupon_output ρ roleOf hcoup c)
      (coupon_input ρ roleOf hcoup c) _
  | right x =>
    simp only [atomδ, atomShift, atomHub, atomRels, atomSide, atomM, Fin.addCases_right, pairδ_zero]
    exact reader_good' ρ C sec rS hμ hXo hsec0 x _ _ (withReaders_output_reader _ x) (withReaders_input_reader _ x) _

variable (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
      Matrix (WordIdx K.dim ((withReaders T.signature).output a.1))
        (WordIdx K.dim ((withReaders T.signature).input a.1)) ℂ)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
