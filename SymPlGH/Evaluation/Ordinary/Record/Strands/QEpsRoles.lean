module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhaseRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsProd

/-!
# The port laws of the roles at fixed sectors of the legs of `A`

See Lemmas 17.26 and 17.27 (the corner twists of `A`; the tags and labels, hence the twists of the legs of `A`, are
fixed before the bits are summed).

At fixed sectors `tO`, `tI` of the legs of `A`, the port laws of a role are its port laws with the exponents shifted by
twice these sectors at the ports where the generator carries the sign (`roleRelsE`). The shifted laws keep the moves;
at a pair the offset of the other port gains the carried sectors of both laws, at a product the offset of its other
port of type `X` is the sum of the halves of its three scalars (`roleShiftE`, `roleδE`). With these offsets the port
data of every role are good (`role_goodE`).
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
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool)

/-- The sector carry at zero vanishes. -/
theorem secCarry_zero (P r : Bool) : secCarry P r 0 = 0 := by
  unfold secCarry
  split_ifs <;> rfl

/-- Half a difference of shifted exponents. -/
theorem eHalf_shift (e₁ e₂ : Fin 4) (a b c d : Fin 2) :
    eHalf (e₁ + 2 * f4 a + 2 * f4 b - (e₂ + 2 * f4 c + 2 * f4 d)) = eHalf (e₁ - e₂) + (a + b + (c + d)) := by
  revert e₁ e₂ a b c d
  decide

section Defs

variable (wo wi : List (Fin T.letters)) (tO tI : ℕ → Fin 2)

/-- The sector a generator carries at an output port. -/
abbrev carryOut (P : Bool) (m : ℕ) : Fin 2 := secCarry P (posRS rS wo m) (tO m)

/-- The sector a generator carries at an input port. -/
abbrev carryIn (P : Bool) (m : ℕ) : Fin 2 := secCarry P (posRS rS wi m) (tI m)

/-- **The port laws of a role at fixed sectors of the legs of `A`**: its port laws with the exponents shifted. -/
def roleRelsE (u : Fin 2 × Fin 2) (k : CompiledRole N W) : List QRel :=
  (roleRels ρ u k).map (shiftRel rS wo wi tO tI)

/-- **The shift of the sector across a role at fixed sectors of the legs of `A`**: at a pair the shift of the role plus
the sectors carried by both port laws, at a product the sum of the halves of the three scalars. -/
def roleShiftE (u : Fin 2 × Fin 2) (k : CompiledRole N W) : Fin 2 :=
  match k with
  | .edge _ => roleShift u k + (carryOut rS wo tO false 0 + carryIn rS wi tI true 0 +
      (carryOut rS wo tO true 0 + carryIn rS wi tI false 0))
  | .evenField _ | .oddField _ _ | .exch _ _ =>
    roleShift u k + (carryOut rS wo tO false 0 + carryIn rS wi tI false 1 +
      (carryOut rS wo tO true 0 + carryIn rS wi tI true 1))
  | .block w => roleShift u k + (carryOut rS wo tO false (ρ.words w).length + carryIn rS wi tI false 0 +
      (carryOut rS wo tO true (ρ.words w).length + carryIn rS wi tI true 0))
  | .copy | .split _ | .cup _ => carryOut rS wo tO false 0 + carryIn rS wi tI false 0 +
      (carryOut rS wo tO true 1 + carryIn rS wi tI true 0) + (carryOut rS wo tO true 0 + carryOut rS wo tO false 1)
  | _ => roleShift u k

/-- **The offsets of the sectors of a role at fixed sectors of the legs of `A`.** -/
def roleδE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (hne : 0 < wo.length + wi.length) :
    Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  pairδ (hubPos wo wi (roleSide k) (roleM k) hne) (roleShiftE ρ rS wo wi tO tI u k)

/-- Shifting the product relations by the sectors. -/
theorem prodRels_shift : prodRels.map (shiftRel rS wo wi tO tI) =
    prodRelsE (carryOut rS wo tO false 0 + carryIn rS wi tI false 0)
      (carryOut rS wo tO true 1 + carryIn rS wi tI true 0)
      (carryOut rS wo tO true 0 + carryOut rS wo tO false 1) := by
  simp only [prodRels, prodRelsE, List.map_cons, List.map_nil, shiftRel, zero_add, two_f4_add]

end Defs

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) [DecidablePred (QIsX ρ)]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)

/-- Letters other than the strand have letters different from the strand letter. -/
theorem letter_ne_even (x : CompiledLetter N) (hx : x ≠ .even) : ρ.letter x ≠ ρ.letter .even :=
  fun h => hx (ρ.letter_injective h)

include hμ hA hXo hL hsec0 in
/-- **The port data of every role at fixed sectors of the legs of `A` are good** (Lemma 17.27, type Q). -/
theorem role_goodE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter)
    (hne : 0 < wo.length + wi.length) (tO tI : ℕ → Fin 2)
    (htO : ∀ m (hm : m < wo.length), wo[m] ≠ ρ.letter .even → tO m = 0)
    (htI : ∀ m (hm : m < wi.length), wi[m] ≠ ρ.letter .even → tI m = 0) :
    PortGood C sec rS (QIsX ρ) wo wi (roleRelsE ρ rS wo wi tO tI u k) (hubPos wo wi (roleSide k) (roleM k) hne)
      (roleδE ρ rS wo wi tO tI u k hne) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hwo hwi
  cases k with
  | root =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleShift, pairδ_zero]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine single_good C sec rS (QIsX ρ) hXμ _ _ (by simpa [posLetter, CompiledRole.output] using hA) ?_
    intro p hp
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      subst hk
      exact absurd rfl hp
    · simp [CompiledRole.input] at hk
  | counit =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleShift, pairδ_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    refine single_good C sec rS (QIsX ρ) hXμ _ _ (by simpa [posLetter, CompiledRole.input] using hA) ?_
    intro p hp
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl hp
  | copy =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, prodRels_shift]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good_e C sec rS hμ (QIsX ρ) hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hA)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hA) ?_
      (Or.inl (by simpa [CompiledRole.output] using not_qIsX_even ρ)) _ _ _
    intro p h0 h1 h2
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k
      · exact absurd rfl h0
      · exact absurd rfl h1
    · simp [CompiledRole.input] at hk
      subst hk
      exact absurd rfl h2
  | split o =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, prodRels_shift]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good_e C sec rS hμ (QIsX ρ) hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hXo o) ?_
      (Or.inl (by simpa [CompiledRole.output] using not_qIsX_even ρ)) _ _ _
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
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, prodRels_shift]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine prod_good_e C sec rS hμ (QIsX ρ) hXμ hsec0 (by simp [CompiledRole.output]) (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hXo (!o)) (by simpa [CompiledRole.input] using hA) ?_
      (Or.inr (by simpa [CompiledRole.input] using not_qIsX_even ρ)) _ _ _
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
    have h0 : tO 0 = 0 := htO 0 (by simp [CompiledRole.output])
      (by simpa [CompiledRole.output] using letter_ne_even ρ _ (by simp))
    have h0' : tI 0 = 0 := htI 0 (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using letter_ne_even ρ _ (by simp))
    simp only [roleSide, roleM, roleδE, roleShiftE, roleShift, roleRelsE, roleRels, pairRels, List.map_cons,
      List.map_nil, shiftRel, carryOut, carryIn, h0, h0', secCarry_zero, add_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    have e : (qEdgeExp u.1 + 2 * f4 0 + 2 * f4 0) = qEdgeExp u.1 := by simp [f4]
    have e' : (qEdgeExp u.2 + 2 * f4 0 + 2 * f4 0) = qEdgeExp u.2 := by simp [f4]
    rw [e, e']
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
    have h0 : tI 0 = 0 := htI 0 (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using letter_ne_even ρ _ (by simp))
    have h1 : tI 1 = 0 := htI 1 (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using letter_ne_even ρ _ (by simp))
    simp only [roleSide, roleM, roleδE, roleShiftE, roleShift, pairδ_zero, roleRelsE, roleRels, capRels,
      List.map_cons, List.map_nil, shiftRel, h0, h1, secCarry_zero]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    have e : ((0 : Fin 4) + 2 * f4 0 + 2 * f4 0) = 0 := rfl
    rw [e]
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
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil,
      shiftRel]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      _ _ false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hA, by simpa [CompiledRole.input] using hA⟩) ?_ true
      _ (by simp [pairδ]) ?_
    · intro p h0 h1
      rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [CompiledRole.output] at hk
        subst hk
        exact absurd rfl h0
      · simp [CompiledRole.input] at hk
        interval_cases k
        · simp [posLetter, CompiledRole.input, hL]
        · exact absurd rfl h1
    · simp only [pairδ, ↓reduceIte, reduceCtorEq]
      rw [eHalf_shift, eHalf_qLineExp_sub_zero]
      rfl
  | oddField r o =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil,
      shiftRel]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      _ _ false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hA⟩) ?_ true
      _ (by simp [pairδ]) ?_
    · intro p h0 h1
      rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [CompiledRole.output] at hk
        subst hk
        exact absurd rfl h0
      · simp [CompiledRole.input] at hk
        interval_cases k
        · simp [posLetter, CompiledRole.input, hL]
        · exact absurd rfl h1
    · simp only [pairδ, ↓reduceIte, reduceCtorEq]
      rw [eHalf_shift, eHalf_qLineExp_sub_zero]
      rfl
  | oddLeaf r o =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleShift, pairδ_zero]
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
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil,
      shiftRel]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      _ _ false 0 1 (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o⟩) ?_ true
      _ (by simp [pairδ]) ?_
    · intro p h0 h1
      rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [CompiledRole.output] at hk
        interval_cases k
        · exact absurd rfl h0
        · simp [posLetter, CompiledRole.output, hL]
      · simp [CompiledRole.input] at hk
        interval_cases k
        · simp [posLetter, CompiledRole.input, hL]
        · exact absurd rfl h1
    · simp only [pairδ, ↓reduceIte, reduceCtorEq]
      rw [eHalf_shift, eHalf_qLineExp]
      rfl
  | swap ℓ ℓ' =>
    simp only [roleδE, roleShiftE, roleShift, pairδ_zero]
    refine dead_good C sec rS (QIsX ρ) hXμ _ _ ?_
    intro p
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.output, hL]
    · simp [CompiledRole.input] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.input, hL]
  | block w =>
    simp only [roleSide, roleM, roleδE, roleShiftE, roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil,
      shiftRel]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    have hlen : (ρ.words w).length < ((CompiledRole.block w).output ρ.words |>.map ρ.letter).length := by
      simp [CompiledRole.output]
    have hlast : ((CompiledRole.block w).output ρ.words |>.map ρ.letter)[(ρ.words w).length]'hlen =
        ρ.letter .even := by
      simp [CompiledRole.output]
    refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      _ _ false (ρ.words w).length 0 hlen (by simp [CompiledRole.input])
      (Or.inl ⟨by rw [hlast]; exact hA, by simpa [CompiledRole.input] using hA⟩) ?_ false _
      (by simp [pairδ]) ?_
    · intro p h0 h1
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
    · simp only [pairδ, ↓reduceIte, reduceCtorEq]
      rw [eHalf_shift, eHalf_qLineExp_sub_zero]
      rfl

section Phase

variable (wo wi : List (Fin T.letters)) (tO tI : ℕ → Fin 2)

/-- **The coefficients modulo four of the phase bit part of a role at fixed sectors of the legs of `A`**: those of the
first shifted port law of a pair, the even coefficients of a shifted product, `0` for the other roles. -/
def roleLinE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) :
    Fin wo.length ⊕ Fin wi.length → Fin 4 :=
  match k with
  | .edge _ => pairLin rS (QIsX ρ) wo wi false true
      (qEdgeExp u.1 + 2 * f4 (carryOut rS wo tO false 0) + 2 * f4 (carryIn rS wi tI true 0)) true 0 0 δ off
  | .evenField _ | .oddField _ _ | .exch _ _ => pairLin rS (QIsX ρ) wo wi false false
      (qLineExp u.1 + 2 * f4 (carryOut rS wo tO false 0) + 2 * f4 (carryIn rS wi tI false 1)) false 0 1 δ off
  | .block w => pairLin rS (QIsX ρ) wo wi false false
      (qLineExp u.1 + 2 * f4 (carryOut rS wo tO false (ρ.words w).length) + 2 * f4 (carryIn rS wi tI false 0)) false
      (ρ.words w).length 0 δ off
  | .copy | .split _ | .cup _ => prodLinE rS (QIsX ρ) wo wi (carryOut rS wo tO false 0 + carryIn rS wi tI false 0)
      (carryOut rS wo tO true 0 + carryOut rS wo tO false 1) δ
  | _ => fun _ => 0

end Phase

/-- Adding even exponents does not change the parity. -/
theorem val_add_two_f4 (e : Fin 4) (a b : Fin 2) : (e + 2 * f4 a + 2 * f4 b).val % 2 = e.val % 2 := by
  revert e a b
  decide

include hμ hA hXo hL in
/-- **The phase bit parts of the roles at fixed sectors of the legs of `A`** (Lemma 17.27, type Q), at the
template of every twist with the offsets of the role. -/
theorem role_phaseE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter)
    (hne : 0 < wo.length + wi.length) (tO tI : ℕ → Fin 2)
    (htI : ∀ m (hm : m < wi.length), wi[m] ≠ ρ.letter .even → tI m = 0)
    (rels : List QRel) (hrels : rels = roleRelsE ρ rS wo wi tO tI u k)
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = hubPos wo wi (roleSide k) (roleM k) hne)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (hδ : δ = roleδE ρ rS wo wi tO tI u k hne)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (hatt : att = roleAtt ρ rS k wo wi) (off : Fin 2)
    (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (hlin : lin = roleLinE ρ rS wo wi tO tI u k δ off) (τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin rels.length,
      z = qMove wo wi rels[r] y) (baseBits hμ wo wi hub off) y) :
    PhaseOK (qBitRel wo wi rels (posRS rS wo) (posRS rS wi) (qSecTmpl (QIsX ρ) wo (posOut δ) τ)
      (qSecTmpl (QIsX ρ) wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach)
      (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hrels hh hatt hlin hwo hwi
  unfold PhaseOK
  cases k with
  | root =>
    subst hδ
    simp only [roleδE, roleShiftE, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove, shiftRel]) (fun _ => rfl) _
      (Or.inl ?_) _ off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hA
  | counit =>
    subst hδ
    simp only [roleδE, roleShiftE, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove, shiftRel]) (fun _ => rfl) _
      (Or.inl ?_) _ off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hA
  | oddLeaf r o =>
    subst hδ
    simp only [roleδE, roleShiftE, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove, shiftRel]) (fun _ => rfl) _
      (Or.inl ?_) _ off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 1 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hXo o
  | swap ℓ ℓ' =>
    subst hδ
    simp only [roleδE, roleShiftE, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine nil_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun p => ?_) _ off τ _
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.output, hL]
    · simp [CompiledRole.input] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.input, hL]
  | copy =>
    simp only [roleRelsE, roleRels, prodRels_shift, roleLinE, roleAtt]
    refine prodPhaseE (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hA)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hA)
      (by rw [qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
          qXf_even ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
        qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _ _ _ δ
      (by subst hδ; simp only [roleδE, roleSide, roleM]; rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])];
          simp [pairδ]) off τ _
  | split o =>
    simp only [roleRelsE, roleRels, prodRels_shift, roleLinE, roleAtt]
    refine prodPhaseE (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hXo o)
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.output]),
          qXf_even ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
        qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _ _ _ δ
      (by subst hδ; simp only [roleδE, roleSide, roleM]; rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])];
          simp [pairδ]) off τ _
  | cup o =>
    simp only [roleRelsE, roleRels, prodRels_shift, roleLinE, roleAtt]
    refine prodPhaseE (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hXo (!o)) (by simpa [CompiledRole.input] using hA)
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.output]),
        qXf_odd ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (!o) (by simp [CompiledRole.output]),
          qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _ _ _ δ
      (by subst hδ; simp only [roleδE, roleSide, roleM]; rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])];
          simp [pairδ]) off τ _
  | cap o =>
    subst hδ
    have h0 : tI 0 = 0 := htI 0 (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using letter_ne_even ρ _ (by simp))
    have h1 : tI 1 = 0 := htI 1 (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using letter_ne_even ρ _ (by simp))
    have hc : (roleRelsE ρ rS (((CompiledRole.cap o : CompiledRole N W).output ρ.words).map ρ.letter)
        ((CompiledRole.cap o : CompiledRole N W).input.map ρ.letter) tO tI u (.cap o)) = capRels := by
      simp only [roleRelsE, roleRels, capRels, List.map_cons, List.map_nil, shiftRel, h0, h1, secCarry_zero]
      rfl
    revert hreach
    rw [hc]
    intro hreach
    simp only [roleδE, roleShiftE, roleShift, posOut_pairδ_zero, posIn_pairδ_zero, roleLinE, roleAtt]
    exact Or.inl (cap_phase (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.input]) (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using hXo o) (by simpa [CompiledRole.input] using hXo (!o))
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.input]),
          qXf_odd ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (!o) (by simp [CompiledRole.input])])
      _ (by simp only [roleSide, roleM]; exact hubPos_in _ _ 0 (by simp [CompiledRole.input]) _) _
      (fun _ => rfl) off τ _)
  | edge o =>
    simp only [roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil, shiftRel, roleLinE, roleAtt]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false true true false _ _ true 0 0
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o,
        by rw [val_add_two_f4]; exact qEdgeExp_val u.1⟩) (fun _ p h0 h1 => ?_) δ _ (Or.inl ?_) off τ _
    · rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [CompiledRole.output] at hk
        subst hk
        exact absurd rfl h0
      · simp [CompiledRole.input] at hk
        subst hk
        exact absurd rfl h1
    · simp only [roleSide, roleM]
      rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
      simpa [posLetter, CompiledRole.input] using hXo o
  | evenField r =>
    simp only [roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil, shiftRel, roleLinE, roleAtt]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hA, by simpa [CompiledRole.input] using hA,
        by rw [val_add_two_f4]; exact qLineExp_val u.1⟩) (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hA
  | oddField r o =>
    simp only [roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil, shiftRel, roleLinE, roleAtt]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hA,
        by rw [val_add_two_f4]; exact qLineExp_val u.1⟩) (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hXo o
  | exch ℓ o =>
    simp only [roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil, shiftRel, roleLinE, roleAtt]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o,
        by rw [val_add_two_f4]; exact qLineExp_val u.1⟩) (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hXo o
  | block w =>
    simp only [roleRelsE, roleRels, pairRels, List.map_cons, List.map_nil, shiftRel, roleLinE, roleAtt]
    have hlen : (ρ.words w).length < ((CompiledRole.block w).output ρ.words |>.map ρ.letter).length := by
      simp [CompiledRole.output]
    have hlast : ((CompiledRole.block w).output ρ.words |>.map ρ.letter)[(ρ.words w).length]'hlen =
        ρ.letter .even := by
      simp [CompiledRole.output]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false _ 0 hlen
      (by simp [CompiledRole.input])
      (Or.inl ⟨by rw [hlast]; exact hA, by simpa [CompiledRole.input] using hA,
        by rw [val_add_two_f4]; exact qLineExp_val u.1⟩)
      (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hA

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
