module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhasePatterns
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
/-!
# The phase bit parts of the roles and readers of a type Q record

See Lemma 17.27.

The coefficients of the phase bit part of every role (`roleAtt`, and modulo four `roleLin`: at an edge the scalar
`i(-1)^{u'}`, the sign of the offset and the parity of the input) and reader are those of the port laws from its hub.
At the template of every twist with the offsets of the atom the bit relations of every role and reader have the phase
bit part as solution, or only the zero solution (`role_phase`, `reader_phase`, `atom_phase`). So a family of atoms
on a coordinate structure with bit coordinates that satisfies their port laws and whose nonzero bit blocks have the
total of the atom has its bit split with the phase bit parts (`bitBlocks_atomsP`, `qSplitAtomsP`).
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
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]

/-- **The coefficients of the phase bit part of a role**: those of its port laws from its hub. -/
def roleAtt (k : CompiledRole N W) (wo wi : List (Fin T.letters)) : Fin wo.length ⊕ Fin wi.length → Fin 2 :=
  match k with
  | .copy | .split _ | .cup _ => prodAtt rS (QIsX ρ) wo wi
  | .edge _ => pairAtt rS (QIsX ρ) wo wi false true 0 0
  | .cap _ => capAtt rS (QIsX ρ) wo wi
  | .evenField _ | .oddField _ _ | .exch _ _ => pairAtt rS (QIsX ρ) wo wi false false 0 1
  | .block w => pairAtt rS (QIsX ρ) wo wi false false (ρ.words w).length 0
  | _ => fun _ => 0

/-- **The coefficients modulo four of the phase bit part of a role** at the offsets `δ` and the total `off`: those of
the first port law of a pair, `0` for the other roles. -/
def roleLin (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (off : Fin 2) : Fin wo.length ⊕ Fin wi.length → Fin 4 :=
  match k with
  | .edge _ => pairLin rS (QIsX ρ) wo wi false true (qEdgeExp u.1) true 0 0 δ off
  | .evenField _ | .oddField _ _ | .exch _ _ => pairLin rS (QIsX ρ) wo wi false false (qLineExp u.1) false 0 1 δ off
  | .block w => pairLin rS (QIsX ρ) wo wi false false (qLineExp u.1) false (ρ.words w).length 0 δ off
  | _ => fun _ => 0

/-- The odd flag at a strand letter vanishes. -/
theorem qXf_even (w : List (Fin T.letters)) (m : ℕ) (hm : m < w.length) (h : w[m]'hm = ρ.letter .even) :
    qXf (QIsX ρ) w m = 0 := by
  simp only [qXf, hm, ↓reduceDIte, h, not_qIsX_even ρ, ↓reduceIte]

/-- The odd flag at a position holding an odd letter is `1`. -/
theorem qXf_odd (w : List (Fin T.letters)) (m : ℕ) (hm : m < w.length) (o : Bool) (h : w[m]'hm = ρ.letter (.odd o)) :
    qXf (QIsX ρ) w m = 1 := by
  simp only [qXf, hm, ↓reduceDIte, h, qIsX_odd ρ o, ↓reduceIte]

/-- The edge exponent is odd. -/
theorem qEdgeExp_val (u : Fin 2) : (qEdgeExp u).val % 2 = if true = true then 1 else 0 := by
  revert u
  decide

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)

/-- The conclusion of the phase lemmas: the phase bit part solves the bit relations with the value `1` at the base
point, or they have only the zero solution. -/
def PhaseOK {β : Type} (R : BitRel β) (B : β → ℂ) : Prop :=
  (R.Sat B ∧ B R.x₀ = 1) ∨ ∀ B', R.Sat B' → B' = 0

/-- The output positions of the zero pair sector vanish. -/
theorem posOut_pairδ_zero {n : ℕ} {wo wi : List (Fin n)} (hub : Fin wo.length ⊕ Fin wi.length) :
    posOut (pairδ hub 0) = fun _ => 0 := by
  rw [pairδ_zero, posOut_zero]

/-- The input positions of the zero pair sector vanish. -/
theorem posIn_pairδ_zero {n : ℕ} {wo wi : List (Fin n)} (hub : Fin wo.length ⊕ Fin wi.length) :
    posIn (pairδ hub 0) = fun _ => 0 := by
  rw [pairδ_zero, posIn_zero]

include hμ hA hXo hL in
/-- **The phase bit parts of the roles** (Lemma 17.27, type Q), at the template of every twist with the offsets of the
role. -/
theorem role_phase (u : Fin 2 × Fin 2) (k : CompiledRole N W) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter)
    (hne : 0 < wo.length + wi.length) (rels : List QRel) (hrels : rels = roleRels ρ u k)
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = hubPos wo wi (roleSide k) (roleM k) hne)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (hδ : δ = roleδ u k wo wi hne)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (hatt : att = roleAtt ρ rS k wo wi) (off : Fin 2)
    (lin : Fin wo.length ⊕ Fin wi.length → Fin 4) (hlin : lin = roleLin ρ rS u k wo wi δ off) (τ : Fin 2)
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
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove]) (fun _ => rfl) _ (Or.inl ?_) _
      off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hA
  | counit =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove]) (fun _ => rfl) _ (Or.inl ?_) _
      off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hA
  | oddLeaf r o =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine fix_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun y => by simp [qMove]) (fun _ => rfl) _ (Or.inl ?_) _
      off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 1 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hXo o
  | swap ℓ ℓ' =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    refine nil_phase (rS := rS) (isX := QIsX ρ) C hμ _ (fun p => ?_) _ off τ _
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [CompiledRole.output] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.output, hL]
    · simp [CompiledRole.input] at hk
      interval_cases k <;> simp [posLetter, CompiledRole.input, hL]
  | copy =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    exact Or.inl (prodPhase (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hA)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hA)
      (by rw [qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
          qXf_even ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
        qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _
      (fun _ => rfl) off τ _)
  | split o =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    exact Or.inl (prodPhase (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hA) (by simpa [CompiledRole.input] using hXo o)
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.output]),
          qXf_even ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.output]),
        qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _
      (fun _ => rfl) off τ _)
  | cup o =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    exact Or.inl (prodPhase (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.output])
      (by simp [CompiledRole.output])
      (by simp [CompiledRole.input]) (by simpa [CompiledRole.output] using hXo o)
      (by simpa [CompiledRole.output] using hXo (!o)) (by simpa [CompiledRole.input] using hA)
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.output]),
        qXf_odd ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (!o) (by simp [CompiledRole.output]),
          qXf_even ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) (by simp [CompiledRole.input])]; rfl)
      _ (by simp only [roleSide, roleM]; exact hubPos_out _ _ 0 (by simp [CompiledRole.output]) _) _
      (fun _ => rfl) off τ _)
  | cap o =>
    subst hδ
    simp only [roleδ, roleShift, posOut_pairδ_zero, posIn_pairδ_zero]
    exact Or.inl (cap_phase (rS := rS) (isX := QIsX ρ) C hμ (by simp [CompiledRole.input]) (by simp [CompiledRole.input])
      (by simpa [CompiledRole.input] using hXo o) (by simpa [CompiledRole.input] using hXo (!o))
      (by rw [qXf_odd ρ _ 0 (by simp [CompiledRole.output, CompiledRole.input]) o (by simp [CompiledRole.input]),
          qXf_odd ρ _ 1 (by simp [CompiledRole.output, CompiledRole.input]) (!o) (by simp [CompiledRole.input])])
      _ (by simp only [roleSide, roleM]; exact hubPos_in _ _ 0 (by simp [CompiledRole.input]) _) _
      (fun _ => rfl) off τ _)
  | edge o =>
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false true true false (qEdgeExp u.1) (qEdgeExp u.2) true 0 0
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o,
        qEdgeExp_val u.1⟩) (fun _ p h0 h1 => ?_) δ _ (Or.inl ?_) off τ _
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
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true (qLineExp u.1) 0 false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hA, by simpa [CompiledRole.input] using hA, qLineExp_val u.1⟩)
      (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hA
  | oddField r o =>
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true (qLineExp u.1) 0 false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hA, qLineExp_val u.1⟩)
      (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hXo o
  | exch ℓ o =>
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true (qLineExp u.1) (qLineExp u.2) false 0 1
      (by simp [CompiledRole.output]) (by simp [CompiledRole.input])
      (Or.inl ⟨by simpa [CompiledRole.output] using hXo o, by simpa [CompiledRole.input] using hXo o, qLineExp_val u.1⟩)
      (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_out _ _ 0 (by simp [CompiledRole.output])]
    simpa [posLetter, CompiledRole.output] using hXo o
  | block w =>
    have hlen : (ρ.words w).length < ((CompiledRole.block w).output ρ.words |>.map ρ.letter).length := by
      simp [CompiledRole.output]
    have hlast : ((CompiledRole.block w).output ρ.words |>.map ρ.letter)[(ρ.words w).length]'hlen =
        ρ.letter .even := by
      simp [CompiledRole.output]
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true (qLineExp u.1) 0 false _ 0 hlen
      (by simp [CompiledRole.input])
      (Or.inl ⟨by rw [hlast]; exact hA, by simpa [CompiledRole.input] using hA,
        qLineExp_val u.1⟩)
      (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    simp only [roleSide, roleM]
    rw [hubPos_in _ _ 0 (by simp [CompiledRole.input])]
    simpa [posLetter, CompiledRole.input] using hA

include hμ hXo in
/-- **The phase bit parts of the readers**: those of a pair at the letter, both generators alike. -/
theorem reader_phase (x : Fin T.letters) (wo wi : List (Fin T.letters)) (hwo : wo = [x]) (hwi : wi = [x])
    (hne : 0 < wo.length + wi.length) (rels : List QRel)
    (hrels : rels = pairRels false false true true 0 0 false 0 0)
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = hubPos wo wi false 0 hne)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (hatt : att = pairAtt rS (QIsX ρ) wo wi false false 0 0)
    (off : Fin 2) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (hlin : lin = pairLin rS (QIsX ρ) wo wi false false 0 false 0 0 δ off) (τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin rels.length,
      z = qMove wo wi rels[r] y) (baseBits hμ wo wi hub off) y) :
    PhaseOK (qBitRel wo wi rels (posRS rS wo) (posRS rS wi) (qSecTmpl (QIsX ρ) wo (posOut δ) τ)
      (qSecTmpl (QIsX ρ) wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach)
      (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hrels hh hatt hlin hwo hwi
  unfold PhaseOK
  have h0 : hubPos [x] [x] false 0 hne = Sum.inr ⟨0, by simp⟩ := hubPos_in _ _ 0 (by simp) hne
  rcases hμ x with h1 | h2
  · refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true 0 0 false 0 0 (by simp) (by simp)
      (Or.inr ⟨by simp [h1], by simp [h1], rfl, rfl⟩) (fun h => absurd h (by simp)) δ _ (Or.inr fun p => ?_) off τ _
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp at hk
      subst hk
      simp [posLetter, h1]
    · simp at hk
      subst hk
      simp [posLetter, h1]
  · refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true 0 0 false 0 0 (by simp) (by simp)
      (Or.inl ⟨by simpa using h2, by simpa using h2, rfl⟩) (fun h => absurd h (by simp)) δ _ (Or.inl ?_) off τ _
    rw [h0]
    simpa [posLetter] using h2

/-! ## The atoms -/

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)

/-- **The coefficients of the phase bit part of an atom**: those of its role at a coupon, of a pair at a reader. -/
def atomAtt (a : RefAtom (withReaders T.signature)) :
    Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length → Fin 2 :=
  Fin.addCases (motive := fun i => Fin ((withReaders T.signature).output i).length ⊕
      Fin ((withReaders T.signature).input i).length → Fin 2)
    (fun c => roleAtt ρ rS (roleOf c) _ _) (fun _ => pairAtt rS (QIsX ρ) _ _ false false 0 0) a.1

/-- **The coefficients modulo four of the phase bit part of an atom** at its offsets and the total `off`. -/
def atomLin (a : RefAtom (withReaders T.signature)) (off : Fin 2) :
    Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length → Fin 4 :=
  Fin.addCases (motive := fun i => (Fin ((withReaders T.signature).output i).length ⊕
      Fin ((withReaders T.signature).input i).length → Fin 2) → Fin ((withReaders T.signature).output i).length ⊕
      Fin ((withReaders T.signature).input i).length → Fin 4)
    (fun c δ => roleLin ρ rS (uE a) (roleOf c) _ _ δ off)
    (fun _ δ => pairLin rS (QIsX ρ) _ _ false false 0 false 0 0 δ off) a.1 (atomδ ρ roleOf hcoup uE a)

variable (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)

include hμ hA hXo hL hsec0 in
/-- **The phase bit parts of the atoms** solve their bit relations at every twist, or these have only the zero
solution. -/
theorem atom_phase (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) :
    PhaseOK (qAtomRel C rS (QIsX ρ) hμ (atomRels ρ roleOf uE) (atomHub ρ roleOf hcoup) (atomδ ρ roleOf hcoup uE)
        (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup uE a).live)
        (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup uE a).move) off a b c τ)
      (phaseBt _ _ (atomLin ρ rS roleOf hcoup uE a (off a b c))
        (-(atomLin ρ rS roleOf hcoup uE a (off a b c) (atomHub ρ roleOf hcoup a) * f4 (off a b c)))
        (atomAtt ρ rS roleOf a) (atomAtt ρ rS roleOf a (atomHub ρ roleOf hcoup a) * off a b c) (off a b c) τ) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left d =>
    exact role_phase ρ rS C hμ hA hXo hL (uE (Fin.castAdd _ d, r)) (roleOf d) _ _ (coupon_output ρ roleOf hcoup d)
      (coupon_input ρ roleOf hcoup d)
      (atom_ne ρ roleOf hcoup (Fin.castAdd _ d, r)) _ (by simp [atomRels]) _ (by simp [atomHub, atomSide, atomM]) _
      (by simp [atomδ, atomShift, atomHub, atomSide, atomM, roleδ]) _ (by simp [atomAtt]) _ _
      (by simp [atomLin]) τ _
  | right x =>
    exact reader_phase ρ rS C hμ hXo x _ _ (withReaders_output_reader _ x) (withReaders_input_reader _ x)
      (atom_ne ρ roleOf hcoup (Fin.natAdd _ x, r)) _ (by simp [atomRels]) _ (by simp [atomHub, atomSide, atomM]) _
      _ (by simp [atomAtt]) _ _ (by simp [atomLin]) τ _

/-- **The phase bit parts of the atoms** as bit matrices. -/
def atomBt (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) :
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1))
      ℂ :=
  Matrix.of fun y' y => phaseBt _ _ (atomLin ρ rS roleOf hcoup uE a (off a b c))
    (-(atomLin ρ rS roleOf hcoup uE a (off a b c) (atomHub ρ roleOf hcoup a) * f4 (off a b c)))
    (atomAtt ρ rS roleOf a) (atomAtt ρ rS roleOf a (atomHub ρ roleOf hcoup a) * off a b c) (off a b c) τ (y', y)

variable (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
      Matrix (WordIdx K.dim ((withReaders T.signature).output a.1))
        (WordIdx K.dim ((withReaders T.signature).input a.1)) ℂ)
  (hX : ∀ a b c, ∀ r ∈ atomRels ρ roleOf uE a, KHolds C sec rS (Ψk a b c) r)
  (hpar : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

/-! ## The atoms with edge and line bits at the outer labels -/

section Labels

variable (uL : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The phase bit parts of the atoms with the edge and line bits at the outer labels** (Lemma 17.27:
the signs of the transported generators are read at the outer labels). -/
def atomBtL (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) :
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1))
      ℂ :=
  atomBt ρ rS C roleOf hcoup (fun a' => uL a' b c) off a b c τ

/-- The zero matrix satisfies every port law. -/
theorem kHolds_zeroMat {wo wi : List (Fin T.letters)} (r : QRel) :
    KHolds C sec rS (0 : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) r := by
  cases r <;> simp [KHolds]

/-- The family vanishing off a pair of outer labels. -/
def maskFam (b c : J₀) : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
    Matrix (WordIdx K.dim ((withReaders T.signature).output a.1)) (WordIdx K.dim ((withReaders T.signature).input a.1))
      ℂ :=
  fun a b' c' => if b' = b ∧ c' = c then Ψk a b' c' else 0

variable (hXL : ∀ a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uL a' b c) a, KHolds C sec rS (Ψk a b c) r)
  (hparL : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

include hμ hA hXo hL hsec0 hXL hparL in
/-- **The bit split of the atoms with phase bit parts at the bits of the outer labels** (Lemma 17.27, type Q):
the bit blocks are multiples of the phase bit parts at the sectors of the hubs, when the Kronecker forms satisfy the
port laws with the edge and line bits at their outer labels. -/
theorem bitBlocks_atomsL :
    BitBlocks K Ψk C (atomBtL ρ rS C roleOf hcoup off uL) (hubSec C sec (atomHub ρ roleOf hcoup)) := by
  refine bitBlocks_of_phase (fun a b c τ => qAtomRel C rS (QIsX ρ) hμ (atomRels ρ roleOf (fun a' => uL a' b c))
      (atomHub ρ roleOf hcoup) (atomδ ρ roleOf hcoup (fun a' => uL a' b c))
      (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup (fun a' => uL a' b c) a).live)
      (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup (fun a' => uL a' b c) a).move) off a b c τ)
    _ _ (fun a b c τ => atom_phase ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 off a b c τ) ?_
  intro a b c j i
  have hXm : ∀ k b' c', ∀ r ∈ atomRels ρ roleOf (fun a' => uL a' b c) k,
      KHolds C sec rS (maskFam Ψk b c k b' c') r := by
    intro k b' c' r hr
    unfold maskFam
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact hXL k _ _ r hr
    · exact kHolds_zeroMat (C := C) (sec := sec) (rS := rS) r
  have hparm : ∀ k b' c' j i (y : WordIdx C.μx ((withReaders T.signature).output k.1) ×
      WordIdx C.μx ((withReaders T.signature).input k.1)),
      bitBlk C.sp (maskFam Ψk b c k b' c') j i y.1 y.2 ≠ 0 →
        bitSum ((withReaders T.signature).output k.1) ((withReaders T.signature).input k.1) y = off k b' c' := by
    intro k b' c' j i y hne
    unfold maskFam at hne
    split_ifs at hne with h
    · exact hparL k b' c' j i y hne
    · exact absurd rfl hne
  have h := qAtom_rel (maskFam Ψk b c) C sec rS (QIsX ρ) hμ (atomRels ρ roleOf (fun a' => uL a' b c))
    (atomHub ρ roleOf hcoup) (atomδ ρ roleOf hcoup (fun a' => uL a' b c))
    (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup (fun a' => uL a' b c) a).live)
    (fun a => (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup (fun a' => uL a' b c) a).move) off hsec0 hXm
    hparm (fun k b' c' j i hne p hp =>
      (atom_good ρ C sec rS hμ hA hXo hL hsec0 roleOf hcoup (fun a' => uL a' b c) k).sec _ j i (hXm k b' c') hne p hp)
    a b c j i
  have e : maskFam Ψk b c a b c = Ψk a b c := by simp [maskFam]
  rw [e] at h
  exact h

/-- **The bit split of the atoms with phase bit parts at the bits of the outer labels** (`Sq` with `hpair`). -/
def qSplitAtomsL :
    QSplitK K Ψk C (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a => (withReaders T.signature).output a.1) :=
  QSplitK.ofBlocks (bitBlocks_atomsL ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 off Ψk uL hXL hparL)

end Labels

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
