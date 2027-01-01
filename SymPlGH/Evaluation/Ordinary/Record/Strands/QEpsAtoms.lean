module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsRoles
public import SymPlGH.Evaluation.Ordinary.Record.Q.QTabRoles

/-!
# The bit split of the atoms at fixed sectors of the legs of `A`

See Lemmas 17.26 and 17.27 (the corner twists of `A`; the tags and labels, hence the twists of the legs of `A`, are
fixed before the bits are summed).

At fixed sectors `tO`, `tI` of the legs of `A`, the port laws of an atom are its port laws with shifted exponents
(`atomRelsE`), its offsets those of the shifted laws (`atomδE`), and its phase bit part has the coefficients of the
shifted laws (`atomLinE`); the port data are good (`atom_goodE`) and the phase bit parts solve the bit relations
(`atom_phaseE`). A family whose Kronecker forms satisfy the port laws at the summed sectors `sec + secA` splits, on its
parts at the sectors `ε` of the legs of `A` (`epsFamK`, the entries whose pair of matrix parts has sector vector `ε`),
into matrix parts and the phase bit parts at the sectors (`bitBlocks_epsAtoms`, `qSplitEpsAtoms`), and the parts add up
to the family (`sum_epsFamK`).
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
open scoped BigOperators

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)

section Defs

variable (a : RefAtom (withReaders T.signature)) (tO tI : ℕ → Fin 2)

/-- **The port laws of an atom at fixed sectors of the legs of `A`**: its port laws with the exponents shifted. -/
def atomRelsE : List QRel :=
  (atomRels ρ roleOf uE a).map
    (shiftRel rS ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) tO tI)

/-- The shift of the sector across a reader at fixed sectors: the sectors carried by both port laws of its pair. -/
abbrev readerShiftE (wo wi : List (Fin T.letters)) : Fin 2 :=
  carryOut rS wo tO false 0 + carryIn rS wi tI false 0 + (carryOut rS wo tO true 0 + carryIn rS wi tI true 0)

/-- **The shift of the sector across an atom at fixed sectors of the legs of `A`.** -/
def atomShiftE : Fin 2 :=
  Fin.addCases (motive := fun _ => Fin 2)
    (fun c => roleShiftE ρ rS ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) tO tI
      (uE a) (roleOf c))
    (fun _ => readerShiftE rS tO tI ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)) a.1

/-- **The offsets of the sectors of an atom at fixed sectors of the legs of `A`.** -/
def atomδE : Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length →
    Fin 2 :=
  pairδ (atomHub ρ roleOf hcoup a) (atomShiftE ρ rS roleOf uE a tO tI)

/-- **The coefficients modulo four of the phase bit part of an atom at fixed sectors of the legs of `A`.** -/
def atomLinE (off : Fin 2) :
    Fin ((withReaders T.signature).output a.1).length ⊕ Fin ((withReaders T.signature).input a.1).length → Fin 4 :=
  Fin.addCases (motive := fun _ => Fin ((withReaders T.signature).output a.1).length ⊕
      Fin ((withReaders T.signature).input a.1).length → Fin 4)
    (fun c => roleLinE ρ rS ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) tO tI
      (uE a) (roleOf c) (atomδE ρ rS roleOf hcoup uE a tO tI) off)
    (fun _ => pairLin rS (QIsX ρ) _ _ false false
      (0 + 2 * f4 (carryOut rS ((withReaders T.signature).output a.1) tO false 0) +
        2 * f4 (carryIn rS ((withReaders T.signature).input a.1) tI false 0)) false 0 0
      (atomδE ρ rS roleOf hcoup uE a tO tI) off) a.1

end Defs

variable (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)

include hμ hXo hsec0 in
/-- **The port data of a reader at fixed sectors of its legs are good.** -/
theorem reader_goodE (x : Fin T.letters) (wo wi : List (Fin T.letters)) (hwo : wo = [x]) (hwi : wi = [x])
    (hne : 0 < wo.length + wi.length) (tO tI : ℕ → Fin 2) :
    PortGood C sec rS (QIsX ρ) wo wi ((pairRels false false true true 0 0 false 0 0).map (shiftRel rS wo wi tO tI))
      (hubPos wo wi false 0 hne) (pairδ (hubPos wo wi false 0 hne) (readerShiftE rS tO tI wo wi)) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hwo hwi
  simp only [pairRels, List.map_cons, List.map_nil, shiftRel]
  rw [hubPos_in _ _ 0 (by simp)]
  refine pairGood C sec rS (QIsX ρ) hμ hXμ hsec0 false false true true (Or.inl ⟨rfl, rfl, rfl, rfl⟩) _ _ false 0 0
    (by simp) (by simp) ?_ ?_ false _ (by simp [pairδ]) ?_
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
  · simp only [pairδ, ↓reduceIte, reduceCtorEq]
    rw [eHalf_shift]
    simp only [readerShiftE, carryOut, carryIn]
    rw [show eHalf (0 - 0) = 0 from rfl, zero_add]

include hμ hA hXo in
/-- **The phase bit parts of the readers at fixed sectors of their legs.** -/
theorem reader_phaseE (x : Fin T.letters) (wo wi : List (Fin T.letters)) (hwo : wo = [x]) (hwi : wi = [x])
    (hne : 0 < wo.length + wi.length) (tO tI : ℕ → Fin 2)
    (htO : x ≠ ρ.letter .even → tO 0 = 0) (htI : x ≠ ρ.letter .even → tI 0 = 0) (rels : List QRel)
    (hrels : rels = (pairRels false false true true 0 0 false 0 0).map (shiftRel rS wo wi tO tI))
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = hubPos wo wi false 0 hne)
    (δ : Fin wo.length ⊕ Fin wi.length → Fin 2)
    (att : Fin wo.length ⊕ Fin wi.length → Fin 2) (hatt : att = pairAtt rS (QIsX ρ) wo wi false false 0 0)
    (off : Fin 2) (lin : Fin wo.length ⊕ Fin wi.length → Fin 4)
    (hlin : lin = pairLin rS (QIsX ρ) wo wi false false
      (0 + 2 * f4 (carryOut rS wo tO false 0) + 2 * f4 (carryIn rS wi tI false 0)) false 0 0 δ off) (τ : Fin 2)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin rels.length,
      z = qMove wo wi rels[r] y) (baseBits hμ wo wi hub off) y) :
    PhaseOK (qBitRel wo wi rels (posRS rS wo) (posRS rS wi) (qSecTmpl (QIsX ρ) wo (posOut δ) τ)
      (qSecTmpl (QIsX ρ) wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach)
      (phaseBt wo wi lin (-(lin hub * f4 off)) att (att hub * off) off τ) := by
  have hXμ := qIsX_mu ρ C hXo
  subst hrels hh hatt hlin hwo hwi
  unfold PhaseOK
  simp only [pairRels, List.map_cons, List.map_nil, shiftRel] at hreach ⊢
  have h0 : hubPos [x] [x] false 0 hne = Sum.inr ⟨0, by simp⟩ := hubPos_in _ _ 0 (by simp) hne
  rcases hμ x with h1 | h2
  · have hx : x ≠ ρ.letter .even := fun h => by rw [h, hA] at h1; exact absurd h1 (by decide)
    have e0 := htO hx
    have e0' := htI hx
    have ez : ∀ P Q : Bool, (0 : Fin 4) + 2 * f4 (carryOut rS [x] tO P 0) + 2 * f4 (carryIn rS [x] tI Q 0) = 0 := by
      intro P Q
      simp only [carryOut, carryIn, e0, e0', secCarry_zero]
      rfl
    refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false 0 0 (by simp) (by simp)
      (Or.inr ⟨by simp [h1], by simp [h1], ez false false, ez true true⟩) (fun h => absurd h (by simp)) δ _
      (Or.inr fun p => ?_) off τ _
    rcases p with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp at hk
      subst hk
      simp [posLetter, h1]
    · simp at hk
      subst hk
      simp [posLetter, h1]
  · refine pairPhase (rS := rS) (isX := QIsX ρ) C hμ hXμ false false true true _ _ false 0 0 (by simp) (by simp)
      (Or.inl ⟨by simpa using h2, by simpa using h2, by rw [val_add_two_f4]; rfl⟩) (fun h => absurd h (by simp)) δ _
      (Or.inl ?_) off τ _
    rw [h0]
    simpa [posLetter] using h2

/-- The relations of a coupon atom at fixed sectors. -/
theorem atomRelsE_coupon (c : Fin T.signature.coupons) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) :
    atomRelsE ρ rS roleOf uE (Fin.castAdd T.letters c, r) tO tI =
      roleRelsE ρ rS ((withReaders T.signature).output (Fin.castAdd T.letters c))
        ((withReaders T.signature).input (Fin.castAdd T.letters c)) tO tI (uE (Fin.castAdd T.letters c, r))
        (roleOf c) := by
  unfold atomRelsE atomRels roleRelsE
  rw [Fin.addCases_left]

/-- The relations of a reader atom at fixed sectors. -/
theorem atomRelsE_reader (x : Fin T.letters) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) :
    atomRelsE ρ rS roleOf uE (Fin.natAdd T.signature.coupons x, r) tO tI =
      (pairRels false false true true 0 0 false 0 0).map
        (shiftRel rS ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))
          ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) tO tI) := by
  unfold atomRelsE atomRels
  rw [Fin.addCases_right]

/-- The hub of a coupon atom. -/
theorem atomHub_coupon (c : Fin T.signature.coupons) (r : Strand.TagRefs) :
    atomHub ρ roleOf hcoup (Fin.castAdd T.letters c, r) =
      hubPos _ _ (roleSide (roleOf c)) (roleM (roleOf c)) (atom_ne ρ roleOf hcoup (Fin.castAdd T.letters c, r)) := by
  unfold atomHub atomSide atomM
  rw [Fin.addCases_left, Fin.addCases_left]

/-- The hub of a reader atom. -/
theorem atomHub_reader (x : Fin T.letters) (r : Strand.TagRefs) :
    atomHub ρ roleOf hcoup (Fin.natAdd T.signature.coupons x, r) =
      hubPos _ _ false 0 (atom_ne ρ roleOf hcoup (Fin.natAdd T.signature.coupons x, r)) := by
  unfold atomHub atomSide atomM
  rw [Fin.addCases_right, Fin.addCases_right]

/-- The sector data of a coupon atom. -/
theorem atomδE_coupon (c : Fin T.signature.coupons) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) :
    atomδE ρ rS roleOf hcoup uE (Fin.castAdd T.letters c, r) tO tI =
      roleδE ρ rS ((withReaders T.signature).output (Fin.castAdd T.letters c))
        ((withReaders T.signature).input (Fin.castAdd T.letters c)) tO tI (uE (Fin.castAdd T.letters c, r))
        (roleOf c) (atom_ne ρ roleOf hcoup (Fin.castAdd T.letters c, r)) := by
  unfold atomδE atomShiftE roleδE
  rw [atomHub_coupon, Fin.addCases_left]

/-- The sector data of a reader atom. -/
theorem atomδE_reader (x : Fin T.letters) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) :
    atomδE ρ rS roleOf hcoup uE (Fin.natAdd T.signature.coupons x, r) tO tI =
      pairδ (hubPos _ _ false 0 (atom_ne ρ roleOf hcoup (Fin.natAdd T.signature.coupons x, r)))
        (readerShiftE rS tO tI ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))
          ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) := by
  unfold atomδE atomShiftE
  rw [atomHub_reader, Fin.addCases_right]

/-- The attachment of a coupon atom. -/
alias atomAttE_coupon := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.atomAtt_coupon

/-- The attachment of a reader atom. -/
alias atomAttE_reader := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.atomAtt_reader

/-- The linear part of a coupon atom at fixed sectors. -/
theorem atomLinE_coupon (c : Fin T.signature.coupons) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) (off : Fin 2) :
    atomLinE ρ rS roleOf hcoup uE (Fin.castAdd T.letters c, r) tO tI off =
      roleLinE ρ rS ((withReaders T.signature).output (Fin.castAdd T.letters c))
        ((withReaders T.signature).input (Fin.castAdd T.letters c)) tO tI (uE (Fin.castAdd T.letters c, r))
        (roleOf c) (atomδE ρ rS roleOf hcoup uE (Fin.castAdd T.letters c, r) tO tI) off := by
  unfold atomLinE
  rw [Fin.addCases_left]

/-- The linear part of a reader atom at fixed sectors. -/
theorem atomLinE_reader (x : Fin T.letters) (r : Strand.TagRefs) (tO tI : ℕ → Fin 2) (off : Fin 2) :
    atomLinE ρ rS roleOf hcoup uE (Fin.natAdd T.signature.coupons x, r) tO tI off =
      pairLin rS (QIsX ρ) _ _ false false
        (0 + 2 * f4 (carryOut rS ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) tO false 0) +
          2 * f4 (carryIn rS ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) tI false 0)) false 0 0
        (atomδE ρ rS roleOf hcoup uE (Fin.natAdd T.signature.coupons x, r) tO tI) off := by
  unfold atomLinE
  rw [Fin.addCases_right]

include hμ hA hXo hL hsec0 in
/-- **The port data of every atom at fixed sectors of the legs of `A` are good.** -/
theorem atom_goodE (a : RefAtom (withReaders T.signature)) (tO tI : ℕ → Fin 2)
    (htO : ∀ m (hm : m < ((withReaders T.signature).output a.1).length),
      ((withReaders T.signature).output a.1)[m] ≠ ρ.letter .even → tO m = 0)
    (htI : ∀ m (hm : m < ((withReaders T.signature).input a.1).length),
      ((withReaders T.signature).input a.1)[m] ≠ ρ.letter .even → tI m = 0) :
    PortGood C sec rS (QIsX ρ) ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
      (atomRelsE ρ rS roleOf uE a tO tI) (atomHub ρ roleOf hcoup a) (atomδE ρ rS roleOf hcoup uE a tO tI) := by
  have hXμ := qIsX_mu ρ C hXo
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    rw [atomRelsE_coupon, atomδE_coupon, atomHub_coupon]
    exact role_goodE ρ rS C sec hμ hA hXo hL hsec0 (uE (Fin.castAdd _ c, r)) (roleOf c) _ _
      (coupon_output ρ roleOf hcoup c) (coupon_input ρ roleOf hcoup c) _ tO tI htO htI
  | right x =>
    rw [atomRelsE_reader, atomδE_reader, atomHub_reader]
    exact reader_goodE ρ rS C hμ hXo sec hsec0 x _ _ (withReaders_output_reader T.signature x)
      (withReaders_input_reader T.signature x) _ tO tI

include hμ hA hXo hL in
/-- **The phase bit parts of the atoms at fixed sectors of the legs of `A`** solve their shifted bit relations at
every twist, or these have only the zero solution. -/
theorem atom_phaseE (a : RefAtom (withReaders T.signature)) (tO tI : ℕ → Fin 2)
    (htO : ∀ m (hm : m < ((withReaders T.signature).output a.1).length),
      ((withReaders T.signature).output a.1)[m] ≠ ρ.letter .even → tO m = 0)
    (htI : ∀ m (hm : m < ((withReaders T.signature).input a.1).length),
      ((withReaders T.signature).input a.1)[m] ≠ ρ.letter .even → tI m = 0) (off τ : Fin 2)
    (hreach : ∀ y, bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off →
      Relation.ReflTransGen (fun y z => ∃ r : Fin (atomRelsE ρ rS roleOf uE a tO tI).length,
      z = qMove ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
        (atomRelsE ρ rS roleOf uE a tO tI)[r] y)
        (baseBits hμ ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
          (atomHub ρ roleOf hcoup a) off) y) :
    PhaseOK (qBitRel ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
        (atomRelsE ρ rS roleOf uE a tO tI) (posRS rS ((withReaders T.signature).output a.1))
        (posRS rS ((withReaders T.signature).input a.1))
        (qSecTmpl (QIsX ρ) ((withReaders T.signature).output a.1) (posOut (atomδE ρ rS roleOf hcoup uE a tO tI)) τ)
        (qSecTmpl (QIsX ρ) ((withReaders T.signature).input a.1) (posIn (atomδE ρ rS roleOf hcoup uE a tO tI)) τ) off
        (baseBits hμ ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
          (atomHub ρ roleOf hcoup a) off) hreach)
      (phaseBt ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
        (atomLinE ρ rS roleOf hcoup uE a tO tI off)
        (-(atomLinE ρ rS roleOf hcoup uE a tO tI off (atomHub ρ roleOf hcoup a) * f4 off))
        (atomAtt ρ rS roleOf a) (atomAtt ρ rS roleOf a (atomHub ρ roleOf hcoup a) * off) off τ) := by
  have hXμ := qIsX_mu ρ C hXo
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left d =>
    exact role_phaseE ρ rS C hμ hA hXo hL (uE (Fin.castAdd _ d, r)) (roleOf d) _ _ (coupon_output ρ roleOf hcoup d)
      (coupon_input ρ roleOf hcoup d) (atom_ne ρ roleOf hcoup (Fin.castAdd _ d, r)) tO tI htI _
      (atomRelsE_coupon ρ rS roleOf uE d r tO tI) _ (atomHub_coupon ρ roleOf hcoup d r) _
      (atomδE_coupon ρ rS roleOf hcoup uE d r tO tI) _ (atomAttE_coupon ρ rS roleOf d r) _ _
      (by rw [atomLinE_coupon, atomδE_coupon]) τ _
  | right x =>
    exact reader_phaseE ρ rS C hμ hA hXo x _ _ (withReaders_output_reader T.signature x)
      (withReaders_input_reader T.signature x)
      (atom_ne ρ roleOf hcoup (Fin.natAdd _ x, r)) tO tI
      (fun hx => htO 0 (by simp [withReaders_output_reader]) (by simpa [withReaders_output_reader] using hx))
      (fun hx => htI 0 (by simp [withReaders_input_reader]) (by simpa [withReaders_input_reader] using hx)) _
      (atomRelsE_reader ρ rS roleOf uE x r tO tI) _ (atomHub_reader ρ roleOf hcoup x r) _ _
      (atomAttE_reader ρ rS roleOf x r) _ _ (atomLinE_reader ρ rS roleOf hcoup uE x r tO tI _) τ _

section Split

variable {E : RefAtom (withReaders T.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (εOf : ∀ a : RefAtom (withReaders T.signature), WordIdx C.dim₀ ((withReaders T.signature).output a.1) →
    WordIdx C.dim₀ ((withReaders T.signature).input a.1) → E a)
  (tO tI : ∀ a : RefAtom (withReaders T.signature), E a → ℕ → Fin 2)
  (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
    Matrix (WordIdx K.dim ((withReaders T.signature).output a.1)) (WordIdx K.dim ((withReaders T.signature).input a.1))
      ℂ)

/-- **The part of the family at a sector vector of the legs of `A`**: the entries whose pair of matrix parts has that
sector vector. -/
def epsFamK (p : Σ a, E a) (b c : J₀) :
    Matrix (WordIdx K.dim ((withReaders T.signature).output p.1.1))
      (WordIdx K.dim ((withReaders T.signature).input p.1.1)) ℂ :=
  secMaskW C (fun j i => εOf p.1 j i = p.2) (Ψk p.1 b c)

variable (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)
  (uL : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The phase bit parts of the atoms at the sectors of their legs of `A`**, with the edge and line bits at the outer
labels. -/
def atomBtE (p : Σ a, E a) (b c : J₀) (τ : Fin 2) :
    Matrix (WordIdx C.μx ((withReaders T.signature).output p.1.1))
      (WordIdx C.μx ((withReaders T.signature).input p.1.1)) ℂ :=
  Matrix.of fun y' y => phaseBt _ _
    (atomLinE ρ rS roleOf hcoup (fun a' => uL a' b c) p.1 (tO p.1 p.2) (tI p.1 p.2) (off p.1 b c))
    (-(atomLinE ρ rS roleOf hcoup (fun a' => uL a' b c) p.1 (tO p.1 p.2) (tI p.1 p.2) (off p.1 b c)
      (atomHub ρ roleOf hcoup p.1) * f4 (off p.1 b c)))
    (atomAtt ρ rS roleOf p.1) (atomAtt ρ rS roleOf p.1 (atomHub ρ roleOf hcoup p.1) * off p.1 b c) (off p.1 b c) τ
    (y', y)

variable (secA : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (htO : ∀ a e m (hm : m < ((withReaders T.signature).output a.1).length),
    ((withReaders T.signature).output a.1)[m] ≠ ρ.letter .even → tO a e m = 0)
  (htI : ∀ a e m (hm : m < ((withReaders T.signature).input a.1).length),
    ((withReaders T.signature).input a.1)[m] ≠ ρ.letter .even → tI a e m = 0)
  (hsecA : ∀ a j i, (∀ m, posSec secA ((withReaders T.signature).output a.1) m j = tO a (εOf a j i) m) ∧
    ∀ m, posSec secA ((withReaders T.signature).input a.1) m i = tI a (εOf a j i) m)
  (hXT : ∀ a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uL a' b c) a,
    KHolds C (fun x t => sec x t + secA x t) rS (Ψk a b c) r)
  (hparL : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

include hsecA hXT in
/-- **The parts of the family at the sector vectors satisfy the shifted port laws** at the sectors `sec`. -/
theorem kHolds_epsFamK (p : Σ a, E a) (b c : J₀) :
    ∀ r ∈ atomRelsE ρ rS roleOf (fun a' => uL a' b c) p.1 (tO p.1 p.2) (tI p.1 p.2),
      KHolds C sec rS (epsFamK C εOf Ψk p b c) r := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  refine (kHolds_shift_iff C sec secA rS (tO p.1 p.2) (tI p.1 p.2) _ (fun j i hne => ?_) r).1
    (kHolds_secMaskW C _ rS _ _ r (hXT p.1 b c r hr))
  unfold epsFamK at hne
  rw [bitBlk_secMaskW] at hne
  split_ifs at hne with he
  · rw [← he]
    exact hsecA p.1 j i
  · exact absurd rfl hne

/-- The indexed family vanishing off a pair of outer labels. -/
def maskFamE (b c : J₀) (p : Σ a, E a) (b' c' : J₀) :
    Matrix (WordIdx K.dim ((withReaders T.signature).output p.1.1))
      (WordIdx K.dim ((withReaders T.signature).input p.1.1)) ℂ :=
  if b' = b ∧ c' = c then epsFamK C εOf Ψk p b' c' else 0

include hμ hA hXo hL hsec0 htO htI hsecA hXT hparL in
/-- **The bit split of the atoms at the sectors of their legs of `A`** (Lemmas 17.26 and 17.27): the bit blocks of
the parts of the family at the sector vectors are multiples of the phase bit parts at the sectors, at the sectors of
the hubs, when the Kronecker forms satisfy the port laws at the summed sectors. -/
theorem bitBlocks_epsAtomsL :
    BitBlocks K (epsFamK C εOf Ψk) C (atomBtE ρ rS C roleOf hcoup tO tI off uL)
      (hubSec C sec (fun p : Σ a, E a => atomHub ρ roleOf hcoup p.1)) := by
  refine bitBlocks_of_phase (fun p b c τ => qAtomRel C rS (QIsX ρ) hμ
      (fun q : Σ a, E a => atomRelsE ρ rS roleOf (fun a' => uL a' b c) q.1 (tO q.1 q.2) (tI q.1 q.2))
      (fun q => atomHub ρ roleOf hcoup q.1)
      (fun q => atomδE ρ rS roleOf hcoup (fun a' => uL a' b c) q.1 (tO q.1 q.2) (tI q.1 q.2))
      (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 q.1 _ _
        (htO q.1 q.2) (htI q.1 q.2)).live)
      (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 q.1 _ _
        (htO q.1 q.2) (htI q.1 q.2)).move) (fun q => off q.1) p b c τ)
    _ _ (fun p b c τ => atom_phaseE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) p.1 _ _
      (htO p.1 p.2) (htI p.1 p.2) (off p.1 b c) τ _) ?_
  intro p b c j i
  have hXm : ∀ q b' c', ∀ r ∈ atomRelsE ρ rS roleOf (fun a' => uL a' b c) q.1 (tO q.1 q.2) (tI q.1 q.2),
      KHolds C sec rS (maskFamE C εOf Ψk b c q b' c') r := by
    intro q b' c' r hr
    unfold maskFamE
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact kHolds_epsFamK ρ rS C roleOf sec εOf tO tI Ψk uL secA hsecA hXT q b' c' r hr
    · exact kHolds_zeroMat (C := C) (sec := sec) (rS := rS) r
  have hparm : ∀ q b' c' j i (y : WordIdx C.μx ((withReaders T.signature).output q.1.1) ×
      WordIdx C.μx ((withReaders T.signature).input q.1.1)),
      bitBlk C.sp (maskFamE C εOf Ψk b c q b' c') j i y.1 y.2 ≠ 0 →
        bitSum ((withReaders T.signature).output q.1.1) ((withReaders T.signature).input q.1.1) y = off q.1 b' c' := by
    intro q b' c' j i y hne
    unfold maskFamE at hne
    split_ifs at hne with h
    · unfold epsFamK at hne
      rw [bitBlk_secMaskW] at hne
      split_ifs at hne
      · exact hparL q.1 b' c' j i y hne
      · exact absurd rfl hne
    · exact absurd rfl hne
  have h := qAtom_rel (maskFamE C εOf Ψk b c) C sec rS (QIsX ρ) hμ
    (fun q : Σ a, E a => atomRelsE ρ rS roleOf (fun a' => uL a' b c) q.1 (tO q.1 q.2) (tI q.1 q.2))
    (fun q => atomHub ρ roleOf hcoup q.1)
    (fun q => atomδE ρ rS roleOf hcoup (fun a' => uL a' b c) q.1 (tO q.1 q.2) (tI q.1 q.2))
    (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 q.1 _ _
      (htO q.1 q.2) (htI q.1 q.2)).live)
    (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 q.1 _ _
      (htO q.1 q.2) (htI q.1 q.2)).move) (fun q => off q.1) hsec0 hXm hparm
    (fun q b' c' j i hne p' hp => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uL a' b c) sec hsec0 q.1
      _ _ (htO q.1 q.2) (htI q.1 q.2)).sec _ j i (hXm q b' c') hne p' hp) p b c j i
  have e : maskFamE C εOf Ψk b c p b c = epsFamK C εOf Ψk p b c := by simp [maskFamE]
  rw [e] at h
  exact h

end Split

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
