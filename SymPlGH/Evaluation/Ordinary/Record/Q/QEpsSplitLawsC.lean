module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLabelDataAtEC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsConst
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupSec
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps

/-!
# The sector and pin laws of the bit split at the sectors read off the configurations

Section 17 (Clifford summands,; the sectors of the ports of a role differ by its shifts), Lemma 17.27 (Clifford
summands: the fixed changes of the sector).

At fixed sectors of the legs of `A` the port laws of an odd field or an odd leaf move their exponents by the sector of
the leg of `A` they carry, so their bit relations have only the zero solution off the twist of the line bit plus the
sector at the second input (`role_pin_zeroE`, `atomPinE`). For the bit split of the atoms at the sectors read off
their configurations (`qSplitAtomsC`), a nonzero matrix part sits at the offsets of the shifted port laws at the
sector vector of its atom (`secAt_qSplitAtomsC`) and at the fixed twist `atomPinE` (`pinLaw_qSplitAtomsC`); so do the
tables of the matrix parts at the outer labels of their paths, at the offsets `qCodeδC` (`entrySec_qM₀TableKC`,
`twistFixed_qM₀TableKC`). The cups at a sector have the sectors of the relaxed cups (`entrySec_qRelCupε`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

section RolePins

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2)

/-- For `τ ≠ u + s`, the two pin signs of a field with sectors, with first sector carry flag
    `false` and `true`, differ. -/
theorem sign_pin_fieldE (r0 rO rA : Bool) (u s τ : Fin 2) (hτ : τ ≠ u + s) :
    iPow (qLineExp u + 2 * f4 (secCarry false rO 0) + 2 * f4 (secCarry false rA s)) *
        sgnOf (τ * (if false = r0 then 1 else 0)) ≠
      iPow (0 + 2 * f4 (secCarry true rO 0) + 2 * f4 (secCarry true rA s)) *
        sgnOf (τ * (if true = r0 then 1 else 0)) := by
  fin_cases u <;> fin_cases τ <;> fin_cases s <;> cases r0 <;> cases rO <;> cases rA <;>
    simp_all [iPow, qLineExp, sgnOf, f4, secCarry] <;> norm_num [Complex.ext_iff]

include hμ in
/-- **The bit relations of an odd field or an odd leaf at fixed sectors of the legs of `A`** have only the zero
solution off the twist of the line bit plus the sector at the second input. -/
theorem role_pin_zeroE (u : Fin 2 × Fin 2) (k : CompiledRole N W) (hk : (∃ r o, k = .oddField r o) ∨
      ∃ r o, k = .oddLeaf r o) (wo wi : List (Fin T.letters))
    (hwo : wo = (k.output ρ.words).map ρ.letter) (hwi : wi = k.input.map ρ.letter)
    (hne : 0 < wo.length + wi.length) (tO tI : ℕ → Fin 2)
    (htO : ∀ m (hm : m < wo.length), wo[m] ≠ ρ.letter .even → tO m = 0)
    (htI : ∀ m (hm : m < wi.length), wi[m] ≠ ρ.letter .even → tI m = 0)
    (rels : List QRel) (hrels : rels = roleRelsE ρ rS wo wi tO tI u k)
    (hub : Fin wo.length ⊕ Fin wi.length) (hh : hub = hubPos wo wi (roleSide k) (roleM k) hne)
    (d : Fin 2) (δ : Fin wo.length ⊕ Fin wi.length → Fin 2) (hδ : δ = pairδ hub d) (off τ : Fin 2)
    (hτ : τ ≠ u.1 + tI 1)
    (hreach : ∀ y, bitSum wo wi y = off → Relation.ReflTransGen (fun y z => ∃ r : Fin rels.length,
      z = qMove wo wi rels[r] y) (baseBits hμ wo wi hub off) y) :
    ∀ B, (qBitRel wo wi rels (posRS rS wo) (posRS rS wi) (qSecTmpl (QIsX ρ) wo (posOut δ) τ)
      (qSecTmpl (QIsX ρ) wi (posIn δ) τ) off (baseBits hμ wo wi hub off) hreach).Sat B → B = 0 := by
  have hx : ∀ o, ρ.letter (.odd o) ≠ ρ.letter .even := fun o h => not_qIsX_even ρ (h ▸ qIsX_odd ρ o)
  subst hrels
  rcases hk with ⟨r, o, rfl⟩ | ⟨r, o, rfl⟩
  · have ht0 : tO 0 = 0 := htO 0 (by subst hwo; simp [CompiledRole.output])
      (by subst hwo; simpa [CompiledRole.output] using hx o)
    refine BitRel.zero_of_two _ ⟨0, by simp [roleRelsE, roleRels, pairRels]⟩
      ⟨1, by simp [roleRelsE, roleRels, pairRels]⟩ (fun y => rfl) (fun y => ?_)
    have g0 : (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o))[(⟨0, by
        simp [roleRelsE, roleRels, pairRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o)).length)] =
        .comm false false (qLineExp u.1 + 2 * f4 (secCarry false (posRS rS wo 0) (tO 0)) +
          2 * f4 (secCarry false (posRS rS wi 1) (tI 1))) false 0 1 := rfl
    have g1 : (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o))[(⟨1, by
        simp [roleRelsE, roleRels, pairRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o)).length)] =
        .comm true true (0 + 2 * f4 (secCarry true (posRS rS wo 0) (tO 0)) +
          2 * f4 (secCarry true (posRS rS wi 1) (tI 1))) false 0 1 := rfl
    show LabelProp.qSign _ _ _ _ (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o))[(⟨0, by
        simp [roleRelsE, roleRels, pairRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o)).length)] *
        zSign _ _ _ y ≠
      LabelProp.qSign _ _ _ _ (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o))[(⟨1, by
        simp [roleRelsE, roleRels, pairRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddField r o)).length)] *
        zSign _ _ _ y
    rw [g0, g1]
    simp only [zSign, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [qSign_tmpl_comm, qSign_tmpl_comm, ht0]
    have hd0 : posOut δ 0 = 0 := by
      subst hδ hh hwo
      simp [posOut, pairδ, roleSide, roleM, hubPos, CompiledRole.output]
    rw [hd0]
    have hxo : QIsX ρ (ρ.letter (.odd o)) := qIsX_odd ρ o
    have he : ¬ QIsX ρ (ρ.letter .even) := not_qIsX_even ρ
    subst hwo hwi
    simp only [qCoef, CompiledRole.output, CompiledRole.input, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, hxo, and_true,
      Nat.one_lt_succ_succ, List.getElem_cons_succ, he, and_false, ↓reduceIte, add_zero, mul_zero, zero_mul]
    exact sign_pin_fieldE _ _ _ u.1 (tI 1) τ hτ
  · have ht1 : tI 1 = 0 := htI 1 (by subst hwi; simp [CompiledRole.input])
      (by subst hwi; simpa [CompiledRole.input] using hx o)
    rw [ht1, add_zero] at hτ
    refine BitRel.zero_of_fixed _ ⟨0, by simp [roleRelsE, roleRels]⟩ (fun y => ?_) (fun y => ?_)
    · have g0 : (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o))[(⟨0, by simp [roleRelsE, roleRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o)).length)] =
          .inn false true (qLineExp u.1 + 2 * f4 (secCarry false (posRS rS wi 1) (tI 1)) +
            2 * f4 (secCarry true (posRS rS wi 1) (tI 1))) 1 1 := rfl
      show qMove _ _ (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o))[(⟨0, by simp [roleRelsE, roleRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o)).length)] y = y
      rw [g0]
      simp [qMove]
    · have g0 : (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o))[(⟨0, by simp [roleRelsE, roleRels]⟩ :
          Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o)).length)] =
          .inn false true (qLineExp u.1 + 2 * f4 (secCarry false (posRS rS wi 1) (tI 1)) +
            2 * f4 (secCarry true (posRS rS wi 1) (tI 1))) 1 1 := rfl
      show LabelProp.qSign _ _ _ _ (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o))[(⟨0, by
          simp [roleRelsE, roleRels]⟩ : Fin (roleRelsE ρ rS wo wi tO tI u (CompiledRole.oddLeaf r o)).length)] *
          zSign _ _ _ y ≠ 1
      rw [g0, ht1]
      have hs : ∀ P r', secCarry P r' 0 = 0 := fun P r' => by unfold secCarry; split_ifs <;> rfl
      simp only [hs]
      have hf0 : ∀ v : Fin 2, qLineExp v + 2 * f4 0 + 2 * f4 0 = qLineExp v := by decide
      rw [hf0]
      simp only [zSign, mul_one, LabelProp.qSign]
      rw [qdAt_tmpl, qdAt_tmpl]
      have hxo : QIsX ρ (ρ.letter (.odd o)) := qIsX_odd ρ o
      have hd : posIn δ 1 = 0 := by
        subst hδ hh hwi
        simp [posIn, pairδ, roleSide, roleM, hubPos, CompiledRole.input]
      rw [hd]
      subst hwi
      simp only [qCoef, CompiledRole.input, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        Nat.one_lt_succ_succ, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, hxo, and_true,
        zero_mul, add_zero]
      exact sign_pin_leaf (rS (ρ.letter (.odd o))) u.1 τ hτ

variable (roleOf : Fin T.signature.coupons → CompiledRole N W)

/-- **The fixed twist of an atom at fixed sectors of the legs of `A`**: the line bit plus the sector at the second
input at an odd field and at an odd leaf, none at the other atoms. -/
def atomPinE (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2) (a : RefAtom (withReaders T.signature))
    (tI : ℕ → Fin 2) : Option (Fin 2) :=
  (atomPin roleOf uE a).map (· + tI 1)

/-- An atom has a pin with sectors iff it has a pin. -/
theorem atomPinE_ne_none (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
    (a : RefAtom (withReaders T.signature)) (tI : ℕ → Fin 2) :
    atomPinE roleOf uE a tI ≠ none ↔ atomPin roleOf uE a ≠ none := by
  unfold atomPinE
  cases atomPin roleOf uE a <;> simp

/-- If an atom with sectors has pin `f`, it is a coupon of an odd field or odd leaf role and `f =
    (uE a).1 + tI 1`. -/
theorem atomPinE_spec (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2) (a : RefAtom (withReaders T.signature))
    (tI : ℕ → Fin 2) (f : Fin 2) (hp : atomPinE roleOf uE a tI = some f) :
    ∃ d, a.1 = Fin.castAdd T.letters d ∧ ((∃ r o, roleOf d = .oddField r o) ∨ ∃ r o, roleOf d = .oddLeaf r o) ∧
      f = (uE a).1 + tI 1 := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left d =>
    refine ⟨d, rfl, ?_⟩
    unfold atomPinE atomPin at hp
    simp only [Fin.addCases_left] at hp
    split at hp
    · next r' o' h =>
      simp only [Option.map_some, Option.some.injEq] at hp
      exact ⟨Or.inl ⟨r', o', h⟩, hp.symm⟩
    · next r' o' h =>
      simp only [Option.map_some, Option.some.injEq] at hp
      exact ⟨Or.inr ⟨r', o', h⟩, hp.symm⟩
    · simp at hp
  | right x =>
    unfold atomPinE atomPin at hp
    simp at hp

variable (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

include hμ in
/-- **The bit relations of an atom at fixed sectors of the legs of `A` with a fixed twist have only the zero solution
at the other twist.** -/
theorem atom_pin_zeroE (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
    (a : RefAtom (withReaders T.signature)) (tO tI : ℕ → Fin 2)
    (htO : ∀ m (hm : m < ((withReaders T.signature).output a.1).length),
      ((withReaders T.signature).output a.1)[m] ≠ ρ.letter .even → tO m = 0)
    (htI : ∀ m (hm : m < ((withReaders T.signature).input a.1).length),
      ((withReaders T.signature).input a.1)[m] ≠ ρ.letter .even → tI m = 0)
    (τ f : Fin 2) (hp : atomPinE roleOf uE a tI = some f) (hτ : τ ≠ f) (off : Fin 2)
    (hreach : ∀ y, bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off →
      Relation.ReflTransGen (fun y z => ∃ r : Fin (atomRelsE ρ rS roleOf uE a tO tI).length,
        z = qMove ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
          (atomRelsE ρ rS roleOf uE a tO tI)[r] y)
        (baseBits hμ ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
          (atomHub ρ roleOf hcoup a) off) y) :
    ∀ B, (qBitRel ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
      (atomRelsE ρ rS roleOf uE a tO tI) (posRS rS ((withReaders T.signature).output a.1))
      (posRS rS ((withReaders T.signature).input a.1))
      (qSecTmpl (QIsX ρ) ((withReaders T.signature).output a.1) (posOut (atomδE ρ rS roleOf hcoup uE a tO tI)) τ)
      (qSecTmpl (QIsX ρ) ((withReaders T.signature).input a.1) (posIn (atomδE ρ rS roleOf hcoup uE a tO tI)) τ) off
      (baseBits hμ ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1)
        (atomHub ρ roleOf hcoup a) off) hreach).Sat B → B = 0 := by
  obtain ⟨d, hd, hk, hf⟩ := atomPinE_spec roleOf uE a tI f hp
  obtain ⟨i, r⟩ := a
  simp only at hd
  subst hd
  exact role_pin_zeroE ρ rS C hμ (uE (Fin.castAdd _ d, r)) (roleOf d) hk _ _ (coupon_output ρ roleOf hcoup d)
    (coupon_input ρ roleOf hcoup d) (atom_ne ρ roleOf hcoup (Fin.castAdd _ d, r)) tO tI htO htI _
    (atomRelsE_coupon ρ rS roleOf uE d r tO tI) _ (atomHub_coupon ρ roleOf hcoup d r) _ _ rfl off τ
    (by rw [← hf]; exact hτ) _

/-- **The offsets of an atom at fixed sectors depend on its edge and line bits only.** -/
theorem atomδE_congr (uE uE' : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
    (k : Fin (withReaders T.signature).coupons) (r r' : TagRefs) (h : uE (k, r) = uE' (k, r'))
    (tO tI : ℕ → Fin 2) :
    atomδE ρ rS roleOf hcoup uE (k, r) tO tI = atomδE ρ rS roleOf hcoup uE' (k, r') tO tI := by
  unfold atomδE atomShiftE
  rw [h]
  rfl

end RolePins

section CupsEps

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [DecidablePred (QIsX ρ)] [NeZero T.letters]
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd) {K : Type} [Field K]
  (rdS : ∀ y, Fin (sd ^ s y) → Fin 2) {J₀ : Type} (εS : ∀ y (_ _ : J₀), Fin (sd ^ s y) → Fin 2)
  (hdual : ∀ x c, rdS (ρ.letter (CompiledLetter.dualL x)) (relPartner ρ hsd crd x c) = rdS (ρ.letter x) c)
  (h0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)

/-- The sector law from the support of a matrix. -/
theorem entrySec_of_support {n : ℕ} {isX : Fin n → Prop} [DecidablePred isX] {dS : Fin n → ℕ}
    {rd : ∀ x, Fin (dS x) → Fin 2} {u v : List (Fin n)} {δo δi : ℕ → Fin 2} {τ : Fin 2}
    {X Y : Matrix (WordIdx dS v) (WordIdx dS u) K} (hXY : ∀ o i, Y o i ≠ 0 → X o i ≠ 0)
    (h : EntrySec isX rd δo δi τ X) : EntrySec isX rd δo δi τ Y :=
  fun o i hne => h o i (hXY o i hne)

include hdual h0 in
/-- **The cups of a letter at a sector have the sectors of the relaxed cups** at the offsets zero (the hypothesis
`hcupsec` at every sector). -/
theorem entrySec_qRelCupε (a' : Fin T.letters) (g : Fin 2)
    (p : Path J₀ ([] : List (Fin T.letters))) (q : Path J₀ [qDualLetter ρ a', a']) (τ : Fin 2) :
    EntrySec (QIsX ρ) rdS (fun _ => 0) (fun _ => 0) τ
      (qCupBase ρ (fun x (l' m' : J₀) => qRelM₀ε ρ hsd crd (K := K) rdS εS x l' m' g τ) a' p q) := by
  classical
  unfold qCupBase
  split_ifs with h
  · refine entrySec_castBlkW _ _ (fun _ _ => entrySec_of_support (X := qRelM₀ ρ hsd crd (K := K) rdS _ τ)
      (fun o i hne => ?_) (entrySec_qRelM₀ ρ hsd crd rdS hdual h0 _ τ)) p q
    unfold qRelM₀ε at hne
    unfold qRelM₀
    beta_reduce at hne
    split_ifs at hne with h1
    · simp only [h1.1, h1.2.2, and_self, ↓reduceIte]
      exact one_ne_zero
    · exact absurd rfl hne
  · exact entrySec_zero _ _ τ

end CupsEps

section SplitC

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (C.μx x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if C.μx x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (C.μx x)) (k : Fin (nb x)), bx x t k = fin2 t.val)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (εC : ∀ k : Fin (withReaders T.signature).coupons, Config D → J₀ → J₀ → SecAtom ρ (k, qNoRefs))

variable {kt : ℕ} (εOf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders T.signature),
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      SecAtom ρ a)
  (Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders T.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (uEt : (Fin kt → Fin D) → RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (secA : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (hsecA : ∀ t a j i, (∀ m, posSec secA ((withReaders T.signature).output a.1) m j =
      tOε ρ a (εOf t a j i) m) ∧
    ∀ m, posSec secA ((withReaders T.signature).input a.1) m i = tIε ρ a (εOf t a j i) m)
  (hXT : ∀ t a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uEt t a' b c) a,
    KHolds C (fun x t => sec x t + secA x t) rS (Ψk t a b c) r)
  (hparL : ∀ t a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk t a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = offK a.1 b c)
  (huC : ∀ t (a : RefAtom (withReaders T.signature)) b d,
    uEt t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
  (hεC : ∀ t (a : RefAtom (withReaders T.signature)) b c j i, bitBlk C.sp (Ψk t a b c) j i ≠ 0 →
    εOf t a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c)


variable {sd : ℕ} {s : Fin T.letters → ℕ} (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  (rdS : ∀ x, Fin (sd ^ s x) → Fin 2)

include hμ hA hXo hL hsec0 in
/-- **The sectors of the matrix parts of the bit split at the sectors read off the configurations**: at the offsets
of the shifted port laws at the sector vector of the atom, the twist zero when no position is of type `X`. -/
theorem secAt_qSplitAtomsC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output a.1))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input a.1))
    (hne : (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC
      t).M₀ a b c τ j i ≠ 0) :
    SecAt (QIsX ρ) sec ((withReaders T.signature).output a.1) j
        (posOut (atomδE ρ rS roleOf hcoup (fun a' => uEt t a' b c) a (tOε ρ a (εAt ρ εC t a b c))
          (tIε ρ a (εAt ρ εC t a b c)))) τ ∧
      SecAt (QIsX ρ) sec ((withReaders T.signature).input a.1) i
        (posIn (atomδE ρ rS roleOf hcoup (fun a' => uEt t a' b c) a (tOε ρ a (εAt ρ εC t a b c))
          (tIε ρ a (εAt ρ εC t a b c)))) τ ∧
      (NoX (QIsX ρ) ((withReaders T.signature).output a.1) → NoX (QIsX ρ) ((withReaders T.signature).input a.1) →
        τ = 0) := by
  obtain ⟨hτ, hbb⟩ := ofBlocks_M₀_ne_zero _ hne
  have hε := hεC t a b c j i hbb
  have hK := kHolds_epsFamK ρ rS C roleOf sec (εOf t) (tOε ρ) (tIε ρ) (Ψk t) (uEt t) secA (hsecA t) (hXT t)
    ⟨a, εOf t a j i⟩ b c
  have hb' : bitBlk C.sp (epsFamK C (εOf t) (Ψk t) ⟨a, εOf t a j i⟩ b c) j i ≠ 0 := by
    unfold epsFamK
    rw [bitBlk_secMaskW, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact hbb
  have hg := (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uEt t a' b c) sec hsec0 a
    (tOε ρ a (εOf t a j i)) (tIε ρ a (εOf t a j i)) (ht_oε ρ a _) (ht_iε ρ a _)).sec _ j i hK hb'
  rw [hε] at hg
  have hτ' : secAt C sec j i (atomHub ρ roleOf hcoup a) = τ := hτ
  refine ⟨fun m hm hx => ?_, fun m hm hx => ?_, fun ho hi => ?_⟩
  · have e := hg (Sum.inl ⟨m, hm⟩) hx
    simp only [Sum.elim_inl] at e
    rw [e]
    unfold secAt at hτ'
    rw [hτ']
    simp only [posOut, hm, ↓reduceDIte]
  · have e := hg (Sum.inr ⟨m, hm⟩) hx
    simp only [Sum.elim_inr] at e
    rw [e]
    unfold secAt at hτ'
    rw [hτ']
    simp only [posIn, hm, ↓reduceDIte]
  · rw [← hτ']
    unfold secAt
    rcases hh : atomHub ρ roleOf hcoup a with p | p
    · obtain ⟨t', ht⟩ := posSec_lt sec _ p.1 p.2 j
      simp only [Sum.elim_inl]
      rw [ht, hsec0 _ t' (ho p.1 p.2)]
    · obtain ⟨t', ht⟩ := posSec_lt sec _ p.1 p.2 i
      simp only [Sum.elim_inr]
      rw [ht, hsec0 _ t' (hi p.1 p.2)]

include huC in
/-- The offsets of an atom at the sectors read off its configuration are `qCodeδC`. -/
theorem atomδE_εAt (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) :
    atomδE ρ rS roleOf hcoup (fun a' => uEt t a' b c) a (tOε ρ a (εAt ρ εC t a b c)) (tIε ρ a (εAt ρ εC t a b c)) =
      qCodeδC ρ rS roleOf hcoup uC εC t a b c := by
  unfold qCodeδC δKR
  exact atomδE_congr ρ rS roleOf hcoup _ _ a.1 a.2 qNoRefs (huC t a b c) _ _

include hμ hA hXo hL hsec0 huC in
/-- **The tables of the matrix parts of the bit split at the sectors read off the configurations have their sectors
at the offsets `qCodeδC`** at the outer labels of their paths (the hypothesis `hM₀s`). -/
theorem entrySec_qM₀TableKC (hW : ∀ x l l' c t, W₀ x l l' c t ≠ 0 → rdS x c = sec x t) (t : Fin kt → Fin D)
    (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)) (τ : Fin 2) :
    EntrySec (QIsX ρ) rdS (posOut (qCodeδC ρ rS roleOf hcoup uC εC t a (p 0) (p (Fin.last _))))
      (posIn (qCodeδC ρ rS roleOf hcoup uC εC t a (p 0) (p (Fin.last _)))) τ
      (qM₀TableK W₀ κ (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT
        hparL hεC t) a p q τ) :=
  entrySec_qM₀TableK (QIsX ρ) W₀ sec rdS κ hW
    (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC t)
    (fun k b c => posOut (qCodeδC ρ rS roleOf hcoup uC εC t k b c))
    (fun k b c => posIn (qCodeδC ρ rS roleOf hcoup uC εC t k b c))
    (fun k b c τ j i hne => by
      have h := secAt_qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT
        hparL hεC t k b c τ j i hne
      rw [atomδE_εAt ρ rS roleOf hcoup uC εC uEt huC] at h
      exact h)
    a p q τ

/-- **The fixed twist of a coupon at a configuration and outer labels**, at the sector vector read off them. -/
def qPinCE (k : Fin (withReaders T.signature).coupons) (τc : Config D) (l d : J₀) : Option (Fin 2) :=
  atomPinE roleOf (fun _ => uC k τc l d) (k, qNoRefs) (tIε ρ (k, qNoRefs) (εC k τc l d))

/-- A coupon has a pin at a configuration iff its atom has a pin. -/
theorem qPinCE_ne_none (k : Fin (withReaders T.signature).coupons) (τc : Config D) (l d : J₀) :
    qPinCE ρ roleOf uC εC k τc l d ≠ none ↔ atomPin roleOf (fun _ => (0, 0)) (k, qNoRefs) ≠ none := by
  unfold qPinCE
  rw [atomPinE_ne_none]
  unfold atomPin
  induction k using Fin.addCases with
  | left d' =>
    simp only [Fin.addCases_left]
    split <;> simp
  | right x => simp only [Fin.addCases_right]

include hμ hA hXo hL hsec0 huC in
/-- **The matrix parts of the bit split at the sectors read off the configurations sit at the fixed twists
`qPinCE`.** -/
theorem pinLaw_qSplitAtomsC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output a.1))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input a.1))
    (hne : (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC
      t).M₀ a b c τ j i ≠ 0)
    (f : Fin 2) (hp : qPinCE ρ roleOf uC εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c = some f) :
    τ = f := by
  obtain ⟨hτ, hbb⟩ := ofBlocks_M₀_ne_zero _ hne
  have hε := hεC t a b c j i hbb
  by_contra hτf
  have hXm : ∀ q b' c', ∀ r ∈ atomRelsE ρ rS roleOf (fun a' => uEt t a' b c) q.1 (tOε ρ q.1 q.2) (tIε ρ q.1 q.2),
      KHolds C sec rS (maskFamE C (εOf t) (Ψk t) b c q b' c') r := by
    intro q b' c' r hr
    unfold maskFamE
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact kHolds_epsFamK ρ rS C roleOf sec (εOf t) (tOε ρ) (tIε ρ) (Ψk t) (uEt t) secA (hsecA t) (hXT t) q b' c' r hr
    · exact kHolds_zeroMat (C := C) (sec := sec) (rS := rS) r
  have hparm : ∀ q b' c' j i (y : WordIdx C.μx ((withReaders T.signature).output q.1.1) ×
      WordIdx C.μx ((withReaders T.signature).input q.1.1)),
      bitBlk C.sp (maskFamE C (εOf t) (Ψk t) b c q b' c') j i y.1 y.2 ≠ 0 →
        bitSum ((withReaders T.signature).output q.1.1) ((withReaders T.signature).input q.1.1) y =
          offK q.1.1 b' c' := by
    intro q b' c' j i y hne
    unfold maskFamE at hne
    split_ifs at hne with h
    · unfold epsFamK at hne
      rw [bitBlk_secMaskW] at hne
      split_ifs at hne
      · exact hparL t q.1 b' c' j i y hne
      · exact absurd rfl hne
    · exact absurd rfl hne
  have h := qAtom_rel (maskFamE C (εOf t) (Ψk t) b c) C sec rS (QIsX ρ) hμ
    (fun q : Σ a, SecAtom ρ a => atomRelsE ρ rS roleOf (fun a' => uEt t a' b c) q.1 (tOε ρ q.1 q.2) (tIε ρ q.1 q.2))
    (fun q => atomHub ρ roleOf hcoup q.1)
    (fun q => atomδE ρ rS roleOf hcoup (fun a' => uEt t a' b c) q.1 (tOε ρ q.1 q.2) (tIε ρ q.1 q.2))
    (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uEt t a' b c) sec hsec0 q.1 _ _
      (ht_oε ρ q.1 q.2) (ht_iε ρ q.1 q.2)).live)
    (fun q => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uEt t a' b c) sec hsec0 q.1 _ _
      (ht_oε ρ q.1 q.2) (ht_iε ρ q.1 q.2)).move) (fun q => offK q.1.1) hsec0 hXm hparm
    (fun q b' c' j i hne p' hp' => (atom_goodE ρ rS C hμ hA hXo hL roleOf hcoup (fun a' => uEt t a' b c) sec hsec0
      q.1 _ _ (ht_oε ρ q.1 q.2) (ht_iε ρ q.1 q.2)).sec _ j i (hXm q b' c') hne p' hp') ⟨a, εOf t a j i⟩ b c j i
  have e : maskFamE C (εOf t) (Ψk t) b c ⟨a, εOf t a j i⟩ b c = epsFamK C (εOf t) (Ψk t) ⟨a, εOf t a j i⟩ b c := by
    simp [maskFamE]
  have hb' : bitBlk C.sp (epsFamK C (εOf t) (Ψk t) ⟨a, εOf t a j i⟩ b c) j i = bitBlk C.sp (Ψk t a b c) j i := by
    unfold epsFamK
    rw [bitBlk_secMaskW, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  rw [e, hb'] at h
  rcases h with h0 | hs
  · exact hbb h0
  · have hτ' : hubSec C sec (fun q : Σ a, SecAtom ρ a => atomHub ρ roleOf hcoup q.1) ⟨a, εOf t a j i⟩ b c j i = τ :=
      hτ
    rw [hτ'] at hs
    have hp' : atomPinE roleOf (fun a' => uEt t a' b c) a (tIε ρ a (εOf t a j i)) = some f := by
      rw [hε]
      unfold qPinCE at hp
      unfold atomPinE at hp ⊢
      have hc := atomPin_congr roleOf (fun a' => uEt t a' b c)
        (fun _ => uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c) a.1 a.2 qNoRefs (huC t (a.1, a.2) b c)
      show Option.map _ (atomPin roleOf _ (a.1, a.2)) = some f
      rw [hc]
      exact hp
    have hz := atom_pin_zeroE ρ rS C hμ roleOf hcoup (fun a' => uEt t a' b c) a _ _ (ht_oε ρ a _) (ht_iε ρ a _) τ f
      hp' hτf (offK a.1 b c) _ _ hs
    apply hbb
    ext y' y
    exact congrFun hz (y', y)

include hμ hA hXo hL hsec0 huC in
/-- **The tables of the matrix parts of the bit split at the sectors read off the configurations sit at the fixed
twists `qPinCE`** at the outer labels of their paths (the hypothesis `hM₀pin`). -/
theorem twistFixed_qM₀TableKC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (τ : Fin 2) :
    TwistFixed (qPinCE ρ roleOf uC εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0) (p (Fin.last _))) τ
      (qM₀TableK W₀ κ (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT
        hparL hεC t) a p q τ) :=
  twistFixed_qM₀TableK W₀ κ
    (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT hparL hεC t)
    (fun k b c => qPinCE ρ roleOf uC εC k.1 (refConfig (List.ofFn t, List.ofFn t) k.2) b c)
    (fun k b c τ j i hne f hf => pinLaw_qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK uC εC εOf Ψk
      uEt secA hsecA hXT hparL huC hεC t k b c τ j i hne f hf) a p q τ

end SplitC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
