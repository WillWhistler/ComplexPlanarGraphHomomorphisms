module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit

/-!
# The parts of a family whose blocks have one sector vector

Lemma 17.27 (Clifford summands: the corner twists of the `A` legs), Lemma 17.26 (the tags and labels, hence the
sectors of the legs of `A`, are fixed before the bits are summed).

When the nonzero bit blocks of an atom at a pair of outer labels have one sector vector, the part of the family at
that sector vector is the family and the parts at the other sector vectors vanish (`secMaskW_of_const`). So when the
sector vector of every atom is read off its configuration and its outer labels (`εC`), the family itself has the bit
split with the phase bit parts of the shifted port laws at that vector (`bitBlocks_atomsC`, `qSplitAtomsC`), whose
tables have the local forms of the cells of the coupons at the sectors (`qLocalForm_qBitTableKC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace LabelProp

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)

open Classical in
/-- **The part of a matrix on the pairs of matrix parts of one value of a function is the matrix or zero** when its
nonzero bit blocks have that value. -/
theorem secMaskW_of_const {wo wi : List (Fin n)} {E : Type} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → E)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (e₀ : E)
    (h : ∀ j i, bitBlk C.sp X j i ≠ 0 → f j i = e₀) (e : E) :
    secMaskW C (fun j i => f j i = e) X = if e = e₀ then X else 0 := by
  refine bitBlk_ext C fun j i => ?_
  have hz : bitBlk C.sp (0 : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) j i = 0 := by
    ext b' b
    rfl
  rw [bitBlk_secMaskW]
  rcases eq_or_ne e e₀ with rfl | he
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    split_ifs with hf
    · rfl
    · by_contra hne
      exact hf (h j i (Ne.symm hne))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he), hz]
    split_ifs with hf
    · by_contra hne
      exact he (hf ▸ h j i hne)
    · rfl

end LabelProp

namespace Ribbon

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

/-- **The sector vector of an atom at a tuple of tags and outer labels**, read off its configuration. -/
abbrev εAt (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) : SecAtom ρ a :=
  εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c

/-- **The phase bit parts of the atoms at the sectors read off their configurations.** -/
abbrev atomBtC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) (τ : Fin 2) :=
  atomBtE ρ rS C roleOf hcoup (tOε ρ) (tIε ρ) (fun a => offK a.1) (uEt t) ⟨a, εAt ρ εC t a b c⟩ b c τ

include hμ hA hXo hL hsec0 hsecA hXT hparL hεC in
/-- **The bit split of the atoms at the sectors read off their configurations** (Lemmas 17.27 and 17.26): the
bit blocks of the family are multiples of the phase bit parts of the shifted port laws at the sector vector of the
atom. -/
theorem bitBlocks_atomsC (t : Fin kt → Fin D) :
    BitBlocks Kc (Ψk t) C (atomBtC ρ rS C roleOf hcoup offK εC uEt t) (hubSec C sec (atomHub ρ roleOf hcoup)) := by
  intro a b c j i
  obtain ⟨z, hz⟩ := bitBlocks_epsAtomsL ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 (εOf t) (tOε ρ) (tIε ρ) (Ψk t)
    (fun a => offK a.1) (uEt t) secA (ht_oε ρ) (ht_iε ρ) (hsecA t) (hXT t) (hparL t) ⟨a, εAt ρ εC t a b c⟩ b c j i
  refine ⟨z, ?_⟩
  have e := secMaskW_of_const C (εOf t a) (Ψk t a b c) (εAt ρ εC t a b c) (hεC t a b c) (εAt ρ εC t a b c)
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at e
  have e2 : epsFamK C (εOf t) (Ψk t) ⟨a, εAt ρ εC t a b c⟩ b c = Ψk t a b c := e
  rw [e2] at hz
  exact hz

/-- **The bit split of the atoms at the sectors read off their configurations** (`Sq` with `hpair`). -/
def qSplitAtomsC (t : Fin kt → Fin D) :
    QSplitK Kc (Ψk t) C (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a => (withReaders T.signature).output a.1) :=
  QSplitK.ofBlocks (bitBlocks_atomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA hXT
    hparL hεC t)

include hnb hbxv hμ hκι huC in
/-- **The tables of the bit parts of the bit split at the sectors read off the configurations have the local forms of
the cells of their coupons at these sectors** (the hypothesis `hBs`). -/
theorem qLocalForm_qBitTableKC (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) :
    QLocalForm nb bx ι
      (fun τ => qBitTableK κ (qSplitAtomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf Ψk uEt secA hsecA
        hXT hparL hεC t) a p q τ)
      (atomCellε ρ rS nb roleOf hcoup offK uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0)
        (p (Fin.last ((withReaders T.signature).input a.1).length))
        (epsRaw (εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0)
          (p (Fin.last ((withReaders T.signature).input a.1).length))))) := by
  obtain ⟨k, r⟩ := a
  have h := phaseBt_localForm nb bx hnb hbxv hμ κ ι hκι
    (atomLinE ρ rS roleOf hcoup (fun a' => uEt t a' (p 0) (p (Fin.last _))) (k, r)
      (tOε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _))))
      (tIε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _)))) (offK k (p 0) (p (Fin.last _))))
    (-(atomLinE ρ rS roleOf hcoup (fun a' => uEt t a' (p 0) (p (Fin.last _))) (k, r)
      (tOε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _))))
      (tIε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _)))) (offK k (p 0) (p (Fin.last _)))
        (atomHub ρ roleOf hcoup (k, r)) * f4 (offK k (p 0) (p (Fin.last _)))))
    (atomAtt ρ rS roleOf (k, r)) (atomAtt ρ rS roleOf (k, r) (atomHub ρ roleOf hcoup (k, r)) *
      offK k (p 0) (p (Fin.last _))) (offK k (p 0) (p (Fin.last _)))
  have e1 := atomLinE_congr ρ rS roleOf hcoup (fun a' => uEt t a' (p 0) (p (Fin.last _)))
    (fun _ => uC k (refConfig (List.ofFn t, List.ofFn t) r) (p 0) (p (Fin.last _))) k r qNoRefs
    (huC t (k, r) _ _) (tOε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _))))
    (tIε ρ (k, r) (εAt ρ εC t (k, r) (p 0) (p (Fin.last _)))) (offK k (p 0) (p (Fin.last _)))
  unfold atomCellε
  rw [← e1]
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
