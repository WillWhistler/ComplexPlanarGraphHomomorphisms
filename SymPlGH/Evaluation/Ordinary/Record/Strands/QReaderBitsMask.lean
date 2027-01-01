module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsConst

/-!
# The bit blocks of the readers from the laws of the readers

See Lemmas 17.26 and 17.27.

The bit split of the atoms at the sectors read off their configurations (`bitBlocks_atomsC`) asks for the laws of every
atom. The bit blocks of a reader are multiples of its phase bit part as soon as the laws hold at the readers: the
family kept at the readers and zero at the coupons (`readerMaskFam`) satisfies the laws of every atom, the zero matrix
satisfying every port law, and agrees with the family at the readers (`bitBlocks_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  {D : ℕ} [NeZero D]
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

/-- **The family kept at the readers**: the family at the reader atoms and zero at the coupons. -/
def readerMaskFam (t : Fin kt → Fin D) (a : RefAtom (withReaders T.signature)) (b c : J₀) :
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ :=
  if (a.1 : ℕ) < T.signature.coupons then 0 else Ψk t a b c

/-- At a reader atom, the masked family is the family `Ψk`. -/
theorem readerMaskFam_reader (t : Fin kt → Fin D) (x : Fin T.letters) (r : TagRefs) (b c : J₀) :
    readerMaskFam Ψk t (Fin.natAdd T.signature.coupons x, r) b c = Ψk t (Fin.natAdd T.signature.coupons x, r) b c :=
  ite_eq_right_of_eq_false _ _ (eq_false (by simp))

/-- At a coupon atom, the masked family vanishes. -/
theorem readerMaskFam_coupon (t : Fin kt → Fin D) (k : Fin T.signature.coupons) (r : TagRefs) (b c : J₀) :
    readerMaskFam Ψk t (Fin.castAdd T.letters k, r) b c = 0 :=
  ite_eq_left_of_eq_true _ _ (eq_true (by simp))

variable (hXTr : ∀ t (x : Fin T.letters) (r : TagRefs) b c, ∀ rl ∈ pairRels false false true true 0 0 false 0 0,
    KHolds C (fun x t => sec x t + secA x t) rS (Ψk t (Fin.natAdd T.signature.coupons x, r) b c) rl)
  (hparR : ∀ t (x : Fin T.letters) (r : TagRefs) b c j i
      (y : WordIdx C.μx ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) ×
        WordIdx C.μx ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))),
    bitBlk C.sp (Ψk t (Fin.natAdd T.signature.coupons x, r) b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))
        ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) y =
          offK (Fin.natAdd T.signature.coupons x) b c)
  (hεCr : ∀ t (x : Fin T.letters) (r : TagRefs) b c j i,
    bitBlk C.sp (Ψk t (Fin.natAdd T.signature.coupons x, r) b c) j i ≠ 0 →
      εOf t (Fin.natAdd T.signature.coupons x, r) j i =
        εC (Fin.natAdd T.signature.coupons x) (refConfig (List.ofFn t, List.ofFn t) r) b c)

/-- The bit block of the zero matrix is zero. -/
theorem bitBlk_zero_mat {wo wi : List (Fin T.letters)} (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) :
    bitBlk C.sp (0 : Matrix (WordIdx Kc.dim wo) (WordIdx Kc.dim wi) ℂ) j i = 0 := by
  ext b' b
  rfl

include hμ hA hXo hL hsec0 hsecA hXTr hparR hεCr in
/-- **The bit blocks of the readers are multiples of their phase bit parts at the sectors read off their
configurations** (Lemmas 17.26 and 17.27), from the laws at the readers alone (`bitBlocks_atomsC` at the family
kept at the readers). -/
theorem bitBlocks_readers (t : Fin kt → Fin D) (x : Fin T.letters) (r : TagRefs) (b c : J₀)
    (j : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    ∃ s : ℂ, bitBlk C.sp (Ψk t (Fin.natAdd T.signature.coupons x, r) b c) j i =
      s • atomBtC ρ rS C roleOf hcoup offK εC uEt t (Fin.natAdd T.signature.coupons x, r) b c
        (hubSec C sec (atomHub ρ roleOf hcoup) (Fin.natAdd T.signature.coupons x, r) b c j i) := by
  have hXT : ∀ t a b c, ∀ rl ∈ atomRels ρ roleOf (fun a' => uEt t a' b c) a,
      KHolds C (fun x t => sec x t + secA x t) rS (readerMaskFam Ψk t a b c) rl := by
    intro t a b c rl hrl
    obtain ⟨a₁, rs⟩ := a
    induction a₁ using Fin.addCases with
    | left k =>
      rw [readerMaskFam_coupon]
      exact kHolds_zeroMat (C := C) (sec := fun x t => sec x t + secA x t) (rS := rS) rl
    | right y =>
      rw [readerMaskFam_reader]
      simp only [atomRels, Fin.addCases_right] at hrl
      exact hXTr t y rs b c rl hrl
  have hparL : ∀ t a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
      bitBlk C.sp (readerMaskFam Ψk t a b c) j i y.1 y.2 ≠ 0 →
        bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = offK a.1 b c := by
    intro t a b c j i y hne
    obtain ⟨a₁, rs⟩ := a
    induction a₁ using Fin.addCases with
    | left k =>
      rw [readerMaskFam_coupon, bitBlk_zero_mat] at hne
      exact absurd rfl hne
    | right y' =>
      rw [readerMaskFam_reader] at hne
      exact hparR t y' rs b c j i y hne
  have hεC : ∀ t (a : RefAtom (withReaders T.signature)) b c j i,
      bitBlk C.sp (readerMaskFam Ψk t a b c) j i ≠ 0 →
        εOf t a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c := by
    intro t a b c j i hne
    obtain ⟨a₁, rs⟩ := a
    induction a₁ using Fin.addCases with
    | left k =>
      rw [readerMaskFam_coupon, bitBlk_zero_mat] at hne
      exact absurd rfl hne
    | right y' =>
      rw [readerMaskFam_reader] at hne
      exact hεCr t y' rs b c j i hne
  have h := bitBlocks_atomsC ρ rS C hμ hA hXo hL roleOf hcoup sec hsec0 offK εC εOf (readerMaskFam Ψk) uEt secA
    hsecA hXT hparL hεC t (Fin.natAdd T.signature.coupons x, r) b c j i
  rw [readerMaskFam_reader] at h
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
