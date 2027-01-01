module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhaseRoles

/-!
# The matrix parts at the twist one of the atoms without a carrier

See Lemma 17.27.

An atom whose role has no carrier, or a reader of a letter other than a typed `X`, has no letter `X` in its words
(`noX_of_xFlagC_none`). The sectors vanish off the letters `X`, so the twist of each of its pairs of matrix parts, the
sector at its hub, is zero (`hubSec_eq_zero`); its matrix part at the twist one is zero, and so is its table there
(`qM₀TableK_qSplitAtomsL_one`). An atom with a carrier has exactly one flagged entry (`flag_count_of_some`), so a kind
of a coupon or reader with a number of flagged entries other than one has no carrier (`xFlagC_none_of_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp Strand
open Matrix

/-! ## Tables of vanishing matrix parts -/

section Tables

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {Kc : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {sd : ℕ} {s : Fin n → ℕ} (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  {K : Type} [Field K] (κ : K →+* ℂ)

/-- **The table of a vanishing matrix part is zero.** -/
theorem qM₀TableK_eq_zero (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2)
    (h0 : ∀ j i, S.M₀ k (p 0) (p (Fin.last _)) τ j i = 0) : qM₀TableK W₀ κ S k p q τ = 0 := by
  have hb : S.blk₀ k p q τ = 0 := by
    ext j i
    simp [QSplitK.blk₀, h0]
  ext y x
  unfold qM₀TableK qConjBlkK
  rw [hb, Matrix.mul_zero, Matrix.zero_mul, Matrix.map_apply, Matrix.zero_apply, Matrix.zero_apply,
    ← map_zero κ, liftK_map]

end Tables

/-! ## Atoms without a carrier -/

section NoCarrier

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)

/-- Compiled letters that are not odd are not odd letters of the record. -/
theorem not_qIsX_letter (y : CompiledLetter N) (hy : ∀ o, y ≠ .odd o) : ¬ QIsX ρ (ρ.letter y) := by
  rintro ⟨o, h⟩
  exact hy o (ρ.letter_injective h)

/-- **An atom without a carrier has no letter `X` in its words.** -/
theorem noX_of_xFlagC_none (hcoup : ∀ c, ρ.coupon (roleOf c) = c) (c : Fin (withReaders T.signature).coupons)
    (hc : xFlagC ρ roleOf c = none) (x : Fin T.letters)
    (hx : x ∈ (withReaders T.signature).output c ∨ x ∈ (withReaders T.signature).input c) : ¬ QIsX ρ x := by
  induction c using Fin.addCases with
  | left c' =>
    simp only [xFlagC, couponsWithReaders, Fin.addCases_left] at hc
    rw [withReaders_output_coupon, withReaders_input_coupon, ← hcoup c', ρ.output_eq, ρ.input_eq,
      List.mem_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hx
    · refine not_qIsX_letter ρ y fun o ho => ?_
      subst ho
      generalize roleOf c' = k at hc hy
      cases k <;> simp_all [carrierPos, CompiledRole.output, CompiledLetter.ofLine]
    · refine not_qIsX_letter ρ y fun o ho => ?_
      subst ho
      generalize roleOf c' = k at hc hy
      cases k <;> simp_all [carrierPos, CompiledRole.input, CompiledLetter.ofLine]
  | right a =>
    simp only [xFlagC, couponsWithReaders, Fin.addCases_right, readerFlag] at hc
    rw [withReaders_output_reader, withReaders_input_reader, or_self, List.mem_singleton] at hx
    subst hx
    rintro ⟨o, rfl⟩
    cases o <;> simp [letter_odd_true_ne_false ρ] at hc

end NoCarrier

/-! ## The twist of the atoms without a carrier -/

section Twist

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin T.letters → Bool)

/-- **The twist of a pair of matrix parts is zero** when the sectors vanish on the letters of the words of the atom. -/
theorem hubSec_eq_zero {A : Type} {inp out : A → List (Fin T.letters)}
    (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length) (k : A) (a c : J₀)
    (hz : ∀ x, x ∈ out k ∨ x ∈ inp k → ∀ t, sec x t = 0)
    (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) : hubSec C sec hub k a c j i = 0 := by
  unfold hubSec secAt
  rcases hub k with p | p
  · obtain ⟨t, ht⟩ := posSec_lt sec (out k) p p.isLt j
    rw [Sum.elim_inl, ht]
    exact hz _ (Or.inl (List.getElem_mem _)) t
  · obtain ⟨t, ht⟩ := posSec_lt sec (inp k) p p.isLt i
    rw [Sum.elim_inr, ht]
    exact hz _ (Or.inr (List.getElem_mem _)) t

variable (hcoup : ∀ c, ρ.coupon (roleOf c) = c) [DecidablePred (QIsX ρ)]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
      Matrix (WordIdx K.dim ((withReaders T.signature).output a.1))
        (WordIdx K.dim ((withReaders T.signature).input a.1)) ℂ)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)

variable (uL : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (hXL : ∀ a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uL a' b c) a, KHolds C sec rS (Ψk a b c) r)
  (hparL : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

end Twist



end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
