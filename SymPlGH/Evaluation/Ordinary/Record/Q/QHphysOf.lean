module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCarrierFlags

/-!
# The tables of the atoms from the tables of the roles and of the readers

See Lemma 17.27.

The table of every atom whose readers are on the sort letters at a law path is its strand matrix at the twist, zero
at the twist one when the atom has no carrier (the hypothesis `hphys`), when this holds at the coupons of the roles
(at the twist zero when the role has no carrier, `hcoupon`), at the readers of the sort letters (at the twist zero when
the reader has no carrier, `hreader`), and the tables of the atoms without a carrier vanish at the twist one
(`hone`): `hphys_of_parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Parts

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W) {J₀ : Type} {kt d : ℕ}
  {X Y : RefAtom (withReaders T.signature) → Type} {K : Type} [Zero K]
  (M : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) → Fin 2 →
      Matrix (X a) (Y a) K)
  (V : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Fin 2 → Matrix (X a) (Y a) K)
  (law : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Path J₀ ((withReaders T.signature).input a.1) → Path J₀ ((withReaders T.signature).output a.1) → Prop)

/-- **The tables of the atoms whose readers are on the sort letters from those of the roles and of the readers**
(the hypothesis `hphys`). -/
theorem hphys_of_parts (hcoup : ∀ c, ρ.coupon (roleOf c) = c) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hcoupon : ∀ t (k : CompiledRole N W) (refs : TagRefs) p q (τ : Fin 2), (carrierPos k = none → τ = 0) →
      law t (Fin.castAdd T.letters (ρ.coupon k), refs) p q →
        M t (Fin.castAdd T.letters (ρ.coupon k), refs) p q τ = V t (Fin.castAdd T.letters (ρ.coupon k), refs) p τ)
    (hreader : ∀ t (x : Fin T.letters) (refs : TagRefs) p q (τ : Fin 2), IsSortT ρ x →
      (readerFlag ρ x = none → τ = 0) → law t (Fin.natAdd T.signature.coupons x, refs) p q →
        M t (Fin.natAdd T.signature.coupons x, refs) p q τ = V t (Fin.natAdd T.signature.coupons x, refs) p τ)
    (hone : ∀ t a p q, xFlagC ρ roleOf a.1 = none → law t a p q → M t a p q 1 = 0)
    (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (τ : Fin 2) (hs : ∀ x, a.1 = Fin.natAdd T.signature.coupons x → IsSortT ρ x) (hl : law t a p q) :
    M t a p q τ = if xFlagC ρ roleOf a.1 = none ∧ τ = 1 then 0 else V t a p τ := by
  split_ifs with hf
  · rw [hf.2]
    exact hone t a p q hf.1 hl
  · have hτ : xFlagC ρ roleOf a.1 = none → τ = 0 := fun hn => by
      have h1 : τ ≠ 1 := fun h1 => hf ⟨hn, h1⟩
      fin_cases τ
      · rfl
      · exact absurd rfl h1
    obtain ⟨c, refs⟩ := a
    induction c using Fin.addCases with
    | left c' =>
      obtain ⟨k, rfl⟩ : ∃ k, ρ.coupon k = c' := ⟨roleOf c', hcoup c'⟩
      refine hcoupon t k refs p q τ (fun hk => hτ ?_) hl
      simp only [xFlagC, couponsWithReaders, Fin.addCases_left, hinj, hk]
    | right x =>
      refine hreader t x refs p q τ (hs x rfl) (fun hn => hτ ?_) hl
      simp only [xFlagC, couponsWithReaders, Fin.addCases_right, hn]

end Parts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
