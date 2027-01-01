module

public import SymPlGH.Even.Direct.RowLabelledMapSig

/-!
# The labelled root of the walk of the datum with mirrors

Lemma 14.36 (the labellings at the root of the walk), Lemma 14.36 (the record of the text read on the
tuples of the record through the cast of their coordinates), read in the labelled frame of Section 13.

A family of labellings whose legs commute with the operation keeps this along a map of the tuples commuting with the
operation coordinatewise, on a domain mapped into the domain (`commutingLegs_comap`), so a labelled node read through
such a map is labelled (`nodeLabelled_comap`). Read through the cast of the tuples of the record and carried along the
embedding of the datum into the datum with mirrors (`nodeLabelled_mapSig`), the labelled root of the walk of the text
is the labelled root of the walk of the datum with mirrors (`nodeLabelled_comap_mapSig`): the premise `h₀` of
`coreReached_labelled` at the root of the walk of the cores with mirrors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Comap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {q d : ℕ} {CL : RecordCodeLegs R laws q}
  {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {op : Fin q → Fin q → Fin q → Fin q} {X : CompressedExpansion S} {ws : WordProgram} {wp : CExpr S → List ℕ}
  {Asel : SelAlg R} {N N' : ℕ} {O : (Fin N → Fin q) → ℕ → Asel.Sel} {D : (Fin N → Fin q) → Prop}
  {D' : (Fin N' → Fin q) → Prop} (φ : (Fin N' → Fin q) → Fin N → Fin q)
  (hφ : ∀ a b c, φ (combineTuple op a b c) = combineTuple op (φ a) (φ b) (φ c)) (hD : ∀ a, D' a → D (φ a))

include hφ hD in
/-- **Commuting legs are kept along a map of the tuples commuting with the operation**, on a domain mapped into the
domain. -/
theorem commutingLegs_comap (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e)
    (h : T.CommutingLegs CL code hrL mat A op ρ e D lab) :
    T.CommutingLegs CL code hrL mat A op ρ e D' (fun a => lab (φ a)) := by
  intro j hj hfree
  obtain ⟨B, hBc, hB⟩ := h j hj hfree
  refine ⟨fun a => B (φ a), fun a₁ a₂ a₃ h₁ h₂ h₃ => ?_, fun a ha => hB (φ a) (hD a ha)⟩
  show B (φ (combineTuple op a₁ a₂ a₃)) = _
  rw [hφ]
  exact hBc _ _ _ (hD a₁ h₁) (hD a₂ h₂) (hD a₃ h₃)

include hφ hD in
/-- **A labelled node read through a map of the tuples commuting with the operation is labelled**, on a domain mapped
into the domain, with the oracle and the codes read through the map. -/
theorem nodeLabelled_comap {ρ : H} {c : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off : ℕ}
    (h : NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D
      (fun ρ _ _ e ℓ => T.CommutingLegs CL code hrL mat A op ρ e D ℓ) ρ c y off) :
    NodeLabelled laws T mat A act code hr hrL X ws wp Asel (fun a => O (φ a)) D'
      (fun ρ _ _ e ℓ => T.CommutingLegs CL code hrL mat A op ρ e D' ℓ) ρ c (fun a => y (φ a)) off := by
  obtain ⟨E, ps, hE, ℓ, hl, hP⟩ := h
  exact ⟨E, ps, hE, fun a => ℓ (φ a), fun a ha => hl (φ a) (hD a ha),
    commutingLegs_comap φ hφ hD ρ E.2.2 ℓ hP⟩

end Comap

section Mirror

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {S S' : CouponSignature n}
  (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}
  (hmat : ∀ k, HEq (mat' (f k)) (mat k)) {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {q d : ℕ} {CL : RecordCodeLegs R laws q} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {hrL : ∀ a, readers a ≤ d} {op : Fin q → Fin q → Fin q → Fin q} {X : CompressedExpansion S} {ws : WordProgram}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {Asel Asel' : SelAlg R} {N N' : ℕ}
  {O : (Fin N → Fin q) → ℕ → Asel.Sel} {O' : (Fin N' → Fin q) → ℕ → Asel'.Sel} {D : (Fin N → Fin q) → Prop}
  {D' : (Fin N' → Fin q) → Prop} (φ : (Fin N' → Fin q) → Fin N → Fin q)
  (hφ : ∀ a b c, φ (combineTuple op a b c) = combineTuple op (φ a) (φ b) (φ c)) (hD : ∀ a, D' a → D (φ a))

end Mirror

end SymPlGH.Record.Direct
