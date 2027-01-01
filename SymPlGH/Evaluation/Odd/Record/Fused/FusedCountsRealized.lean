module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCounts
public import SymPlGH.Evaluation.Odd.Record.BalancedReaderCounts

/-!
# The dimension counts of the readers of the fused letters from realized multiplicities (Lemma 15.17)

Lemma 15.17 (the reader `Θ` onto `S_i^v ⊗_(L_i) φ S_j`), Lemma 15.17 (the multiplicities of
the selected pieces), Lemma 15.17 (the module traces are standard).

A cut trace `T` of a reader in the field of a record, together with the trace `T'` of `L_P L_z` there, is **realized**
(`LeftCutRealization`, `RightCutRealization`) when an injective embedding of the field into `ℂ` carries `T` to the cut
trace of a balancing projection `Θ = ∑_k r(x_k) ⊗ l(y_k)` over a coefficient algebra with the multiplicities of
Lemma 15.17, and `T'` to the corresponding trace of the left regular action. Then `T = d_B T'`
(`LeftCutRealization.eq`, `RightCutRealization.eq`, by `trace_reader_left`, `trace_reader_right`), and realizations of
every left and right cut of every reader of a fused datum give `FusedSlotCountsAt` (`fusedSlotCountsAt_of_realized`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Realized

variable {K : Type} [Field K]

/-- **A realized left cut trace** (Lemma 15.17): `T` and `T'` are carried by an injective embedding to the
left cut trace `tr (l(z) Θ)` of the balancing projection over the coefficient algebra and to `tr (L_P L_z)`, with the
multiplicities of the two rows of the piece. -/
structure LeftCutRealization (dB : ℕ) (T T' : K) where
  emb : K →+* ℂ
  inj : Function.Injective emb
  α : Type
  ℓ : Type
  ℓ' : Type
  κ : Type
  X : Type
  Y : Type
  Λ : Type
  [fα : Fintype α] [dα : DecidableEq α] [fℓ : Fintype ℓ] [dℓ : DecidableEq ℓ] [fℓ' : Fintype ℓ'] [fκ : Fintype κ]
  [fX : Fintype X] [dX : DecidableEq X] [fY : Fintype Y] [dY : DecidableEq Y] [fΛ : Fintype Λ] [dΛ : DecidableEq Λ]
  RX : κ → Matrix X X ℂ
  LY : κ → Matrix Y Y ℂ
  e : α → Matrix X X ℂ
  E : α → Matrix Λ Λ ℂ
  d : α → ℂ
  hE : ∀ a b, E a * E b = if a = b then E a else 0
  htr : ∀ a, (E a).trace = d a * d a
  t : κ → ℓ → ℂ
  t' : κ → ℓ → ℂ
  hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0
  Mi : Matrix ℓ α ℂ
  Mj : Matrix ℓ' α ℂ
  U : Matrix ℓ ℓ' ℂ
  di : ℓ → ℂ
  dj : ℓ' → ℂ
  p : α → ℂ
  ρ : ℂ
  hρ : ρ ≠ 0
  hj : Mj *ᵥ d = ((dB : ℂ) / ρ) • dj
  hU : U *ᵥ dj = di
  hi : Miᵀ *ᵥ di = ρ • (p * d)
  hX : ∀ a k, (e a * RX k).trace = d a * ∑ β, Mi β a * t k β
  hY : ∀ k, (LY k).trace = ∑ β, ((U * Mj) *ᵥ d) β * t' k β
  c : α → ℂ
  hT : emb T = ((∑ a, c a • (e a ⊗ₖ (1 : Matrix Y Y ℂ))) * ∑ k, RX k ⊗ₖ LY k).trace
  hT' : emb T' = ((∑ a, p a • E a) * ∑ a, c a • E a).trace

attribute [instance] LeftCutRealization.fα LeftCutRealization.dα LeftCutRealization.fℓ LeftCutRealization.dℓ
  LeftCutRealization.fℓ' LeftCutRealization.fκ LeftCutRealization.fX LeftCutRealization.dX LeftCutRealization.fY
  LeftCutRealization.dY LeftCutRealization.fΛ LeftCutRealization.dΛ

/-- **A realized left cut trace is `d_B` times the trace of `L_P L_z`.** -/
theorem LeftCutRealization.eq {dB : ℕ} {T T' : K} (D : LeftCutRealization dB T T') : T = (dB : K) * T' := by
  apply D.inj
  rw [map_mul, map_natCast, D.hT, D.hT']
  exact trace_reader_left D.RX D.LY D.e D.E D.d D.hE D.htr D.t D.t' D.hsep D.Mi D.Mj D.U D.di D.dj D.p D.hρ D.hj
    D.hU D.hi D.hX D.hY D.c

/-- **A realized right cut trace** (Lemma 15.17): the right cut `tr (Θ r(z))` of the balancing projection
and `tr (L_Q L_z)`. -/
structure RightCutRealization (dB : ℕ) (T T' : K) where
  emb : K →+* ℂ
  inj : Function.Injective emb
  α : Type
  ℓ : Type
  ℓ' : Type
  κ : Type
  X : Type
  Y : Type
  Λ : Type
  [fα : Fintype α] [dα : DecidableEq α] [fℓ : Fintype ℓ] [dℓ : DecidableEq ℓ] [fℓ' : Fintype ℓ'] [fκ : Fintype κ]
  [fX : Fintype X] [dX : DecidableEq X] [fY : Fintype Y] [dY : DecidableEq Y] [fΛ : Fintype Λ] [dΛ : DecidableEq Λ]
  RX : κ → Matrix X X ℂ
  LY : κ → Matrix Y Y ℂ
  e : α → Matrix Y Y ℂ
  E : α → Matrix Λ Λ ℂ
  d : α → ℂ
  hE : ∀ a b, E a * E b = if a = b then E a else 0
  htr : ∀ a, (E a).trace = d a * d a
  t : κ → ℓ → ℂ
  t' : κ → ℓ → ℂ
  hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0
  Mi : Matrix ℓ α ℂ
  Mj : Matrix ℓ' α ℂ
  U : Matrix ℓ ℓ' ℂ
  di : ℓ → ℂ
  dj : ℓ' → ℂ
  q : α → ℂ
  ρ : ℂ
  hρ : ρ ≠ 0
  hi : Mi *ᵥ d = ((dB : ℂ) / ρ) • di
  hU : Uᵀ *ᵥ di = dj
  hj : Mjᵀ *ᵥ dj = ρ • (q * d)
  hX : ∀ k, (RX k).trace = ∑ β, (Mi *ᵥ d) β * t k β
  hY : ∀ a k, (LY k * e a).trace = d a * ∑ β, (U * Mj) β a * t' k β
  c : α → ℂ
  hT : emb T = ((∑ k, RX k ⊗ₖ LY k) * ∑ a, c a • ((1 : Matrix X X ℂ) ⊗ₖ e a)).trace
  hT' : emb T' = ((∑ a, q a • E a) * ∑ a, c a • E a).trace

attribute [instance] RightCutRealization.fα RightCutRealization.dα RightCutRealization.fℓ RightCutRealization.dℓ
  RightCutRealization.fℓ' RightCutRealization.fκ RightCutRealization.fX RightCutRealization.dX RightCutRealization.fY
  RightCutRealization.dY RightCutRealization.fΛ RightCutRealization.dΛ

/-- **A realized right cut trace is `d_B` times the trace of `L_Q L_z`.** -/
theorem RightCutRealization.eq {dB : ℕ} {T T' : K} (D : RightCutRealization dB T T') : T = (dB : K) * T' := by
  apply D.inj
  rw [map_mul, map_natCast, D.hT, D.hT']
  exact trace_reader_right D.RX D.LY D.e D.E D.d D.hE D.htr D.t D.t' D.hsep D.Mi D.Mj D.U D.di D.dj D.q D.hρ D.hi
    D.hU D.hj D.hX D.hY D.c

end Realized

section Fused

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Even.Record (pointReaders)
open RecordDatum

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The dimension counts of the readers of the fused letters at a datum from realized cut traces**
(Lemma 15.17): if every reader slot of the fused datum of the readers `E` has central idempotents
`P`, `Q` whose left and
right cut traces at every central `z` are realized, then `FusedSlotCountsAt d_B X E`. -/
theorem fusedSlotCountsAt_of_realized (dB : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)
    (h : ∀ (a : Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.letters)
      (i : Fin ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.readerCount a)),
      let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
      (∃ Pa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Pa ∧ ∀ z, I.datum.IsCentral z →
        Nonempty (LeftCutRealization dB
          (Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (ocut I.datum z (oreader I.laws a i))))
          (Matrix.trace (I.datum.leftMul Pa * I.datum.leftMul z)))) ∧
      (∃ Qa : I.datum.Reg → I.L.K, I.datum.IsCentralIdem Qa ∧ ∀ z, I.datum.IsCentral z →
        Nonempty (RightCutRealization dB
          (Matrix.trace (atUnit (I.datum.regAlgebra I.laws) (rcut I.laws z (oreader I.laws a i))))
          (Matrix.trace (I.datum.leftMul Qa * I.datum.leftMul z))))) :
    FusedSlotCountsAt dB X E := by
  intro a i
  obtain ⟨⟨Pa, hPa, hL⟩, ⟨Qa, hQa, hR⟩⟩ := h a i
  exact ⟨⟨Pa, hPa, fun z hz => (hL z hz).some.eq⟩, ⟨Qa, hQa, fun z hz => (hR z hz).some.eq⟩⟩

end Fused

end SymPlGH.Evaluation.Odd.Record
