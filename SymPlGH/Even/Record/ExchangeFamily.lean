module

public import SymPlGH.Problem.Native.NativeExchangeBraid
public import SymPlGH.Evaluation.Frames.CodeFamily

/-!
# A code family from placed exchanges of supported probes

Section 13 (: the family `D_R`, `Q_L`,
`Q_R` opens).

Each code is a supported probe: a word `w s` of the palette with an isometric chart `J s` of its
atoms, whose COPY and identity are placed. A placed exchange between every ordered pair of codes,
with the opposite exchange the adjoint and every self-exchange fixing the copied diagonal, is a
`CodeFamily`:

* unitarity, the magic blocks and the unit flips are the laws of a placed exchange
  (`NativeProbeExchange.iso`, `coiso`, `block_resolutions`, `units`);
* the braid relation of every ordered triple, repeated codes included, is the five-rail half-braid of
  three placed exchanges at finite raw type (`NativeProbeExchange.probeHalfBraid_of_finiteRays`,
  Section 13).

`exchangeCodeFamily` is the family; `exchangeCodeFamily_cross` reads its crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {σ : Type} [Fintype σ] [DecidableEq σ]

local notation "emb" => P.field.complexEmbedding

/-- **Placed exchanges of a family of supported probes** (for Lemma 14.24): the words, the
isometric charts of the atoms with their placed COPY and identity, and a placed exchange for every
ordered pair, the opposite exchange being the adjoint and each self-exchange fixing `Δ`. -/
structure ExchangeFamily (R : ResiduePalette P) (σ : Type) [Fintype σ] [DecidableEq σ] where
  /-- The atoms of each code. -/
  X : σ → Type
  [fintype : ∀ s, Fintype (X s)]
  [decEq : ∀ s, DecidableEq (X s)]
  [nonempty : ∀ s, Nonempty (X s)]
  /-- The length of the word of each code. -/
  len : σ → ℕ
  /-- The word of each code. -/
  word : (s : σ) → Fin (len s) → Bool
  /-- The chart of the atoms of each code on its word. -/
  chart : (s : σ) → Matrix (Fin (len s) → Fin l ⊕ Fin r) (X s) ℂ
  isometry : ∀ s, (chart s)ᴴ * chart s = 1
  /-- The placed COPY of each code. -/
  copy : ∀ s, coordinateCopy (C := X s) ∈ R.currentCodeMapBank (word s) (Fin.append (word s) (word s))
    0 (Fin.append 0 0) (chart s) (orderedProductChart (chart s) (chart s))
  /-- The placed identity of each code. -/
  wire : ∀ s, (1 : Matrix (X s) (X s) ℂ) ∈ R.currentCodeMapBank (word s) (word s) 0 0 (chart s) (chart s)
  /-- The placed exchange of the code `s` through the code `t`. -/
  exchange : ∀ s t, NativeProbeExchange R emb (word s) (word t) (chart s) (chart t)
  /-- Opposite exchanges are adjoint. -/
  opposite : ∀ s t, (exchange t s).exchange = (exchange s t).exchangeᴴ
  /-- Each self-exchange fixes the copy map. -/
  fixesCopy : ∀ s, (exchange s s).exchange * copyMatrix (X s) = copyMatrix (X s)

attribute [instance] ExchangeFamily.fintype ExchangeFamily.decEq ExchangeFamily.nonempty

namespace ExchangeFamily

variable (E : ExchangeFamily R σ) (M : MarkedMirrorPlacement R)
  (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (M.period - 1)) = star (P.field.complexEmbedding (P.block i j)))
  (left : ∀ i a, P.field.complexEmbedding (P.leftFields.get (M.leftLabel i) a) = star (P.field.complexEmbedding (P.leftFields.get i a)))
  (right : ∀ i a, P.field.complexEmbedding (P.rightFields.get (M.rightLabel i) a) = star (P.field.complexEmbedding (P.rightFields.get i a)))
  (conjK : P.field.K →+* P.field.K) (keep : ∀ t, P.field.complexEmbedding (conjK t) = star (P.field.complexEmbedding t))
  (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite)

/-- The unit flip of a placed exchange: every block fixes or kills the constant vector. -/
theorem unitFlip_of {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a b : ℕ} {p : Fin a → Bool} {q : Fin b → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}
    (G : NativeProbeExchange R emb p q J K) (u v : A) :
    passageBlock G.exchange u v *ᵥ (fun _ : B => (1 : ℂ)) =
      if u = v then (fun _ : B => (1 : ℂ)) else 0 := by
  funext i
  have h := G.units.second i u v
  by_cases e : u = v
  · simp only [e, ↓reduceIte] at h ⊢
    simpa only [Matrix.mulVec, dotProduct, passageBlock, mul_one] using h
  · simp only [e, ↓reduceIte] at h ⊢
    simpa only [Matrix.mulVec, dotProduct, passageBlock, mul_one, Pi.zero_apply] using h

include M edge left right conjK keep finite in
/-- **The code family of the placed exchanges** (for Lemma 14.24). -/
def codeFamily : CodeFamily σ where
  X := E.X
  cross s t := (E.exchange s t).exchange
  unitary s t := ⟨(E.exchange s t).iso, (E.exchange s t).coiso⟩
  magic s t := (E.exchange s t).block_resolutions.1
  unitFlip s t := unitFlip_of (E.exchange s t)
  opposite s t := E.opposite s t
  braid s t u := (E.exchange s t).probeHalfBraid_of_finiteRays (E.exchange s u) (E.exchange t u)
    (E.isometry s) (E.isometry t) (E.isometry u) (E.copy s) (E.copy t) (E.wire s) (E.wire t)
    (E.wire u) M edge left right conjK keep (finite _)
  fixesCopy s := E.fixesCopy s

/-- The crossing of the code family is the exchange. -/
theorem codeFamily_cross (s t : σ) :
    (E.codeFamily M edge left right conjK keep finite).cross s t = (E.exchange s t).exchange := rfl

/-- The type of the code family is the type of the exchanges. -/
theorem codeFamily_X (s : σ) : (E.codeFamily M edge left right conjK keep finite).X s = E.X s := rfl

end ExchangeFamily

end SymPlGH.Even.Record
