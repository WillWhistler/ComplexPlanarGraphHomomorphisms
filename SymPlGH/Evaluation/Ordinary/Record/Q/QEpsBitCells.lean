module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCells

/-!
# The cells of the bit tables over codes with sectors

Lemmas 17.27 and 17.26 (the sectors of the legs of `A` are fixed with the tags and labels before the
bits are summed).

A code with sectors is a code together with a sector for every leg of `A` of its output and its input word (`SecA`).
The cell of the bit tables at a code with sectors (`bitCellε`) is the forward cell at the sectors, reflected for a
reflected code; the reflection exchanges the words, so the forward cell reads the sectors of the reflected code with
the two halves exchanged (`epsSwap`). With the laws of the cells of the coupons and of the cups at every sector, every
code with sectors has the laws of `QTabLaw` (`qTabLaw_bitCellε`), and an expression over codes with sectors carries
the data of its closed paths (`qXdCodesε`); the offsets and the pins of an occurrence are those of its code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

/-- **The sectors of the legs as a sequence**, zero past the last leg. -/
def epsRaw {n : ℕ} (ε : Fin n → Fin 2) (m : ℕ) : Fin 2 := if h : m < n then ε ⟨m, h⟩ else 0

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)] (nb : Fin T.letters → ℕ)

/-- **The sectors of the legs of `A` of a code**: one bit for every leg of `A` of its output and its input word. -/
abbrev SecA (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : Type :=
  SecW ρ (qOutQ ρ o) (qInpQ ρ o)

/-- **The codes with sectors.** -/
abbrev QCodeε := Σ o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N), SecA ρ o

variable [NeZero T.letters] {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (fwd : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → (ℕ → Fin 2) → QLocal)
  (acc : ∀ k : Fin (withReaders T.signature).coupons, Config D → Path J₀ ((withReaders T.signature).input k) → Prop)
  (cupT : Fin T.letters → (ℕ → Fin 2) → QLocal)

variable (δK : ∀ k : Fin (withReaders T.signature).coupons, Fin 2 × Fin 2 →
    Fin ((withReaders T.signature).output k).length ⊕ Fin ((withReaders T.signature).input k).length → Fin 2)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin T.letters → ℕ → Fin 2)
  (pinC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Option (Fin 2))
  (Pk : Fin (withReaders T.signature).coupons → Prop)

variable (μ : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  {A : Type} {inp out : A → List (Fin T.letters)} (e : PExpr A inp out [] [])
  (ocOf : A → QCodeε ρ)
  (hwo : ∀ a, out a = qOutQ ρ (ocOf a).1) (hwi : ∀ a, inp a = qInpQ ρ (ocOf a).1)
  (offL : A → List (Option (Fin 2))) (pinL : A → Option (Fin 2)) (x : J₀) (z : List (Fin D) × List (Fin D))
  (hoffL : ∀ a, offL a = qCellAt (tagSteps tagTr) (codeTrOf lineR) (offCell ρ tagTr lineR nb (QIsX ρ) δK uC δcup) x z
    (ocOf a).1)
  (hpinL : ∀ a, pinL a = qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x z (ocOf a).1)

section Split

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hE : nb (ρ.letter .even) = 1) (hO : ∀ o, nb (ρ.letter (.odd o)) = 1)
  (hLn : ∀ r b, nb (ρ.letter (.line r b)) = 0)

include hE hO hLn in
/-- **The laws of the phase tables of the coupons at the sectors of their legs**, pinned at the atoms fixing the
twist. -/
theorem hfwd_atomCellε (hnb : ∀ x, nb x = 0 ∨ nb x = 1)
    (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
    (k : Fin (withReaders T.signature).coupons) (τ : Config D) (l d : J₀) (r : ℕ → Fin 2) :
    QTabLaw nb (qXi ρ rS) ((withReaders T.signature).output k) ((withReaders T.signature).input k)
      (xMarks ρ nb ((withReaders T.signature).output k) ++ xMarks ρ nb ((withReaders T.signature).input k))
      (atomCellε ρ rS nb roleOf hcoup offK uC k τ l d r)
      (atomPin roleOf (fun _ => (0, 0)) (k, qNoRefs) ≠ none) :=
  qTabLaw_atomCellε ρ rS nb hE hO hLn roleOf hcoup offK uC hnb k τ l d r _ fun hp =>
    (atomPin_none_iff roleOf _ _ k _ _).1 (not_not.mp hp)

end Split

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
