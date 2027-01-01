module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLabelData
public import SymPlGH.Evaluation.Ordinary.Record.Q.QTabXd

/-!
# The bit fields of the data of an exterior label at the cells of the bit tables

Lemma 17.27 (**Q**).

At the cells of the bit tables (the phase tables of the coupons at the bits of their configuration and the zero phase
tables of the cups of the letters), the offset cells and the pin cells, an expression over atoms carrying good codes has
the data of an exterior label (`qLabelDataAt`): the sector law from the sectors of the matrix parts at the offsets of
the coupons (`secLaw_qM₀C`), the pin law from their fixed twists (`pinLaw_qM₀C`), the local forms of the bit parts
(`qLocalForm_qBtC`) and the data of the closed paths with its open paths (`qXdCodes`, `qXdCodes_open`); the ribbon form
and the homogeneity of the coded atoms remain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

section Offsets

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (nb : Fin Tb.letters → ℕ) (isX : Fin Tb.letters → Prop) [DecidablePred isX]
  (δK : ∀ k : Fin (withReaders Tb.signature).coupons, Fin 2 × Fin 2 →
    Fin ((withReaders Tb.signature).output k).length ⊕ Fin ((withReaders Tb.signature).input k).length → Fin 2)
  (uC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin Tb.letters → ℕ → Fin 2) {kt : ℕ}

end Offsets

section Data

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ}

variable {dQ : Fin Tb.letters → ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) L.K)

variable {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) L.K)
  (Bs : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output a.1)) (WordIdx μ ((withReaders Tb.signature).input a.1)) L.K)
  (hBf : ∀ t a p q, Bf t a p q = ∑ τ, krW spS (M₀s t a p q τ) (Bs t a p q τ))
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) L.K)
  (cBs : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (hcupS : ∀ x l m, cupQ x l m = ∑ τ, krW spS (cM₀ x l m τ) (cBs x l m τ))
  (σ : L.K →+* L.K)

  {m R nJ : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m) [NeZero sdT] (par : Fin sdT → ZMod 2)
  (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (nb : Fin Tb.letters → ℕ)
  (atomQ : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) →
    List (RefEntryL m R ((withReaders Tb.signature).coupons + Tb.letters) (1 + 2 * N) × Bool))
  (tq : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → QLocal)
  (offF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (Option (Fin 2)))
  (pinF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Option (Fin 2))
  (χF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (ZMod 2)) (ι : L.K)

variable (rS : Fin Tb.letters → Bool) [DecidablePred (QIsX ρ)] (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (offK : Fin (withReaders Tb.signature).coupons → J₀ → J₀ → Fin 2)
  (uC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δK : ∀ k : Fin (withReaders Tb.signature).coupons, Fin 2 × Fin 2 →
    Fin ((withReaders Tb.signature).output k).length ⊕ Fin ((withReaders Tb.signature).input k).length → Fin 2)
  (δcup : Fin Tb.letters → ℕ → Fin 2)
  (acc : ∀ k : Fin (withReaders Tb.signature).coupons, Config D → Path J₀ ((withReaders Tb.signature).input k) → Prop)
  (rdS : ∀ x, Fin (strandDim (d := sdT) sc x) → Fin 2)

set_option hygiene false in
local notation "FwdC" => atomCell ρ rS roleOf hcoup offK nb uC

set_option hygiene false in
local notation "PinC" => fun (k : Fin (withReaders Tb.signature).coupons) (τ : Config D) (l d : J₀) =>
  atomPin roleOf (fun _ => uC k τ l d) (k, qNoRefs)

end Data

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
