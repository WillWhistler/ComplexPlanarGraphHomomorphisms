module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QOcLabelDataE
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupIdxValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecCodes
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPinCodes

/-!
# The data of an exterior label at the indices read off the codes

See Lemmas 17.27 and 17.26.

At the index of every code read off its configuration and outer labels (`qIdxCode`: the fixed index `eC` of a coded
coupon, the sector `gC` read by the cell of a cup), the local matrix parts of the indexed code are those of the code
with the indexed coupons at `eC` and the cups at the sector read there (`qM₀CE_idx`, with `qCodeSecAt`). So the sector
law and the fixed twists of the indexed codes follow from those of the codes (`secLaw_qM₀C`, `pinLaw_qM₀C`), and the
bit parts have the local forms of the cells reading the cups off the configurations (`qLocalForm_qBtCEC`): an
expression over atoms carrying good codes has the data of an exterior label at the indices read off its codes
(`qLabelDataAtE`).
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

section DataAtE

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  {dQ : Fin Tb.letters → ℕ}
  (BE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output pa.1.1))
      (WordIdx dQ ((withReaders Tb.signature).input pa.1.1)) L.K)
  (cupE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) L.K)
  (σ : L.K →+* L.K)
  {sdT : ℕ} (sc : Fin Tb.letters → ℕ) {μ : Fin Tb.letters → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (strandDim (d := sdT) sc x) × Fin (μ x))
  (M₀E : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output pa.1.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input pa.1.1)) L.K)
  (BsE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output pa.1.1)) (WordIdx μ ((withReaders Tb.signature).input pa.1.1))
      L.K)
  (hBE : ∀ t pa p q, BE t pa p q = ∑ τ, krW spS (M₀E t pa p q τ) (BsE t pa p q τ))
  (cM₀E : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) L.K)
  (cBsE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (hcupE : ∀ x l m g, cupE x l m g = ∑ τ, krW spS (cM₀E x l m g τ) (cBsE x l m g τ))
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

variable (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

/-- **The sector read off a code**: at the cup of a letter the sector read off its configuration and outer labels, zero
at a coded coupon. -/
def qCodeSecAt (z : List (Fin D) × List (Fin D)) (x : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) : Fin 2 :=
  Fin.addCases (motive := fun _ => Fin 2) (fun _ => 0) (fun a' => qCupSecAt tagTr lineR gC z x a' o.2.2) o.2.1

omit [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)] in
/-- The index type of a coupon code at a label. -/
theorem qIdxC_coupon (z : List (Fin D) × List (Fin D)) (x : J₀) (k : Fin (withReaders Tb.signature).coupons)
    (rs : TagRefsL (1 + 2 * N)) :
    cast (qIdxE_coupon E rs k) (qIdxC tagTr lineR eC gC z x (Fin.castAdd Tb.letters k) rs) = eC k rs.1 := by
  unfold qIdxC
  rw [Fin.addCases_left, cast_cast, cast_eq]

omit [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)] in
/-- The index type of a cup code at a label. -/
theorem qIdxC_cup (z : List (Fin D) × List (Fin D)) (x : J₀) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) :
    cast (qIdxE_cup E rs a') (qIdxC tagTr lineR eC gC z x (Fin.natAdd (withReaders Tb.signature).coupons a') rs) =
      qCupSecAt tagTr lineR gC z x a' rs := by
  unfold qIdxC
  rw [Fin.addCases_right, cast_cast, cast_eq]

/-- The matrix part of a coupon code at an index. -/
theorem qM₀CE_idx_coupon (a b : Fin kt → Fin D) (x : J₀) (bb : Bool) (k : Fin (withReaders Tb.signature).coupons)
    (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) (cM₀ : ∀ y : CompiledLetter N, J₀ → J₀ → Fin 2 →
      Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL y), ρ.letter y])
        (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) L.K) :
    qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨(bb, Fin.castAdd Tb.letters k, rs),
        qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (bb, Fin.castAdd Tb.letters k, rs)⟩ τ =
      qM₀C ρ roleOf tagTr lineR sc (fun t a' => M₀E t ⟨a', eC a'.1 a'.2⟩) cM₀ σ a b x
        (bb, Fin.castAdd Tb.letters k, rs) τ := by
  cases bb <;> simp only [qM₀CE, qM₀C, qLocGenE, qLocGen, Fin.addCases_left, qIdxCode] <;>
    rw [qIdxC_coupon tagTr lineR eC gC]

/-- The matrix part of a cup code at an index. -/
theorem qM₀CE_idx_cup (a b : Fin kt → Fin D) (x : J₀) (bb : Bool) (a' : Fin Tb.letters)
    (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨(bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs),
        qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x (bb, Fin.natAdd _ a', rs)⟩ τ =
      qM₀C ρ roleOf tagTr lineR sc (fun t a'' => M₀E t ⟨a'', eC a''.1 a''.2⟩)
        (fun y l m => cM₀E y l m (qCupSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) x a' rs)) σ a b x
        (bb, Fin.natAdd (withReaders Tb.signature).coupons a', rs) τ := by
  cases bb <;> simp only [qM₀CE, qM₀C, qLocGenE, qLocGen, Fin.addCases_right, qIdxCode] <;>
    rw [qIdxC_cup tagTr lineR eC gC]

/-- **The local matrix parts of an indexed code at the index read off the code** are those of the code with the
indexed coupons at `eC` and the cups at the sector read off the code. -/
theorem qM₀CE_idx (a b : Fin kt → Fin D) (x : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) :
    qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨o, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x o⟩ τ =
      qM₀C ρ roleOf tagTr lineR sc (fun t a' => M₀E t ⟨a', eC a'.1 a'.2⟩)
        (fun y l m => cM₀E y l m (qCodeSecAt tagTr lineR gC (List.ofFn a, List.ofFn b) x o)) σ a b x o τ := by
  obtain ⟨bb, i, rs⟩ := o
  induction i using Fin.addCases with
  | left k => exact qM₀CE_idx_coupon ρ roleOf tagTr lineR σ sc M₀E cM₀E eC gC a b x bb k rs τ _
  | right a' =>
    have h := qM₀CE_idx_cup ρ roleOf tagTr lineR σ sc M₀E cM₀E eC gC a b x bb a' rs τ
    simp only [qCodeSecAt, Fin.addCases_right]
    exact h

end DataAtE

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
