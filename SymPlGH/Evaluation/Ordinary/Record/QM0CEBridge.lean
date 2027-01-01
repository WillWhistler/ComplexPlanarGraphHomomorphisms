module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local matrix parts of the indexed codes at the plain codes

Section 17 (Clifford summands: the sector `ε` of the tag of a coordinate of `A` at its labels), Lemma 17.27.

When the matrix parts of the indexed forgotten atoms do not depend on the index (`hM`), the local matrix part of an
indexed coded coupon is the local matrix part of the plain coded coupon (`qLocGenE_coupon`, `qM₀CE_coupon`), for any
cups. The local matrix part of the cup of a letter at the sector `g` is the local matrix part of the plain cup with the
cups at the sector `g` (`qLocGenE_cup`, `qM₀CE_cup`), for any blocks of the atoms. Both hold at the unreflected and
the reflected codes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

section Bridge

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [CommRing K] {kt : ℕ}
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]

/-- **The local matrix of an indexed coded coupon is that of the plain coded coupon** when the blocks of the indexed
atoms do not depend on the index (`hF`), for any cups. -/
theorem qLocGenE_coupon {dd : Fin Tb.letters → ℕ}
    (Fc : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
      Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output pa.1.1))
        (WordIdx dd ((withReaders Tb.signature).input pa.1.1)) K)
    (F : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output a.1)) (WordIdx dd ((withReaders Tb.signature).input a.1)) K)
    (hF : ∀ t pa p q, Fc t pa p q = F t pa.1 p q)
    (Fu : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
      Matrix (WordIdx dd [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dd ([] : List (Fin Tb.letters))) K)
    (Fu' : ∀ x : CompiledLetter N, J₀ → J₀ →
      Matrix (WordIdx dd [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dd ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (k : Fin (withReaders Tb.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (s : qIdxE E rs (Fin.castAdd Tb.letters k)) :
    qLocGenE ρ roleOf tagTr lineR Fc Fu a b x (Fin.castAdd Tb.letters k) rs s =
      qLocGen ρ roleOf tagTr lineR F Fu' a b x (Fin.castAdd Tb.letters k) rs := by
  simp only [qLocGenE, qLocGen, Fin.addCases_left]
  congr 2
  funext q
  exact hF _ _ _ q

/-- **The local matrix of the cup of a letter at the sector of its index is that of the plain cup with the cups at
that sector**, for any blocks of the atoms. -/
theorem qLocGenE_cup {dd : Fin Tb.letters → ℕ}
    (Fc : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
      Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output pa.1.1))
        (WordIdx dd ((withReaders Tb.signature).input pa.1.1)) K)
    (F : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
      Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dd ((withReaders Tb.signature).output a.1)) (WordIdx dd ((withReaders Tb.signature).input a.1)) K)
    (Fu : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
      Matrix (WordIdx dd [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dd ([] : List (Fin Tb.letters))) K)
    (a b : Fin kt → Fin D) (x : J₀) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N))
    (s : qIdxE E rs (Fin.natAdd (withReaders Tb.signature).coupons a')) :
    qLocGenE ρ roleOf tagTr lineR Fc Fu a b x (Fin.natAdd _ a') rs s =
      qLocGen ρ roleOf tagTr lineR F (fun y l m => Fu y l m (cast (qIdxE_cup E rs a') s)) a b x
        (Fin.natAdd _ a') rs := by
  simp only [qLocGenE, qLocGen, Fin.addCases_right]

variable {sdT : ℕ} (sc : Fin Tb.letters → ℕ) (σ : K →+* K)
  (M₀E : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output pa.1.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input pa.1.1)) K)
  (cM₀E : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) K)
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)

/-- **The local matrix part of an indexed coded coupon is that of the plain coded coupon** (`qM₀C`), at either
reflection, when the matrix parts of the indexed atoms do not depend on the index (`hM`), for any cups `cM₀E`, `cM₀`. -/
theorem qM₀CE_coupon (hM : ∀ t pa p q τ, M₀E t pa p q τ = M₀s t pa.1 p q τ) (a b : Fin kt → Fin D) (x : J₀)
    (β : Bool) (k : Fin (withReaders Tb.signature).coupons) (rs : TagRefsL (1 + 2 * N))
    (s : qCodeIdx E (β, Fin.castAdd Tb.letters k, rs)) (τ : Fin 2) :
    qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨(β, Fin.castAdd Tb.letters k, rs), s⟩ τ =
      qM₀C ρ roleOf tagTr lineR sc M₀s cM₀ σ a b x (β, Fin.castAdd Tb.letters k, rs) τ := by
  cases β
  · exact qLocGenE_coupon ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun t a p q => M₀s t a p q τ)
      (fun t pa p q => hM t pa p q τ) (fun y l m g => cM₀E y l m g τ) (fun y l m => cM₀ y l m τ) a b x k rs s
  · exact congrArg (fun X => Xᵀ.map σ)
      (qLocGenE_coupon ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun t a p q => M₀s t a p q τ)
        (fun t pa p q => hM t pa p q τ) (fun y l m g => cM₀E y l m g τ) (fun y l m => cM₀ y l m τ) a b x k rs s)

/-- **The local matrix part of the indexed cup of a letter is that of the plain cup with the cups at the sector of
its index** (`qM₀C` at `cM₀E · · · g`), at either reflection, for any matrix parts `M₀E`, `M₀s` of the atoms. -/
theorem qM₀CE_cup (a b : Fin kt → Fin D) (x : J₀) (β : Bool) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N))
    (s : qCodeIdx E (β, Fin.natAdd (withReaders Tb.signature).coupons a', rs)) (τ : Fin 2) :
    qM₀CE ρ roleOf tagTr lineR σ sc M₀E cM₀E a b x ⟨(β, Fin.natAdd _ a', rs), s⟩ τ =
      qM₀C ρ roleOf tagTr lineR sc M₀s (fun y l m τ' => cM₀E y l m (cast (qIdxE_cup E rs a') s) τ') σ a b x
        (β, Fin.natAdd _ a', rs) τ := by
  cases β
  · exact qLocGenE_cup ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun t a p q => M₀s t a p q τ)
      (fun y l m g => cM₀E y l m g τ) a b x a' rs s
  · exact congrArg (fun X => Xᵀ.map σ)
      (qLocGenE_cup ρ roleOf tagTr lineR (fun t pa p q => M₀E t pa p q τ) (fun t a p q => M₀s t a p q τ)
        (fun y l m g => cM₀E y l m g τ) a b x a' rs s)

end Bridge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
