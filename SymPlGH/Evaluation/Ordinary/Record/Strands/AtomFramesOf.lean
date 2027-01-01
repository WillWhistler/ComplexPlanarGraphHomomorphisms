module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLawAbsorb
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRelation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Frames of atoms from the configured relation and from adjoints

See Lemma 17.27. Frames of a set of atoms (`AtomRel`) come from the relation (E) with the configured
blocks of a law keeping the end labels, when the configured family is the family of maps with code legs at the
tags and vanishes at common end labels off the law (`AtomRel.ofConfigured`). The fibre block of the adjoint family
at the reversed paths is the adjoint of the fibre block (`fibreBlkΨ_conjTranspose`). Frames with reflections
(`AtomFrames`) come from frames when the frames of the output words are orthonormal, the adjoint of every atom keeps
the span of the frames of its input word, and the conjugation of the coefficients is complex conjugation
(`AtomFrames.ofAdjoint`, through `frameRel_adjoint`). For one reader atom of a sort letter the fibre frames of the
compiled expression (`FibreFrames`) give the relation (E) (`FibreFrames.readerE`), and the readers keep the law
(`readerBlk_fibreLaw`): this gives frames with reflections of the reader atom (`readerAtomFrames`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

section Blocks

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The fibre block of an atom depends only on the family at the atom. -/
theorem fibreBlkΨ_congr_atom
    {Ψ Ψ' : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ} (k : A)
    (h : ∀ a c, Ψ k a c = Ψ' k a c) : fibreBlkΨ Φ σ Ψ k = fibreBlkΨ Φ σ Ψ' k := by
  have h' : Ψ k = Ψ' k := funext fun a => funext fun c => h a c
  funext p q
  unfold fibreBlkΨ
  rw [h']

/-- **The fibre block of the adjoint family at the reversed paths is the adjoint of the fibre block**, at
common end labels. -/
theorem fibreBlkΨ_conjTranspose
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (k : A)
    (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (h0 : q 0 = p 0) (h1 : q (Fin.last _) = p (Fin.last _)) :
    (fibreBlkΨ Φ σ Ψ k p q)ᴴ = fibreBlkΨ Φ σ (inp := out) (out := inp) (fun k a c => (Ψ k a c)ᴴ) k q p := by
  classical
  ext i j
  have key : (kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
      (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ)ᴴ =
      kronAt Φ σ (inp k) (p 0) (p (Fin.last _)) * (Ψ k (p 0) (p (Fin.last _)))ᴴ *
        (kronAt Φ σ (out k) (p 0) (p (Fin.last _)))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.conjTranspose_apply]
  unfold fibreBlkΨ
  rw [h0, h1]
  split_ifs with ha hb hb
  · rw [← key, Matrix.conjTranspose_apply]
  · exact absurd ⟨ha.2, ha.1⟩ hb
  · exact absurd ⟨hb.2, hb.1⟩ ha
  · rw [star_zero]

end Blocks

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

/-! ## One reader atom -/

namespace Ribbon

section Reader

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineR : LineLetter N → G) {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (frSh : Slot N T.letters T.signature.coupons → Config d → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (f : ℂ → Lp.K)

end Reader

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
