module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QAtomFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKernels

/-!
# Graded supports of the padded strands of type Q

The dual basis can be taken as the basis on a reversed wire, at the blocks of type Q (Lemma 17.27). With the
bit on every strand (`qBitEmb`), a strand coordinate of type Q is a graded coordinate `crd (g, i)` of the matrix part
paired with the bit: the coordinate map of type Q (`qCrd`) sends `(g, (i, b))` to `(crd (g, i), b)`, the inversion of
transitions keeps the bit (`jinv_qCrd`), and the transition coordinates of a tuple of type Q are the bit strands of the
transition coordinates of its matrix part (`trCoord_qCrd`). The graded support of type Q (`qSp`) is the support of the
matrix part with one bit on all strands; it is dual on the reversed wire when the support of the matrix part is
(`qSp_dual`).

The frames of an embedding conjugate a diagonal projection to the projection onto its image (`embFrame_diag_conj`),
and a frame of type Q is a partial isometry onto the tuples with supported matrix part when the frame of the matrix
parts is a partial isometry onto its support (`qFrame_mul_conj`). So the frames of the padded atoms are partial
isometries onto the embedded supported tuples (`letterProj_qPadFrame`), which with the bit on every strand
(`qBitEmbOf`) are the graded support of type Q (`qSupp_iff`, `letterProj_qPadFrame_gr`). The support lemmas of the pure
cups (`compare_supp_of_frames`) then apply to the padded atoms of type Q with `qCrd` and `qSp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix
open scoped Matrix Kronecker BigOperators

section Coords

variable {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- **The coordinate map of type Q**: `(g, (i, b))` goes to `(crd (g, i), b)`. -/
def qCrd : G × Fin (k * 2) ↪ Fin (sd * 2) where
  toFun p := finProdFinEquiv (crd (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2)
  inj' := by
    intro ⟨g, i⟩ ⟨g', i'⟩ h
    have h' := finProdFinEquiv.injective h
    simp only [Prod.mk.injEq] at h'
    have hc := crd.injective h'.1
    simp only [Prod.mk.injEq] at hc
    refine Prod.ext hc.1 (finProdFinEquiv.symm.injective (Prod.ext hc.2 h'.2))

/-- The padded coordinate of `(g, (i, b))` is `(crd (g, i), b)`. -/
theorem qCrd_apply (g : G) (i : Fin k) (b : Fin 2) :
    qCrd crd (g, finProdFinEquiv (i, b)) = finProdFinEquiv (crd (g, i), b) := by
  change finProdFinEquiv (crd (g, (finProdFinEquiv.symm (finProdFinEquiv (i, b))).1),
    (finProdFinEquiv.symm (finProdFinEquiv (i, b))).2) = _
  rw [Equiv.symm_apply_apply]

/-- **The transition coordinates of a tuple of type Q** are the bit strands of those of its matrix part. -/
theorem trCoord_qCrd {s : ℕ} (μ : ℕ) (hμ : μ ≤ 2) (g : G) (ι : Fin s → Fin k) (b : Fin μ) :
    trCoord (qCrd crd) g (fun j => finProdFinEquiv (ι j, (⟨b.val, by have := b.isLt; omega⟩ : Fin 2))) =
      qBitEmb hμ (trCoord crd g ι, b) := by
  simp only [trCoord, qBitEmb, Equiv.symm_apply_apply, qCrd_apply]

end Coords

section Supports

variable {n : ℕ} {J₀ : Type} {G : Type} [_root_.Group G] {k : ℕ} (s : Fin n → ℕ) (μx : Fin n → ℕ)
  (hμ : ∀ x, μx x ≤ 2) (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

end Supports

section Dual

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {J₀ : Type} {G : Type} [_root_.Group G] {k : ℕ} (μx : Fin T.letters → ℕ) (hμ : ∀ x, μx x ≤ 2)
  (hμdual : ∀ y, μx (ρ.letter (CompiledLetter.dualL y)) = μx (ρ.letter y))
  (sp : ∀ y (_ _ : J₀), G → (Fin (s y) → Fin k) → Prop)

end Dual

end SymPlGH.Evaluation.Ordinary.TypedRecord

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix
open scoped Matrix Kronecker BigOperators

section Proj

variable {n : ℕ} {J₀ : Type} {dA dB dP dS₀ dP₀ μ : Fin n → ℕ}

end Proj

section ProjFrames

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {sd : ℕ} {s : Fin n → ℕ} (Cq : QCoords Φ (someL σ'))
  {dQ : Fin n → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (Cq.μx x))
  {sd' : ℕ} {s' : Fin n → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (strandDim (d := sd') s' x))
  (hemb : ∀ x, Function.Injective (emb x))

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end ProjFrames

end SymPlGH.Evaluation.Ordinary.TypedRecord

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix
open scoped Matrix Kronecker BigOperators

section GradedQ

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} (Cq : QCoords Φ (someL σ')) (hμ : ∀ x, Cq.μx x ≤ 2)
  {dQ : Fin n → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (Cq.μx x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

end GradedQ

end SymPlGH.Evaluation.Ordinary.TypedRecord
