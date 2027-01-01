module

public import SymPlGH.Evaluation.Odd.Fine.HostCentre
public import SymPlGH.Literature.RightTensorCurl
public import SymPlGH.Decision.Spaces.Words.Passage

/-!
# The cable of the fine host and its curl (Lemma 15.17, Lemma 15.16)

Lemma 15.17, Lemma 15.16 (the passage `c_(S,Z)` of a strand through the fine host is
the cable of the fine passages), Theorem 13.32 (the curl `(1 ⊗ s^*)(c ⊗ 1)(1 ⊗ s)` of a cup and
its adjoint cap is the parity), Lemma 15.17 (the curl of the vacuum with the
positive bends).

At a component of the fine opening, with the host `H = R ⊗ L` of the two opened strands:

* `FineCodeData.hostCable`: the passage of `H` through `H`, the cable of the passages of the opened
  strands through words (`CodeExchange.detector`), whose passages through the letters are the opened
  exchanges: first `L` passes `H`, then `R` passes `H`; it is unitary (`hostCableWord_unitary`);
* `FineCodeData.hostCurl`: the curl of the cable through the Frobenius cup `η m^*` of the host and its
  adjoint cap `m η^*` (`rightTensorCurl`), an arrow made of the opened exchanges, the product, the unit
  and their adjoints;
* `FineCodeData.vacuumCurl`: the curl compressed to the vacuum, the curl of the total-zero part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Selection SymPlGH.Algebra.Super
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
  (vacR : Fin (d.codeFamily.slotCount sort true)) (vacL : Fin (d.codeFamily.slotCount sort false))
  (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
  (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

/-- The host `R ⊗ L` as a word of the opened strands and codes. -/
abbrev hostWord : BalObj (openedLetters (d.codeLetters R hV hp pass)) :=
  d.strandLine R hV hp pass true ⊗ d.strandLine R hV hp pass false

/-- **The passage of the host through the host**, among the opened strands and codes: `L` passes `H`,
then `R` passes `H` (Lemma 15.16, Lemma 15.17). -/
def hostCableWord : d.hostWord R hV hp pass ⊗ d.hostWord R hV hp pass ⟶
    d.hostWord R hV hp pass ⊗ d.hostWord R hV hp pass :=
  (α_ (d.strandLine R hV hp pass true) (d.strandLine R hV hp pass false) (d.hostWord R hV hp pass)).hom ≫
    (d.strandLine R hV hp pass true ◁
      ((d.codeExchange R hV hp pass).detector false).pass (d.hostWord R hV hp pass)) ≫
    (α_ (d.strandLine R hV hp pass true) (d.hostWord R hV hp pass) (d.strandLine R hV hp pass false)).inv ≫
    (((d.codeExchange R hV hp pass).detector true).pass (d.hostWord R hV hp pass) ▷
      d.strandLine R hV hp pass false) ≫
    (α_ (d.hostWord R hV hp pass) (d.strandLine R hV hp pass true) (d.strandLine R hV hp pass false)).hom

/-- **The passage of the host through the host is unitary**: a composite of associators and the
whiskered unitary passages of the two strands. -/
theorem hostCableWord_unitary :
    Decision.Spaces.Words.IsUnitary (d.codeDagger R hV hp pass) (d.hostCableWord R hV hp pass) := by
  open Decision.Spaces.Words.LetterPassages in
  have hu : ∀ p, Decision.Spaces.Words.IsUnitary (d.codeDagger R hV hp pass)
      (((d.codeExchange R hV hp pass).detector p).pass (d.hostWord R hV hp pass)) := fun p =>
    ⟨((d.codeExchange R hV hp pass).detector p).unitary' _,
      ((d.codeExchange R hV hp pass).detector p).unitary _⟩
  exact isUnitary_comp (isUnitary_assoc_hom _ _ _)
    (isUnitary_comp (isUnitary_whiskerLeft _ (hu false))
      (isUnitary_comp (isUnitary_assoc_inv _ _ _)
        (isUnitary_comp (isUnitary_whiskerRight (hu true) _) (isUnitary_assoc_hom _ _ _))))

/-- **The cable of the fine host** at a component (Lemma 15.16, Lemma 15.17): the passage of the host
through the host made of the opened exchanges. -/
def hostCable :
    (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.H ⊗
        (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.H ⟶
      (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.H ⊗
        (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.H :=
  show ((d.hostWord R hV hp pass ⊗ d.hostWord R hV hp pass).bo ⟶
      (d.hostWord R hV hp pass ⊗ d.hostWord R hV hp pass).bo) from
    d.hostCableWord R hV hp pass

/-- The cable of the host is unitary for the dagger of the opened strands. -/
theorem hostCable_unitary :
    Decision.Spaces.Words.IsUnitary (d.fineDagger R hV hp pass)
      (d.hostCable R hV hp pass hk full vacR vacL hzR hzL hmin) :=
  d.hostCableWord_unitary R hV hp pass

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
