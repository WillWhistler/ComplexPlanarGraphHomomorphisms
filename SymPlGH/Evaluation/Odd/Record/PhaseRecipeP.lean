module

public import SymPlGH.Evaluation.Odd.Record.ParityPairProgram

/-!
# The phase data of the verification data with the parity keys

Theorem 15.20 and Lemma 15.24.

The phase data of the verification data: the pieces as sites, of spin dimension zero on the pieces that are dead at
the member (`VerificationData.liveAlphabet`), the block spinors, and the product pair of every shaped input read with
the parity keys (`pairOf`): the blocks of its tree state and of its cap system with the keys
(piece, twist, parity), from the tables `K`, `Kc` and the parities `E`, `Ec`, every vertex and cap read at the
component chosen at its gap by gap functions `Gx`, `Gcx` of the shaped input. The pair is valid when the blocks fit
the pieces of the word (`BlocksFit`, `overlapValid_pairOf`); the fit follows from the density statements
`FlatTreeDensitiesP`, `CapSystemDensitiesP` at gap functions of the words (`treeFit_of_densities`,
`capFit_of_densities`). The pair is printed by `exists_pairProgram` when the components at the gaps are
(`GapsPrinted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits OverlapValid
  ActualCollection)
open Bend RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-- The second components of an indexed map with second component `g` are the list mapped by `g`. -/
theorem mapIdx_map_snd {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : α → γ) :
    (l.mapIdx fun i x => (f i x, g x)).map Prod.snd = l.map g := by
  apply List.ext_getElem <;> simp

/-- Block lists with the same position lists have the same positions. -/
theorem positions_eq_of_snd {m m' : ℕ} {A : List (Fin m × List ℕ)} {B : List (Fin m' × List ℕ)}
    (h : A.map Prod.snd = B.map Prod.snd) : Overlap.positions A = Overlap.positions B := by
  have flat : ∀ {α : Type} (L : List (α × List ℕ)), L.flatMap Prod.snd = (L.map Prod.snd).flatten :=
    fun L => by induction L <;> simp_all
  simp only [Overlap.positions, flat, h]

/-- **The blocks of every shaped input fit its word of pieces** (Section 15): every block of its tree state
and of its cap system with the parity keys, each vertex and cap read at the component chosen by `Gx`, `Gcx`, lies on
the pieces of its sites. -/
def BlocksFit (K : V.TreeKeyTableP) (E : V.ParityTable) (Gx : V.InputGapFn) (Kc : V.CapKeyTableP)
    (Ec : V.CapParityTable) (Gcx : V.InputGapFn) : Prop :=
  ∀ x : ShapedInput R,
    (∀ kp ∈ V.blocksP K E (V.pieceWordOf x) x.tree x.treeLabels (Gx x),
      kp.2.map (fun q => (V.pieceWordOf x)[q]?) = (V.blockSites kp.1).map some) ∧
    ∀ kp ∈ V.capBlocksP Kc Ec (V.pieceWordOf x) x.caps x.capLabels (Gcx x),
      kp.2.map (fun q => (V.pieceWordOf x)[q]?) = (V.blockSites kp.1).map some

end VerificationData

end SymPlGH.Evaluation.Odd.Record
