module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTables
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Letter tables at configurations and labels

See Section 17. With labels
enumerated (`J₀ ≃ Fin nJ`), the letters are the constants followed by one letter per table, configuration and label
(`TabOfL`, `tabOfL`), as for the letters of configurations (`LetterTables`) with one more finite index.

The table of a labelled configuration reads the label of the left face, the exterior label moved by the transitions
of the wires to its left (`wiresLabel`), and its first two input wires, and gives the letter of a finite cell there
(`tabLab`). As a program it is a fold of the label over the wires to the left, with the finite set of labels as state
(`wiresLabelProgram`), followed by the finite cell (`tabLabProgram`). A checked cell gives the letter of the table at the
configuration and the label when a check of the atom passes, and a constant letter otherwise (`checkedCell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

section Letters

variable {K : Type} [CommRing K] {sd : ℕ} {c R D nJ : ℕ}

/-- The configurations and labels, enumerated. -/
def cfgLabEquiv : Config D × Fin nJ ≃ Fin (D * (D * D) * nJ) :=
  (Equiv.prodCongr cfgEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- A table, a configuration and a label, enumerated. -/
def kindCfgL : Fin R × (Config D × Fin nJ) ≃ Fin (R * (D * (D * D) * nJ)) :=
  (Equiv.prodCongr (Equiv.refl _) cfgLabEquiv).trans finProdFinEquiv

/-- The number of letters: the constants, then one per table, configuration and label. -/
abbrev lettersOfL (c R D nJ : ℕ) : ℕ := c + R * (D * (D * D) * nJ)

variable (constL : Fin c → Matrix (Fin sd) (Fin sd) K)
  (tabLL : Fin R → Config D → Fin nJ → Matrix (Fin sd) (Fin sd) K × ZMod 2)

/-- **The letter table at configurations and labels.** -/
def TabOfL : Fin (lettersOfL c R D nJ) → Matrix (Fin sd) (Fin sd) K :=
  Fin.addCases constL fun i => (tabLL (kindCfgL.symm i).1 (kindCfgL.symm i).2.1 (kindCfgL.symm i).2.2).1

/-- **The letter of a table at a configuration and a label.** -/
def tabOfL (κ : Fin R) (τ : Config D) (j : Fin nJ) : Fin (lettersOfL c R D nJ) × ZMod 2 :=
  (Fin.natAdd c (kindCfgL (κ, (τ, j))), (tabLL κ τ j).2)

/-- The letter of a constant. -/
def constOfL (i : Fin c) : Fin (lettersOfL c R D nJ) := Fin.castAdd _ i

/-- The labelled table of the table letter of `(κ, τ, j)` is the table entry `(tabLL κ τ j).1`. -/
theorem TabOfL_tabOfL (κ : Fin R) (τ : Config D) (j : Fin nJ) :
    TabOfL constL tabLL (tabOfL (c := c) tabLL κ τ j).1 = (tabLL κ τ j).1 := by
  simp [TabOfL, tabOfL]

/-- The labelled table of the constant letter `i` is `constL i`. -/
theorem TabOfL_constOfL (i : Fin c) : TabOfL constL tabLL (constOfL (R := R) (D := D) (nJ := nJ) i) = constL i := by
  simp [TabOfL, constOfL]

/-! ### Adjoint and conjugate letters -/

variable (constMap : Fin c → Fin c) (tabMap : Fin R → Fin R)

/-- The image letter under maps of the constants and the tables, at the same configuration and label. -/
def mapOfL : Fin (lettersOfL c R D nJ) → Fin (lettersOfL c R D nJ) :=
  Fin.addCases (fun i => Fin.castAdd _ (constMap i))
    fun i => Fin.natAdd c (kindCfgL (tabMap (kindCfgL.symm i).1, (kindCfgL.symm i).2))

/-- Mapping the kind by `tabMap` maps the table letter by `mapOfL constMap tabMap` and keeps its
    parity. -/
theorem tabOfL_tabMap (κ : Fin R) (τ : Config D) (j : Fin nJ) (hp : (tabLL (tabMap κ) τ j).2 = (tabLL κ τ j).2) :
    tabOfL (c := c) tabLL (tabMap κ) τ j =
      (mapOfL constMap tabMap (tabOfL (c := c) tabLL κ τ j).1, (tabOfL (c := c) tabLL κ τ j).2) := by
  simp [tabOfL, mapOfL, hp]

/-- **The letters of mapped constants and tables are the mapped letters.** -/
theorem TabOfL_mapOfL (f : Matrix (Fin sd) (Fin sd) K → Matrix (Fin sd) (Fin sd) K)
    (hc : ∀ i, constL (constMap i) = f (constL i)) (ht : ∀ κ τ j, (tabLL (tabMap κ) τ j).1 = f (tabLL κ τ j).1)
    (a : Fin (lettersOfL c R D nJ)) :
    TabOfL constL tabLL (mapOfL constMap tabMap a) = f (TabOfL constL tabLL a) := by
  induction a using Fin.addCases with
  | left i => simp [TabOfL, mapOfL, hc]
  | right i => simp [TabOfL, mapOfL, ht]

end Letters

section Table

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {m R D nC nA nJ : ℕ} [NeZero D] [NeZero nC]
  (eJ : J₀ ≃ Fin nJ) (tagTr : Fin D → G) (codeTr : Fin nC → G) (x₀ : J₀)

/-- The default resolved label reference, read for a missing input wire. -/
def labDflt : LabVal D nC := (false, 0, 0, false)

variable (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)

/-- **The table of a labelled configuration from a finite cell**: the cell at the configuration, the label of the left
face and the first two input wires. -/
def tabLab (κ : Fin R) (k : Fin nA) (τ : ConfigL D nC) : Fin m × ZMod 2 :=
  cellF κ k τ.1 (wiresLabel tagTr codeTr x₀ τ.2.1) (τ.2.2.getD 0 labDflt) (τ.2.2.getD 1 labDflt)

/-- The step of the label over one wire, on the enumerated labels. -/
def labStepProgram :
    Program (Fin nJ × LabVal D nC) (Fin nJ) (prodBitEncoding (finBitEncoding nJ) (labValBits D nC))
      (finBitEncoding nJ) :=
  ofFiniteDomain _ _ fun p => eJ (labStep tagTr codeTr p.2 • eJ.symm p.1)

/-- The intermediate states of the label step program have bounded size. -/
theorem labStepProgram_stateBound :
    IntermediateStateSizeBound (finBitEncoding nJ) (labValBits D nC) (labStepProgram eJ tagTr codeTr).run
      (monomialMajorant (finBitEncodingUniformBound nJ) 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant, pow_zero, mul_one, Polynomial.eval_C]
  exact finBitEncoding_size_le_uniformBound nJ _

/-- **The label to the right of a list of wires, as a program**: a fold with the enumerated labels as state. -/
def wiresLabelProgram :
    Program (Fin nJ × List (LabVal D nC)) (Fin nJ)
      (prodBitEncoding (finBitEncoding nJ) (listBitEncoding (labValBits D nC))) (finBitEncoding nJ) :=
  threadedListFold (finBitEncoding nJ) (labValBits D nC) (labStepProgram eJ tagTr codeTr)
    (finBitEncodingUniformBound nJ) 0 (labStepProgram_stateBound eJ tagTr codeTr)

/-- The wire label program follows the wires. -/
theorem wiresLabelProgram_run (x : J₀) (vs : List (LabVal D nC)) :
    (wiresLabelProgram eJ tagTr codeTr).run (eJ x, vs) = eJ (wiresLabel tagTr codeTr x vs) := by
  change foldWords (labStepProgram eJ tagTr codeTr).run (eJ x, vs) = _
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have h := ih (labStep tagTr codeTr v • x)
    simp only [foldWords, List.foldl_cons] at h ⊢
    simpa [labStepProgram] using h

/-- Bits of the finite cell: the table, the kind of the atom, the configuration, the label and two wires. -/
abbrev cellFBits (R nA D nC nJ : ℕ) : BitEncoding (Fin R × Fin nA × Config D × Fin nJ × LabVal D nC × LabVal D nC) :=
  prodBitEncoding (finBitEncoding R) (prodBitEncoding (finBitEncoding nA) (prodBitEncoding (configBits D)
    (prodBitEncoding (finBitEncoding nJ) (prodBitEncoding (labValBits D nC) (labValBits D nC)))))

end Table

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
