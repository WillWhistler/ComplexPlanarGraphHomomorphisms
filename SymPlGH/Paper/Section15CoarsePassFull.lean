module

public import SymPlGH.Paper.PrintedFirstB15Parts
public import SymPlGH.Paper.Section15GradesFull
public import SymPlGH.Evaluation.Odd.Structure.ComplexEntrance
public import SymPlGH.Evaluation.Odd.Structure.GaugedCharts
public import SymPlGH.Evaluation.Odd.Structure.ShorePairOuter
public import SymPlGH.Paper.Section15OppositePassages

/-!
# Theorem 15.11 at the objects of the print

Theorem 15.11 (coarse classes pass every wire; every place is full) at the objects of Section 15
(`PrintedFirstB.theorem_15_11_printed_full`). Every two-power cyclic presentation of entry period `2^s` of finite
raw type is presented, with the same weighted matrix, over a field with a conjugation and the square roots
(`RootsPresentationOf`). At that presentation, at every support pair, every charged support datum `S` and every cell:

* (a) at every gauged S-form, with no hypothesis of finite type, and in particular at the dephased S-form of the class charts of the pair on each shore, gauged at the reference class, the array
  `Q` is a magic array of orthogonal projections fixing the vectors supported on the reference class;
* (b), (d) at the raised mask data of both supports at the entry period, with the class charts of the pair: the
  blocks of the charged passage are normal with a magic array of Gram projections, the passage is a realisable
  passage at every degree, agreeing at the period, multiplicative in the degree, the source square at every power,
  and the copied point is transparent through the neutral passage; the passage of degree zero of the coarse classes
  of one side through the leg of degree zero of the other carries the fine classes and the coarse classes of the
  other side across by the exchange (`oppositePassages`);
* (c) at the fine palette of the cell, the self-passages are involutive and self-adjoint with the Yang–Baxter
  relations;
* (e) the outer family of the coarse classes of the two sides has coordinates (the coordinate rule);
* (f) at the shore pair of the cell and the opening of the cell, every place is full on the leg of degree one and on
  its dual, from either side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CoarsePassage

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.CopyPartition SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section15 SymPlGH.Paper.Section15Steps

/-- **Clauses (b) and (d) of Theorem 15.11 at raised mask data `X` and a class numbering `C` with its double
Hadamard form `F`**: the blocks of the charged passage are normal with a magic array of Gram projections
(`chargedBlocks_normal_magic`); the copied point is transparent through the neutral passage
(`neutralPassage_transparent`); the source square at every power and the period seam on both shores
(`chargedBlocks_source_period`); the charged passage is a realisable passage (`coarsePassage_isPassage`), realisable
at every degree (`coarsePassage_degree_realisable`), periodic in the degree (`coarsePassage_period`) and
multiplicative in the degree (`coarsePassage_degree_copy`). -/
def RaisedClauses {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}
    (X : RaisedMaskData R S) (C : MaskedHadamardClassNumbering (entryMatrix P) S)
    (F : MaskedDoubleHadamardForm C) : Prop :=
  type_of% (And.intro (X.chargedBlocks_normal_magic C F) (And.intro (fun j => X.neutralPassage_transparent C F j)
    (And.intro (X.chargedBlocks_source_period C F) (And.intro (coarsePassage_isPassage X C)
      (And.intro (fun n => coarsePassage_degree_realisable X C n) (And.intro (coarsePassage_period X C)
        (fun n m => coarsePassage_degree_copy X C n m)))))))

/-- **Clauses (b) and (d) of Theorem 15.11 hold at all raised mask data** (`RaisedClauses`). -/
theorem raisedClauses {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}
    (X : RaisedMaskData R S) (C : MaskedHadamardClassNumbering (entryMatrix P) S)
    (F : MaskedDoubleHadamardForm C) : RaisedClauses X C F := by
  kernel_exact_at_goal (And.intro (X.chargedBlocks_normal_magic C F) (And.intro
    (fun j => X.neutralPassage_transparent C F j)
    (And.intro (X.chargedBlocks_source_period C F) (And.intro (coarsePassage_isPassage X C)
      (And.intro (fun n => coarsePassage_degree_realisable X C n) (And.intro (coarsePassage_period X C)
        (fun n m => coarsePassage_degree_copy X C n m)))))))

/-- **Clause (a) of Theorem 15.11 at an S-form `F` gauged at `J₀`**: `Q` is self-adjoint, multiplicative on both
sides, sums to the identity on both sides, and fixes, blockwise, the vectors supported on `J₀`; and the left blocks of
the fine classes sum to the indicator of the row class (`sum_leftBlock_fine`). -/
def FormClauses {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ] [DecidableEq Λ] [DecidableEq ρ]
    [DecidableEq 𝒥] [DecidableEq σ] {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥} (hG : F.Gauged J₀) :
    Prop :=
  type_of% (And.intro (SForm.Q_hermitian hG) (And.intro (SForm.Q_mul_right hG) (And.intro (SForm.Q_mul_left hG)
    (And.intro (SForm.sum_Q_right hG) (And.intro (SForm.sum_Q_left hG) (And.intro (SForm.Q_mulVec_anchor hG)
      (SForm.sum_leftBlock_fine hG)))))))

/-- **Clause (a) of Theorem 15.11 holds at every gauged S-form** (`FormClauses`). -/
theorem formClauses {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ] [DecidableEq Λ]
    [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ] {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥}
    (hG : F.Gauged J₀) : FormClauses hG := by
  kernel_exact_at_goal (And.intro (SForm.Q_hermitian hG) (And.intro (SForm.Q_mul_right hG) (And.intro
    (SForm.Q_mul_left hG) (And.intro (SForm.sum_Q_right hG) (And.intro (SForm.sum_Q_left hG) (And.intro
      (SForm.Q_mulVec_anchor hG) (SForm.sum_leftBlock_fine hG)))))))

/-- **Clauses (c), (e) and (f) of Theorem 15.11 at a cell**: (c) at the fine palette of the cell and the class charts
of the pair, the self-passages of the coarse classes of both sides are involutive and self-adjoint with the
Yang–Baxter relations (`selfPassage_involutive`, `selfBraids`); (e) the outer family of the coarse classes of the two
sides has coordinates (`nonempty_coords`); (f) at the shore pair of the cell, the opening of the cell and its whole
reference, every place is full on the leg of degree one (`trace_wire_cell`, `trace_wire_cell_right`) and on its dual
(`trace_dualLeg_place`, `trace_dualLeg_place_right`); in particular a place vanishes on no nonzero self-adjoint
idempotent of the unit, on the leg and on its dual (`pairPre_wireSupport`). -/
def CellClauses {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite) : Prop :=
  type_of% (And.intro
    (SupportFinePalette.selfPassage_involutive cell.M.X S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm) (And.intro
    (SupportFinePalette.selfBraids cell.M.X S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm)
    (And.intro (FrobCodeFamily.nonempty_coords S.outer.toFrob) (And.intro
    (fun c k => ShorePair.trace_wire_cell cell.M.toPair cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
      (cpass_whole cell.O.res cell.M.toPair.L.W) c k) (And.intro
    (fun c k => ShorePair.trace_wire_cell_right cell.M.toPair cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.toPair.L.W) c k) (And.intro
    (fun l j hl hj k => DualLegPlaces.trace_dualLeg_place cell.M cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.Lv) l j hl hj k)
    (And.intro (fun l j hl hj k => DualLegPlaces.trace_dualLeg_place_right cell.M cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.Lv) l j hl hj k)
    (fun i i' hi hi' => ShorePair.pairPre_wireSupport cell.M.toPair cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _)
      (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _)
      (cpass_whole cell.O.res _) i i' hi hi'))))))))

/-- **Clauses (c), (e) and (f) of Theorem 15.11 hold at every cell** (`CellClauses`). -/
theorem cellClauses {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)}
    {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite) :
    CellClauses cell := by
  kernel_exact_at_goal (And.intro
    (SupportFinePalette.selfPassage_involutive cell.M.X S.charts.right S.charts.rightForm S.charts.left
      S.charts.leftForm) (And.intro
    (SupportFinePalette.selfBraids cell.M.X S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm)
    (And.intro (FrobCodeFamily.nonempty_coords S.outer.toFrob) (And.intro
    (fun c k => ShorePair.trace_wire_cell cell.M.toPair cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
      (cpass_whole cell.O.res cell.M.toPair.L.W) c k) (And.intro
    (fun c k => ShorePair.trace_wire_cell_right cell.M.toPair cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.toPair.L.W) c k) (And.intro
    (fun l j hl hj k => DualLegPlaces.trace_dualLeg_place cell.M cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.Lv) l j hl hj k)
    (And.intro (fun l j hl hj k => DualLegPlaces.trace_dualLeg_place_right cell.M cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.Lv) l j hl hj k)
    (fun i i' hi hi' => ShorePair.pairPre_wireSupport cell.M.toPair cell.O (corner_one cell.O.res)
      (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _)
      (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _) (cpass_whole cell.O.res _)
      (cpass_whole cell.O.res _) i i' hi hi'))))))))

/-- **Theorem 15.11 (coarse classes pass every wire; every place is full)** at the objects of the print. Clause (a)
holds at every gauged S-form, with no hypothesis of finite type (`FormClauses`). Every two-power cyclic presentation
of entry period `2^s` of finite raw type is presented, with the same weighted matrix, over a field with a conjugation
and the square roots, with finite raw type (`RootsPresentationOf`); at that presentation, at every support pair, every
charged support datum `S` and every cell:
* (a) at the dephased S-forms of the class charts of the pair on both shores, gauged at the reference classes
  (`gaugedSForm`), the clauses of `FormClauses`;
* (b), (d) at raised mask data of the right support and of the left support at the entry period `2^s`, with the class
  charts of the pair, the clauses of `RaisedClauses`;
* (d) on the other side: the passage of degree zero of the coarse classes of each side through the leg of degree zero
  of the other side (the passage realisable by `coarsePassage_degree_realisable`) carries the fine classes and the
  coarse classes of the other side across by the exchange (`oppositePassages`);
* (c), (e), (f) at the cell, the clauses of `CellClauses`. -/
theorem _root_.SymPlGH.Paper.PrintedFirstB.theorem_15_11_printed_full {q : ℕ} {P : Presentation q q}
    {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s))
    (finite : C.HasFiniteRawType) :
    (∀ {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ] [DecidableEq Λ] [DecidableEq ρ]
      [DecidableEq 𝒥] [DecidableEq σ] {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} {F : SForm H} {J₀ : 𝒥} (hG : F.Gauged J₀),
      FormClauses hG) ∧
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite'),
        FormClauses (MaskedDoubleHadamardForm.gaugedSForm_gauged S.charts.rightForm cell.M.hadamard) ∧
        FormClauses (MaskedDoubleHadamardForm.gaugedSForm_gauged S.charts.leftForm cell.M.hadamard.transpose) ∧
        (∃ X : RaisedMaskData (FramedCyclicPresentation.localPalette D' (2 ^ s)) pair.rightSupport,
          X.N = 2 ^ s ∧ RaisedClauses X S.charts.right S.charts.rightForm) ∧
        (∃ Y : RaisedMaskData (FramedCyclicPresentation.localPalette D' (2 ^ s)).transpose pair.leftSupport,
          Y.N = 2 ^ s ∧ RaisedClauses Y S.charts.left S.charts.leftForm) ∧
        type_of% (And.intro (oppositePassages pair S.charts cell.M.hadamard) (cellClauses cell)) := by
  obtain ⟨P', R', D', C', roots', finite', rep⟩ := exists_rootsPresentation C finite
  refine ⟨fun hG => formClauses hG, P', R', D', C', finite', roots', rep, fun pair => ?_⟩
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q ^ 1 := a.pos
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := pair.exists_raisedMaskData (2 ^ s) C'.entryPositive
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) C'.entryPeriodic (C'.local_isHadamard positive)
    (fun n word => C'.finite_markedRays_of_rawType finite' word)
  exact ⟨formClauses _, formClauses _, ⟨X, hX, raisedClauses X _ _⟩, ⟨Y, hY, raisedClauses Y _ _⟩,
    by kernel_exact_at_goal (And.intro (oppositePassages pair S.charts cell.M.hadamard) (cellClauses cell))⟩

/-- **Theorem 15.11 (coarse classes pass every wire; every place is full).** The printed statement: `SymPlGH.Paper.PrintedFirstB.theorem_15_11_printed_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.theorem_15_11_printed := SymPlGH.Paper.PrintedFirstB.theorem_15_11_printed_full

end SymPlGH.Paper.CoarsePassage
