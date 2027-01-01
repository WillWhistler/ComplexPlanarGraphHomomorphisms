module

public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Problem.Ordinary.OrdinaryPairedCodeSymmetry

/-!
# The paid exchange of two code probes

Cable the original half-passage through two sites and compress on
the other code range. The opposite inclusion slide makes this
placed two-code exchange an involution on the selected chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {C A : Type} [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

local notation "Id" => (1 : Matrix C C ℂ)
local notation "Pair" => C × C
local notation "word" => Fin.append u u
local notation "current" => Fin.append p p

/-- Two original half-passage slides and their placed half-cable
give an involutive exchange of the two physical code probes. -/
theorem currentCodeMapBank_pairedCodeExchange
    (J : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ) (B : Matrix Pair A ℂ)
    (jIso : Jᴴ * J = 1) (bIso : Bᴴ * B = 1)
    (T : Matrix Pair Pair ℂ) (tIso : Tᴴ * T = 1) (tCoiso : T * Tᴴ = 1)
    (C₀ : Matrix (C × A) (A × C) ℂ) (cIso : C₀ᴴ * C₀ = 1) (cCoiso : C₀ * C₀ᴴ = 1)
    (forward : MatrixPassNatural C₀ (successiveCablePassage T T) B)
    (backward : successiveCarrierPassage T T * (Id ⊗ₖ B) = (B ⊗ₖ Id) * C₀ᴴ)
    (wire : Id ∈ R.currentCodeMapBank u u p p J J)
    (projection : B * Bᴴ ∈ R.currentCodeMapBank word word current current
      (orderedProductChart J J) (orderedProductChart J J))
    (half : C₀ ∈ R.currentCodeMapBank (Fin.append word u) (Fin.append u word)
      (Fin.append current p) (Fin.append p current)
      (orderedProductChart (orderedProductChart J J * B) J)
      (orderedProductChart J (orderedProductChart J J * B))) :
    let H := orderedProductChart J J * B
    let X := restrictProbePassage B (successiveCarrierPassage C₀ C₀)
    X ∈ R.currentCodeMapBank (Fin.append word word) (Fin.append word word)
        (Fin.append current current) (Fin.append current current)
        (orderedProductChart H H) (orderedProductChart H H) ∧
      Xᴴ = X ∧ X * X = 1 := by
  intro H X
  let K := orderedProductChart J J
  let D := successiveCarrierPassage C₀ C₀
  have kIso := orderedProductChart_isometry J J jIso jIso
  have hIso : Hᴴ * H = 1 := by
    change (K * B)ᴴ * (K * B) = 1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc Kᴴ,
      kIso,Matrix.one_mul,bIso]
  have codeWire : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank word word current current H H := by
    obtain ⟨G,s,live,read⟩ := projection
    refine ⟨G,s,live,?_⟩
    change _ = _ • ((K * B) * (1 : Matrix A A ℂ) * (K * B)ᴴ)
    rw [read,Matrix.mul_one,Matrix.conjTranspose_mul]
    simp only [K,Matrix.mul_assoc]
  have cable : D ∈ R.currentCodeMapBank (Fin.append word word) (Fin.append word word)
      (Fin.append current current) (Fin.append current current)
      (orderedProductChart H K) (orderedProductChart K H) :=
    R.currentCodeMapBank_successiveCarrierPassage hIso jIso jIso half half wire wire
  have paid := R.currentCodeMapBank_restrictCarrier hIso (by convert kIso) B D codeWire projection cable
  have formula : X = restrictBetweenCurrentCharts B B D := by
    simp only [X,restrictProbePassage_eq_compression,restrictBetweenCurrentCharts,Matrix.mul_assoc,D]
  change restrictBetweenCurrentCharts B B D ∈ _ at paid
  rw [← formula] at paid
  obtain ⟨preserved,hermitian⟩ :=
    ordinaryPairedCode_support_and_selfAdjoint T B bIso tIso tCoiso C₀ cIso cCoiso forward backward
  have dIso := (successiveCarrierPassage_unitary C₀ C₀ cIso cCoiso cIso cCoiso).1
  have unit := (restrictProbePassage_unitary_of_projection D B bIso dIso preserved).1
  change Xᴴ * X = 1 at unit
  rw [hermitian] at unit
  exact ⟨paid,hermitian,unit⟩

end SymPlGH.TwoSorted.ResiduePalette
