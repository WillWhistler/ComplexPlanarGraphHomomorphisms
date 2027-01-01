module

public import SymPlGH.Paper.Section15GradeZeroLetterShift
public import SymPlGH.Paper.Section15GradeZeroNeutralBank
public import SymPlGH.Paper.Section15GradeZeroOnes
public import SymPlGH.Evaluation.Odd.Fine.FineReaderMember
public import SymPlGH.Evaluation.Odd.Fine.FineStrandMembers
public import SymPlGH.Evaluation.Odd.Fine.FineCodeProduct
public import SymPlGH.Problem.CurrentCodeMapBankTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29: the maps of constant size from which `P_X` is composed

Realisable maps between wires (words with isometric charts and realisable identities), up to a nonzero
scalar, form a monoidal category: they compose, take tensor products and adjoints, and are reassociated
and unitally padded; the last wire of a map from `A ⊗ C` to `B ⊗ C` may be traced.

* `BankWire`, `BankWire.tens`, `BankWire.unit`: wires of the fine palette, their products and the empty
  wire; `BankWire.code b`, `BankWire.fine b`, `BankWire.string L`: the label wire of the grade code of a
  side, the fine wire of a side, and a string of fine classes.
* `BankMap A B M`: `M` is realisable from `A` to `B` up to a nonzero scalar.
* `BankMap.comp`, `BankMap.tens`, `BankMap.adj`, `BankMap.smul`, the associators, unitors and `BankMap.traceLast`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}

/-- **A wire of the fine palette**: a word with an isometric chart whose identity is realisable. -/
structure BankWire (X : SupportFinePalette Hc S T) where
  n : ℕ
  w : Fin n → Bool
  T : Type
  [fin : Fintype T]
  [dec : DecidableEq T]
  C : Matrix (Fin n → (Fin q ⊕ Fin q)) T ℂ
  iso : Cᴴ * C = 1
  one : (1 : Matrix T T ℂ) ∈ X.palette.currentCodeMapBank w w 0 0 C C

attribute [instance] BankWire.fin BankWire.dec

namespace BankWire

/-- The product of two wires. -/
abbrev tens (A B : BankWire X) : BankWire X where
  n := A.n + B.n
  w := Fin.append A.w B.w
  T := A.T × B.T
  C := orderedProductChart A.C B.C
  iso := orderedProductChart_isometry _ _ A.iso B.iso
  one := by
    have h := X.palette.currentCodeMapBank_parallel A.one B.one
    rw [Matrix.one_kronecker_one] at h
    simpa only [append_zero_zero] using h

end BankWire

/-- **A map realisable up to a nonzero scalar** from the wire `A` to the wire `B`. -/
def BankMap (A B : BankWire X) (M : Matrix B.T A.T ℂ) : Prop :=
  M ∈ X.palette.ScaledMem A.w B.w 0 0 A.C B.C

namespace BankMap

variable {A B C D : BankWire X}

theorem of_mem {M : Matrix B.T A.T ℂ} (h : M ∈ X.palette.currentCodeMapBank A.w B.w 0 0 A.C B.C) :
    BankMap A B M :=
  ResiduePalette.scaledMem_of_mem h

theorem id (A : BankWire X) : BankMap A A 1 := of_mem A.one

theorem comp {M : Matrix B.T A.T ℂ} {N : Matrix C.T B.T ℂ} (hM : BankMap A B M) (hN : BankMap B C N) :
    BankMap A C (N * M) :=
  ResiduePalette.scaledMem_series B.iso hM hN

theorem tens {M : Matrix B.T A.T ℂ} {N : Matrix D.T C.T ℂ} (hM : BankMap A B M) (hN : BankMap C D N) :
    BankMap (A.tens C) (B.tens D) (M ⊗ₖ N) := by
  have h := ResiduePalette.scaledMem_parallel hM hN
  rw [append_zero_zero, append_zero_zero] at h
  exact h

theorem adj {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) : BankMap B A Mᴴ :=
  ResiduePalette.scaledMem_adjoint' X.adjoint_closed hM

theorem smul {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) {e : ℂ} (he : e ≠ 0) : BankMap A B (e • M) :=
  ResiduePalette.scaledMem_smul hM he

theorem of_smul {M : Matrix B.T A.T ℂ} {e : ℂ} (he : e ≠ 0) (hM : BankMap A B (e • M)) : BankMap A B M := by
  have h := smul hM (inv_ne_zero he)
  rwa [smul_smul, inv_mul_cancel₀ he, one_smul] at h

theorem congr {M N : Matrix B.T A.T ℂ} (hM : BankMap A B M) (e : M = N) : BankMap A B N := e ▸ hM

/-- Recasting the cuts of a map. -/
theorem recast {A' B' : BankWire X} {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) (hA : A'.n = A.n)
    (hB : B'.n = B.n) (wA : A.w ∘ Fin.cast hA = A'.w) (wB : B.w ∘ Fin.cast hB = B'.w) (eA : A'.T ≃ A.T)
    (eB : B'.T ≃ B.T) (cA : A.C.submatrix (fun pins => pins ∘ Fin.cast hA.symm) eA = A'.C)
    (cB : B.C.submatrix (fun pins => pins ∘ Fin.cast hB.symm) eB = B'.C) :
    BankMap A' B' (M.submatrix eB eA) :=
  ResiduePalette.scaledMem_recastCuts hM hA hB wA wB rfl rfl eA eB cA cB

theorem assocIn {M : Matrix D.T ((A.T × B.T) × C.T) ℂ} (hM : BankMap ((A.tens B).tens C) D M) :
    BankMap (A.tens (B.tens C)) D (M.submatrix _root_.id (Equiv.prodAssoc A.T B.T C.T).symm) :=
  hM.recast (A' := A.tens (B.tens C)) (B' := D) (Nat.add_assoc A.n B.n C.n).symm rfl
    (by funext i; show Fin.append (Fin.append A.w B.w) C.w (Fin.cast _ i) = _; rw [Fin.append_assoc]; rfl)
    rfl (Equiv.prodAssoc A.T B.T C.T).symm (Equiv.refl _)
    (orderedProductChart_assocRight A.C B.C C.C) rfl

theorem assocIn' {M : Matrix D.T (A.T × (B.T × C.T)) ℂ} (hM : BankMap (A.tens (B.tens C)) D M) :
    BankMap ((A.tens B).tens C) D (M.submatrix _root_.id (Equiv.prodAssoc A.T B.T C.T)) :=
  hM.recast (A' := (A.tens B).tens C) (B' := D) (Nat.add_assoc A.n B.n C.n) rfl
    (Fin.append_assoc A.w B.w C.w).symm
    rfl (Equiv.prodAssoc A.T B.T C.T) (Equiv.refl _)
    (orderedProductChart_assocLeft A.C B.C C.C) rfl

theorem assocOut {M : Matrix ((A.T × B.T) × C.T) D.T ℂ} (hM : BankMap D ((A.tens B).tens C) M) :
    BankMap D (A.tens (B.tens C)) (M.submatrix (Equiv.prodAssoc A.T B.T C.T).symm _root_.id) :=
  hM.recast (A' := D) (B' := A.tens (B.tens C)) rfl (Nat.add_assoc A.n B.n C.n).symm rfl
    (by funext i; show Fin.append (Fin.append A.w B.w) C.w (Fin.cast _ i) = _; rw [Fin.append_assoc]; rfl)
    (Equiv.refl _) (Equiv.prodAssoc A.T B.T C.T).symm rfl
    (orderedProductChart_assocRight A.C B.C C.C)

theorem assocOut' {M : Matrix (A.T × (B.T × C.T)) D.T ℂ} (hM : BankMap D (A.tens (B.tens C)) M) :
    BankMap D ((A.tens B).tens C) (M.submatrix (Equiv.prodAssoc A.T B.T C.T) _root_.id) :=
  hM.recast (A' := D) (B' := (A.tens B).tens C) rfl (Nat.add_assoc A.n B.n C.n) rfl
    (Fin.append_assoc A.w B.w C.w).symm
    (Equiv.refl _) (Equiv.prodAssoc A.T B.T C.T) rfl
    (orderedProductChart_assocLeft A.C B.C C.C)

end BankMap

section Fine

variable {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

namespace BankWire

/-- The empty wire. -/
abbrev unit : BankWire X where
  n := 0
  w := Fin.elim0
  T := Unit
  C := emptyPacketChart
  iso := emptyPacketChart_isometry
  one := emptyWire_mem d

/-- **The label wire of the grade code of the side `b`**, at the atom chart. -/
abbrev code (b : Bool) : BankWire X where
  n := 2
  w := neutralChannelWord (d.F.shore b)
  T := Fin (fineCount d b)
  C := orderedProductChart (d.F.chart b) (d.F.chart b) * d.B b
  iso := d.codeChart_iso b
  one := d.code_wire b

/-- **The fine wire of the side `b`.** -/
abbrev fine (b : Bool) : BankWire X where
  n := 1
  w := fun _ => d.F.shore b
  T := fineWire d b
  C := d.F.chart b
  iso := d.F.isometry b
  one := d.F.wire b

/-- **A string of fine classes as a wire.** -/
abbrev string (L : List FineLetter) : BankWire X where
  n := stringLen L
  w := stringWord d L
  T := stringWire d L
  C := stringChart d L
  iso := stringChart_isometry d L
  one := stringWire_one_mem d L

end BankWire

namespace BankMap

variable {d} {A B : BankWire X}

theorem unitInL {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) :
    BankMap ((BankWire.unit d).tens A) B (M.submatrix _root_.id (Equiv.punitProd A.T)) :=
  hM.recast (A' := (BankWire.unit d).tens A) (B' := B) (Nat.zero_add A.n) rfl (append_emptyLeft Fin.elim0 A.w) rfl
    (Equiv.punitProd A.T) (Equiv.refl _) (chart_emptyLeft A.C) rfl

theorem unitInR {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) :
    BankMap (A.tens (BankWire.unit d)) B (M.submatrix _root_.id (Equiv.prodPUnit A.T)) :=
  hM.recast (A' := A.tens (BankWire.unit d)) (B' := B) (Nat.add_zero A.n) rfl (append_emptyRight Fin.elim0 A.w) rfl
    (Equiv.prodPUnit A.T) (Equiv.refl _) (chart_emptyRight A.C) rfl

theorem unitOutL {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) :
    BankMap A ((BankWire.unit d).tens B) (M.submatrix (Equiv.punitProd B.T) _root_.id) :=
  hM.recast (A' := A) (B' := (BankWire.unit d).tens B) rfl (Nat.zero_add B.n) rfl (append_emptyLeft Fin.elim0 B.w)
    (Equiv.refl _) (Equiv.punitProd B.T) rfl (chart_emptyLeft B.C)

theorem unitOutR {M : Matrix B.T A.T ℂ} (hM : BankMap A B M) :
    BankMap A (B.tens (BankWire.unit d)) (M.submatrix (Equiv.prodPUnit B.T) _root_.id) :=
  hM.recast (A' := A) (B' := B.tens (BankWire.unit d)) rfl (Nat.add_zero B.n) rfl (append_emptyRight Fin.elim0 B.w)
    (Equiv.refl _) (Equiv.prodPUnit B.T) rfl (chart_emptyRight B.C)

/-- **The trace of the last wire.** -/
theorem traceLast {C : BankWire X} {M : Matrix (B.T × C.T) (A.T × C.T) ℂ} (hM : BankMap (A.tens C) (B.tens C) M) :
    BankMap A B (Matrix.of fun y x => ∑ k, M (y, k) (x, k)) := by
  obtain ⟨e, he, h⟩ := hM
  refine ⟨e, he, ?_⟩
  have k := X.palette.currentCodeMapBank_traceLast C.iso h
  convert k using 1
  ext y x
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

end BankMap

/-! ### The maps of the fine wires and of the label wires -/

theorem reader_map (b : Bool) :
    BankMap ((BankWire.code d b).tens (BankWire.fine d b)) (BankWire.fine d b)
      (codeReaderMat (d.strandReader b)) := by
  have h := d.readerMat_port_mem b
  rw [append_zero_zero] at h
  exact h

theorem ones_map (b : Bool) :
    BankMap (BankWire.unit d) (BankWire.fine d b) (onesCol (fineWire d b)) :=
  BankMap.of_mem (d.onesCol_port_mem b)

theorem copy_map (b : Bool) :
    BankMap (BankWire.fine d b) ((BankWire.fine d b).tens (BankWire.fine d b))
      (coordinateCopy (C := fineWire d b)) := by
  have h := d.F.copy b
  rw [append_zero_zero] at h
  exact BankMap.of_mem h

theorem pass_map (c p : Bool) :
    BankMap ((BankWire.code d c).tens (BankWire.fine d p)) ((BankWire.fine d p).tens (BankWire.code d c))
      (d.pass c p) :=
  BankMap.of_mem (d.pass_mem c p)

theorem onesRow_map (b : Bool) :
    BankMap (BankWire.code d b) (BankWire.unit d) (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.onesRow (Fin (fineCount d b))) := by
  have h := d.onesRow_port_mem b
  have e : (Fin.elim0 : Fin 0 → X.palette.PortCurrent) = 0 := funext fun i => i.elim0
  rw [e] at h
  exact h

theorem codeMul_map (b : Bool) :
    BankMap ((BankWire.code d b).tens (BankWire.code d b)) (BankWire.code d b)
      (coordinateCopy (C := Fin (fineCount d b)))ᴴ :=
  BankMap.of_smul (inv_ne_zero ((d.D b).atomColumnLength_ne_zero (d.root b)))
    (BankMap.of_mem (d.copyAdj_code_mem b))

end Fine

end SymPlGH.Paper.Section15Steps
