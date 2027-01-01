module

public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# The literal empty source packet

The two physical strands use their original supported host wires
when there are no old sockets. The empty cut has one scalar
coordinate, and its source path starts and ends at the same unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {a : U} {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

local notation "site" => (fun _ : Fin 1 => side)
local notation "nil" => (Fin.elim0 : Fin 0 → Bool)
local notation "Colour" => Fin l ⊕ Fin r
local notation "flip" => (unitCarrierPassage (H := I))ᴴ

omit [Fintype I] in
private theorem emptyBlock (b a : I) :
    passageBlock flip b a = if b = a then (1 : Matrix Unit Unit ℂ) else 0 := by
  ext ⟨⟩ ⟨⟩
  change star ((1 : Matrix I I ℂ) a b) = _
  by_cases same : b = a
  · subst b
    simp
  · simp [same,Ne.symm same]

theorem empty_blocks : CheckerboardBlockProjections (flip) := by
  obtain ⟨first,second⟩ := unitCarrierPassage_unitary (X := I)
  refine checkerboardBlockProjections_of_unitary_blocks _ ?_ ?_ ?_ ?_
  · simpa only [Matrix.conjTranspose_conjTranspose] using second
  · simpa only [Matrix.conjTranspose_conjTranspose] using first
  · intro b a
    rw [emptyBlock]
    split <;> simp [Matrix.IsHermitian]
  · intro b a
    rw [emptyBlock]
    split <;> simp [IsIdempotentElem]

theorem empty_cube (S : Matrix (I × I) (I × I) ℂ) : NativeSourceCube S S flip flip := by
  apply (checkerboardSourceCube_iff_blocks _ _ _ _).mpr
  intro b z y x
  have unit (u v s t : I) :
      passageBlock flip u s * passageBlock flip v t =
        if (u,v) = (s,t) then (1 : Matrix Unit Unit ℂ) else 0 := by
    by_cases first : u = s <;> by_cases second : v = t <;>
      simp [emptyBlock,first,second,Prod.mk.injEq]
  simp only [unit,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem NativeSourceOneEmptyPacket.sourceWord : Fin.append site nil = site := by
  funext i
  fin_cases i
  rfl
open NativeSourceOneEmptyPacket

theorem NativeSourceOneEmptyPacket.targetWord : Fin.append nil site = site := by
  funext i
  fin_cases i
  rfl

theorem source_current :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 0 → R.PortCurrent) = 0 := by
  funext i
  fin_cases i
  rfl

theorem target_current :
    Fin.append (0 : Fin 0 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  fin_cases i
  rfl

variable (control : CheckerboardEncoderControl R side colour embed)

def NativeSourceOneEmptyPacket.emptyWire : MarkedRectangularOperator R (Fin.append site nil) (Fin.append nil site)
    (Fin.append 0 0) (Fin.append 0 0) :=
  control.wire.castWordsAndCurrents sourceWord.symm targetWord.symm source_current.symm target_current.symm

theorem emptyWire_read :
    let H := physicalPinChart (singleHostNumbering colour)
    (emptyWire control).table.map embed = embed (control.wireScale : P.field.K) •
      (orderedProductChart emptyPacketChart H * flip * (orderedProductChart H emptyPacketChart)ᴴ) := by
  intro H
  rw [emptyWire,table_castWordsAndCurrents,control.table_map_wireProjection]
  let out := Equiv.uniqueProd I Unit
  let pin := Equiv.prodUnique I Unit
  have left : orderedProductChart emptyPacketChart H = H.submatrix id out := by
    ext p ⟨⟨⟩,i⟩
    have atPort : (Fin.appendEquiv 0 1) (Fin.elim0,p) = p := by
      funext j
      fin_cases j
      rfl
    conv_lhs => rw [← atPort]
    change (emptyPacketChart ⊗ₖ H) ((Fin.appendEquiv 0 1).symm ((Fin.appendEquiv 0 1) (Fin.elim0,p)))
      ((),i) = H p i
    simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply,emptyPacketChart,Matrix.of_apply,one_mul]
  have right : orderedProductChart H emptyPacketChart = H.submatrix id pin := by
    ext p ⟨i,⟨⟩⟩
    have atPort : (Fin.appendEquiv 1 0) (p,Fin.elim0) = p := by
      funext j
      fin_cases j
      rfl
    conv_lhs => rw [← atPort]
    change (H ⊗ₖ emptyPacketChart) ((Fin.appendEquiv 1 0).symm ((Fin.appendEquiv 1 0) (p,Fin.elim0)))
      (i,()) = H p i
    simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply,emptyPacketChart,Matrix.of_apply,mul_one]
  have passage : flip = (1 : Matrix I I ℂ).submatrix out pin := by
    ext ⟨⟨⟩,y⟩ ⟨x,⟨⟩⟩
    change star ((1 : Matrix I I ℂ) x y) = (1 : Matrix I I ℂ) y x
    simp [Matrix.one_apply,eq_comm]
  rw [left,right,passage,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.mul_one]
  rfl

/-- The empty old word has the unchanged supported physical
wire as its literal passage. -/
def emptyPassage : NativePacketPassage (NativePacketCut.empty R embed) side colour where
  operator := flip
  blocks := empty_blocks
  placed := emptyWire control
  scale := control.wireScale
  read := emptyWire_read control

/-- The empty original word is an actual source-preserving
packet at its own source crossing. -/
def empty (leftHost : CheckerboardEncoderControl R false lc embed)
    (rightHost : CheckerboardEncoderControl R true rc embed) :
    NativeMarkedSourcePacket source a a nil 0 Unit where
  cut := NativePacketCut.empty R embed
  left := emptyPassage leftHost
  right := emptyPassage rightHost
  cube := empty_cube _

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
