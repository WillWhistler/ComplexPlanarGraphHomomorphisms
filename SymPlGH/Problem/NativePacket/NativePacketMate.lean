module

public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Core.Checkerboard.CheckerboardSourceMateCube

/-!
# The genuine marked mate of an original packet

Each passage keeps its marked graph. The turn reverses the old word
and negates its currents, and reads the original field factor in
the conjugate coordinates of the same occupied dual cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour)

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)

def retypeCuts {a b c d : ℕ} {input : Fin a → Bool} {output : Fin b → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b)
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') : MarkedRectangularOperator R input' output' g' h' := by
  subst c d
  exact G.castWordsAndCurrents w z p q

private theorem retypeCuts_table {a b c d : ℕ} {input : Fin a → Bool} {output : Fin b → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b)
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') (y : Fin d → Colour) (x : Fin c → Colour) :
    (retypeCuts G m k w z p q).table y x = G.table (y ∘ Fin.cast k.symm) (x ∘ Fin.cast m.symm) := by
  subst c d input' output' g' h'
  rfl

def reversedAssignment (a b : ℕ) {T : Type} (x : Fin (a+b) → T) : Fin (b+a) → T :=
  (x ∘ Fin.cast (Nat.add_comm b a)) ∘ Fin.rev

theorem reversedAssignment_append {a b : ℕ} {T : Type} (x : Fin a → T) (y : Fin b → T) :
    reversedAssignment a b (Fin.append x y) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  have fields := Fin.append_comp_rev x y
  funext i
  have atPort := congrFun fields (Fin.cast (Nat.add_comm b a) i)
  simpa only [Function.comp_apply, Fin.cast_rev, Fin.cast_cast, Fin.cast_eq_self, reversedAssignment] using atPort

theorem reversedAssignment_cast {a b : ℕ} {T : Type} (x : Fin (a+b) → T) :
    (x ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm b a) = reversedAssignment a b x := by
  funext i
  simp only [Function.comp_apply, reversedAssignment, Fin.cast_rev]

theorem signedReversedAssignment_cast {a b : ℕ} (x : Fin (a+b) → R.PortCurrent) :
    (fun i => -x i.rev) ∘ Fin.cast (Nat.add_comm b a) = fun i => -reversedAssignment a b x i := by
  funext i
  exact congrArg Neg.neg (congrFun (reversedAssignment_cast x) i)

theorem signedReversedAssignment_append {a b : ℕ} (x : Fin a → R.PortCurrent) (y : Fin b → R.PortCurrent) :
    (fun i : Fin (b+a) => -reversedAssignment a b (Fin.append x y) i) =
      Fin.append (fun i => -y i.rev) (fun i => -x i.rev) := by
  simp only [reversedAssignment_append]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

theorem reverseZero : (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = 0 := by
  funext i
  exact neg_zero

/-- The literal mate uses the reversed word and its opposite current
row, while the one-site physical control remains on its original shore. -/
def markedMate : MarkedRectangularOperator R (Fin.append site (u ∘ Fin.rev)) (Fin.append (u ∘ Fin.rev) site)
    (Fin.append 0 (fun i => -p i.rev)) (Fin.append (fun i => -p i.rev) 0) :=
  retypeCuts W.placed.dualTranspose (Nat.add_comm 1 n) (Nat.add_comm n 1)
    ((reversedAssignment_cast _).trans (reversedAssignment_append u site))
    ((reversedAssignment_cast _).trans (reversedAssignment_append site u))
    ((signedReversedAssignment_cast _).trans (by
      simpa only [reverseZero] using signedReversedAssignment_append p (0 : Fin 1 → R.PortCurrent)))
    ((signedReversedAssignment_cast _).trans (by
      simpa only [reverseZero] using signedReversedAssignment_append (0 : Fin 1 → R.PortCurrent) p))

theorem mate_transposed : W.markedMate.table.map embed = (W.placed.table.map embed)ᵀ.submatrix
    (reversedAssignment n 1) (reversedAssignment 1 n) := by
  ext y x
  change embed (W.markedMate.table y x) =
    embed (W.placed.table (reversedAssignment 1 n x) (reversedAssignment n 1 y))
  rw [markedMate, retypeCuts_table]
  have turned := W.placed.table_dualTranspose (reversedAssignment n 1 y) (reversedAssignment 1 n x)
  have undo {a b : ℕ} (z : Fin (a+b) → Colour) :
      reversedAssignment a b z ∘ Fin.rev = z ∘ Fin.cast (Nat.add_comm b a) := by
    funext i
    simp only [Function.comp_apply, reversedAssignment, Fin.rev_rev]
  rw [undo,undo] at turned
  exact congrArg embed turned

private theorem productChart_entry {a b : ℕ} {X Y : Type}
    (A : Matrix (Fin a → Colour) X ℂ) (B : Matrix (Fin b → Colour) Y ℂ)
    (x : Fin a → Colour) (y : Fin b → Colour) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i,j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]

theorem reversed_product_chart {a b : ℕ} {X Y : Type}
    (A : Matrix (Fin a → Colour) X ℂ) (B : Matrix (Fin b → Colour) Y ℂ) :
    ((orderedProductChart A B).map (starRingEnd ℂ)).submatrix (reversedAssignment b a) (Equiv.prodComm Y X) =
      orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) := by
  ext xy ⟨j,i⟩
  obtain ⟨⟨y,x⟩,rfl⟩ := (Fin.appendEquiv b a).surjective xy
  change star (orderedProductChart A B (reversedAssignment b a (Fin.append y x)) (i,j)) =
    orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) (Fin.append y x) (j,i)
  rw [reversedAssignment_append,productChart_entry,productChart_entry,star_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem reverse_host_chart (colour : I ↪ Colour) :
    reverseDualProbeChart (physicalPinChart (singleHostNumbering colour)) =
        physicalPinChart (singleHostNumbering colour) := by
  ext x i
  have same : x ∘ Fin.rev = x := funext fun j => congrArg x (Subsingleton.elim _ _)
  change star (physicalPinChart (singleHostNumbering colour) (x ∘ Fin.rev) i) = _
  rw [same]
  by_cases equal : x = singleHostNumbering colour i <;> simp [physicalPinChart,equal]

/-- Read the physical mate on the exact dual packet cut. -/
def mate : NativePacketPassage A.dual side colour where
  operator := checkerboardMatePassage W.operator
  blocks := W.blocks.mate
  placed := W.markedMate
  scale := W.scale
  read := by
    let Q := orderedProductChart H A.chart
    let T := orderedProductChart A.chart H
    let e := Equiv.prodComm X I
    let rows := reversedAssignment n 1 (T := Colour)
    let cols := reversedAssignment 1 n (T := Colour)
    let V := reverseDualProbeChart A.chart
    have left : (Qᴴ)ᵀ.submatrix rows e = orderedProductChart V H := by
      change (Q.map (starRingEnd ℂ)).submatrix rows e = _
      rw [show Q = orderedProductChart H A.chart from rfl, reversed_product_chart,reverse_host_chart]
    have right : Tᵀ.submatrix e.symm cols = (orderedProductChart H V)ᴴ := by
      have pair := reversed_product_chart A.chart H
      rw [reverse_host_chart] at pair
      have h := congrArg Matrix.conjTranspose pair
      rw [Matrix.conjTranspose_submatrix] at h
      have unmap : (T.map (starRingEnd ℂ))ᴴ = Tᵀ := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star, Matrix.transpose_apply]
      change ((T.map (starRingEnd ℂ))ᴴ).submatrix e.symm cols = _ at h
      rwa [unmap] at h
    have operator : W.operatorᵀ.submatrix e e.symm = checkerboardMatePassage W.operator := by
      ext ⟨i,a⟩ ⟨b,j⟩
      rfl
    rw [W.mate_transposed, W.read, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul]
    change embed (W.scale : P.field.K) • (((Qᴴ)ᵀ * (W.operatorᵀ * Tᵀ)).submatrix rows cols) = _
    rw [← Matrix.submatrix_mul_equiv _ _ rows e cols, ← Matrix.submatrix_mul_equiv _ _ e e.symm cols,
      left,right,operator,Matrix.mul_assoc]
    rfl

end SymPlGH.TwoSorted.NativePacketPassage

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open SymPlGH.CopyPartition

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {a b : U}

/-- The genuine dual reverses the source path and uses precisely
the signed dual cut of a literal paid bend. -/
def dual (A : NativeMarkedSourcePacket source a b u p X) :
    NativeMarkedSourcePacket source b a (u ∘ Fin.rev) (fun i => -p i.rev) X where
  cut := A.cut.dual
  left := A.left.mate
  right := A.right.mate
  cube := checkerboardSourceCube_mate (source a).matrix (source b).matrix _ _ A.cube

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
