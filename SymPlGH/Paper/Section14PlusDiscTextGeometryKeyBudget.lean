module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyGrowth

/-!
# A polynomial budget for the detached tree fold

The word program bound `W` controls the first two counters. The step
bound `B` is applied once for the prefixes and once for the output.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

def dTBill (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + n * (100 * (W n + 1))

def dJBill (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + n * (100 * (dTBill W n + 1))

def dSmallBill (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  dTBill W n + n + dJBill W n + 10

def dHeadBill (B : ℕ → ℕ) (n k : ℕ) : ℕ :=
  B (1000 * (2 * (k + 1) + 10) + n)

def dPreBill (W B : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + n * (100 * (dHeadBill B n (dSmallBill W n) + 1))

def dFullBill (W B : ℕ → ℕ) (n : ℕ) : ℕ :=
  dSmallBill W n + dPreBill W B n

def dOutBill (W B : ℕ → ℕ) (n : ℕ) : ℕ :=
  10 + n * (100 * (dHeadBill B n (dFullBill W B n) + 1))

def dBill (W B : ℕ → ℕ) (n : ℕ) : ℕ :=
  1000 * ((n + 1 + 1) * (dFullBill W B n + 1) + dOutBill W B n + 1)

/-- Polynomial bounds on the word program and on one step suffice for the entire budget. -/
theorem dPoly_bill {W B : ℕ → ℕ} (hW : dPoly W) (hB : dPoly B) :
    dPoly (fun n => dBill W B (4 * (n + 1))) := by
  have hrep {f : ℕ → ℕ} (hf : dPoly f) : dPoly (fun n => n * (100 * (f n + 1))) :=
    dPoly_id.mul ((dPoly_const 100).mul (hf.add (dPoly_const 1)))
  have hhead {f : ℕ → ℕ} (hf : dPoly f) : dPoly (fun n => dHeadBill B n (f n)) := by
    have hin := ((dPoly_const 2).mul (hf.add (dPoly_const 1))).add (dPoly_const 10)
    exact hB.comp (((dPoly_const 1000).mul hin).add dPoly_id)
  have ht : dPoly (dTBill W) := dPoly_id.add (hrep hW)
  have hj : dPoly (dJBill W) := dPoly_id.add (hrep ht)
  have hs : dPoly (dSmallBill W) := ((ht.add dPoly_id).add hj).add (dPoly_const 10)
  have hp : dPoly (dPreBill W B) := dPoly_id.add (hrep (hhead hs))
  have hf : dPoly (dFullBill W B) := hs.add hp
  have ho : dPoly (dOutBill W B) := (dPoly_const 10).add (hrep (hhead hf))
  have hstack := ((dPoly_id.add (dPoly_const 1)).add (dPoly_const 1)).mul (hf.add (dPoly_const 1))
  have hall : dPoly (dBill W B) := (dPoly_const 1000).mul ((hstack.add ho).add (dPoly_const 1))
  exact hall.comp ((dPoly_const 4).mul (dPoly_id.add (dPoly_const 1)))

end SymPlGH.Paper.Section14Composite
