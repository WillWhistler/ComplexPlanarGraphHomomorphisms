module

public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart

/-!
# Reassociation of a paid input word

The three cuts keep every original port and current. Only their
grouping changes, along with the same ordered coordinate
association in the column index of the paid matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {out : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin d → R.PortCurrent}

theorem NativePacketInputAssociation.appendRight {S : Type} (x : Fin a → S) (y : Fin b → S) (z : Fin c → S) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl
open NativePacketInputAssociation

/-- Reindex the input of a packet. -/
def reindexInput {m n : ℕ} {left : Fin m → Bool} {right : Fin n → Bool}
    {j : Fin m → R.PortCurrent} {k : Fin n → R.PortCurrent}
    (G : MarkedRectangularOperator R left out j t) (length : n = m)
    (typed : left ∘ Fin.cast length = right) (current : j ∘ Fin.cast length = k) :
    MarkedRectangularOperator R right out k t := by
  subst n
  have sameWord : left = right := typed
  have sameCurrent : j = k := current
  subst right k
  exact G

/-- Reindexing the input side of a marked rectangular operator along an equality of arities leaves
    its table unchanged up to recasting the input word. -/
theorem table_reindexInput {m n : ℕ} {left : Fin m → Bool} {right : Fin n → Bool}
    {j : Fin m → R.PortCurrent} {k : Fin n → R.PortCurrent}
    (G : MarkedRectangularOperator R left out j t) (length : n = m)
    (typed : left ∘ Fin.cast length = right) (current : j ∘ Fin.cast length = k)
    (y : Fin d → Fin l ⊕ Fin r) (x : Fin n → Fin l ⊕ Fin r) :
    (G.reindexInput length typed current).table y x = G.table y (x ∘ Fin.cast length.symm) := by
  subst n
  have sameWord : left = right := typed
  have sameCurrent : j = k := current
  subst right k
  rfl

/-- Rebracket the original input intervals without a crossing. -/
def regroupInputRight
    (G : MarkedRectangularOperator R (Fin.append (Fin.append u v) w) out
      (Fin.append (Fin.append p q) s) t) :
    MarkedRectangularOperator R (Fin.append u (Fin.append v w)) out
      (Fin.append p (Fin.append q s)) t :=
  G.reindexInput (Nat.add_assoc a b c).symm (appendRight u v w) (appendRight p q s)

/-- Regrouping the input to the right recasts the input of the table. -/
theorem table_regroupInputRight
    (G : MarkedRectangularOperator R (Fin.append (Fin.append u v) w) out
      (Fin.append (Fin.append p q) s) t) (y : Fin d → Fin l ⊕ Fin r) (x : Fin (a+(b+c)) → Fin l ⊕ Fin r) :
    G.regroupInputRight.table y x = G.table y (x ∘ Fin.cast (Nat.add_assoc a b c)) :=
  G.table_reindexInput _ _ _ _ _

/-- Recover the left grouping at the same original input seams. -/
def regroupInputLeft
    (G : MarkedRectangularOperator R (Fin.append u (Fin.append v w)) out
      (Fin.append p (Fin.append q s)) t) :
    MarkedRectangularOperator R (Fin.append (Fin.append u v) w) out
      (Fin.append (Fin.append p q) s) t :=
  G.reindexInput (Nat.add_assoc a b c) (Fin.append_assoc u v w).symm (Fin.append_assoc p q s).symm

/-- Regrouping the input to the left recasts the input of the table. -/
theorem table_regroupInputLeft
    (G : MarkedRectangularOperator R (Fin.append u (Fin.append v w)) out
      (Fin.append p (Fin.append q s)) t) (y : Fin d → Fin l ⊕ Fin r) (x : Fin ((a+b)+c) → Fin l ⊕ Fin r) :
    G.regroupInputLeft.table y x = G.table y (x ∘ Fin.cast (Nat.add_assoc a b c).symm) :=
  G.table_reindexInput _ _ _ _ _

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {out : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin d → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
  {C : NativePacketCut R embed w s Z} {T : NativePacketCut R embed out t I}

/-- Change the grouping of a paid input without modifying its
coefficient or choosing a new occupied chart. -/
def associateInputRight {f : Matrix I ((X × Y) × Z) ℂ} (F : ((A.tensor B).tensor C).PaidMap T f) :
    (A.tensor (B.tensor C)).PaidMap T (f.submatrix id (Equiv.prodAssoc X Y Z).symm) where
  placed := F.placed.regroupInputRight
  scale := F.scale
  read := by
    let cols := fun x : Fin (a+(b+c)) → Fin l ⊕ Fin r => x ∘ Fin.cast (Nat.add_assoc a b c)
    let e := (Equiv.prodAssoc X Y Z).symm
    let J := ((A.tensor B).tensor C).chart
    let L := (A.tensor (B.tensor C)).chart
    have marks : F.placed.regroupInputRight.table.map embed = (F.placed.table.map embed).submatrix id cols := by
      ext y x
      exact congrArg embed (F.placed.table_regroupInputRight y x)
    have coefficient : ((A.tensor B).tensor C).multiplier T F.scale =
        (A.tensor (B.tensor C)).multiplier T F.scale := by
      simp only [NativePacketCut.multiplier,NativePacketCut.tensor,mul_assoc]
    rw [marks,F.read,coefficient]
    have chart : J.submatrix cols e = L := orderedProductChart_assocRight A.chart B.chart C.chart
    have product : (T.chart * f * Jᴴ).submatrix id cols = T.chart * f.submatrix id e * Lᴴ := by
      rw [← Matrix.submatrix_mul_equiv (T.chart * f) Jᴴ id e cols,
        ← Matrix.conjTranspose_submatrix,chart,
        Matrix.submatrix_mul _ _ id id e Function.bijective_id,Matrix.submatrix_id_id]
    exact congrArg ((A.tensor (B.tensor C)).multiplier T F.scale • ·) product

/-- Restore left grouping on the same paid input. -/
def associateInputLeft {f : Matrix I (X × (Y × Z)) ℂ} (F : (A.tensor (B.tensor C)).PaidMap T f) :
    ((A.tensor B).tensor C).PaidMap T (f.submatrix id (Equiv.prodAssoc X Y Z)) where
  placed := F.placed.regroupInputLeft
  scale := F.scale
  read := by
    let cols := fun x : Fin ((a+b)+c) → Fin l ⊕ Fin r => x ∘ Fin.cast (Nat.add_assoc a b c).symm
    let e := (Equiv.prodAssoc X Y Z)
    let J := (A.tensor (B.tensor C)).chart
    let L := ((A.tensor B).tensor C).chart
    have marks : F.placed.regroupInputLeft.table.map embed = (F.placed.table.map embed).submatrix id cols := by
      ext y x
      exact congrArg embed (F.placed.table_regroupInputLeft y x)
    have coefficient : (A.tensor (B.tensor C)).multiplier T F.scale =
        ((A.tensor B).tensor C).multiplier T F.scale := by
      simp only [NativePacketCut.multiplier,NativePacketCut.tensor,mul_assoc]
    rw [marks,F.read,coefficient]
    have chart : J.submatrix cols e = L := orderedProductChart_assocLeft A.chart B.chart C.chart
    have product : (T.chart * f * Jᴴ).submatrix id cols = T.chart * f.submatrix id e * Lᴴ := by
      rw [← Matrix.submatrix_mul_equiv (T.chart * f) Jᴴ id e cols,
        ← Matrix.conjTranspose_submatrix,chart,
        Matrix.submatrix_mul _ _ id id e Function.bijective_id,Matrix.submatrix_id_id]
    exact congrArg (((A.tensor B).tensor C).multiplier T F.scale • ·) product

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
