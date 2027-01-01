module

public import SymPlGH.Problem.Native.NativeChannelChoiProjection
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# Matrix multiplication on the native two-site host

Keep the outer sites as equality lines and bend the middle
two into an equality cap. The three pieces are placed side
by side on the original neutral shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Reindex the same physical cuts by equal shore and current words. -/
def castWordsAndCurrents {n m : ℕ}
    {u u' : Fin n → Bool} {v v' : Fin m → Bool}
    {p p' : Fin n → R.PortCurrent} {q q' : Fin m → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (input : u = u') (output : v = v') (incoming : p = p') (outgoing : q = q') :
    MarkedRectangularOperator R u' v' p' q' :=
  outgoing ▸ incoming ▸ output ▸ input ▸ G

/-- Casting words and currents keeps the table. -/
theorem table_castWordsAndCurrents {n m : ℕ}
    {u u' : Fin n → Bool} {v v' : Fin m → Bool}
    {p p' : Fin n → R.PortCurrent} {q q' : Fin m → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (input : u = u') (output : v = v') (incoming : p = p') (outgoing : q = q') :
    (G.castWordsAndCurrents input output incoming outgoing).table = G.table := by
  subst u' v' p' q'
  rfl

variable {side : Bool}
  (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => 0) (fun _ => 0))

local notation "sites" => neutralChannelWord side
local notation "fourSites" => Fin.append sites sites

def identityCap :
    MarkedRectangularOperator R sites Fin.elim0 (fun _ => 0) Fin.elim0 :=
  G.bendInput.dualTranspose.castWordsAndCurrents
    (by funext i; fin_cases i <;> rfl)
    (funext fun i => i.elim0)
    (by
      funext i
      change -(Fin.append (fun _ : Fin 1 => (0 : R.PortCurrent)) (fun _ : Fin 1 => -0) i.rev) = 0
      refine Fin.addCases (m := 1) (n := 1) (motive := fun j =>
        -(Fin.append (fun _ : Fin 1 => (0 : R.PortCurrent)) (fun _ : Fin 1 => -0) j) = 0) ?_ ?_ i.rev
      · intro j
        rw [Fin.append_left,neg_zero]
      · intro j
        rw [Fin.append_right,neg_zero,neg_zero])
    (funext fun i => i.elim0)

private theorem identityCap_table (a b : Fin l ⊕ Fin r) :
    (G.identityCap).table Fin.elim0 ![a,b] = G.table (fun _ => b) (fun _ => a) := by
  rw [identityCap,table_castWordsAndCurrents]
  let x : Fin 1 → Fin l ⊕ Fin r := fun _ => a
  let y : Fin 1 → Fin l ⊕ Fin r := fun _ => b
  have pins : (Fin.append y (x ∘ Fin.rev)) ∘ Fin.rev = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  have empty : (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) ∘ Fin.rev =
      Fin.elim0 := funext fun i => i.elim0
  rw [← pins,← empty,G.bendInput.table_dualTranspose,G.table_bendInput]

/-- Place the ordinary matrix product from a neutral identity
resource. Both exposed matrix words are in row-column order. -/
def nativeMatrixHostProduct :
    MarkedRectangularOperator R fourSites sites (fun _ => 0) (fun _ => 0) :=
  (G.parallel (G.identityCap.parallel G)).castWordsAndCurrents
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

/-- Physical pins for two adjacent matrix hosts at the input. -/
def physicalMatrixProductPins {I : Type} (colour : I ↪ (Fin l ⊕ Fin r)) :
    ((I×I)×(I×I)) ↪ (Fin (2+2) → Fin l ⊕ Fin r) where
  toFun p := Fin.append (physicalChannelNumbering colour p.1) (physicalChannelNumbering colour p.2)
  inj' := by
    intro a b h
    have eq : (physicalChannelNumbering colour a.1,physicalChannelNumbering colour a.2) =
        (physicalChannelNumbering colour b.1,physicalChannelNumbering colour b.2) :=
      (Fin.appendEquiv 2 2).injective h
    exact Prod.ext ((physicalChannelNumbering colour).injective (congrArg Prod.fst eq))
      ((physicalChannelNumbering colour).injective (congrArg Prod.snd eq))

/-- If the colour embedding covers the side, every pin tuple typed by the four sites lies in the
    range of the matrix product pins. -/
theorem physicalMatrixProductPins_complete {I : Type}
    (colour : I ↪ (Fin l ⊕ Fin r)) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (pins : Fin (2+2) → Fin l ⊕ Fin r)
    (typed : ∀ j, shoreSide (pins j) = fourSites j) :
    pins ∈ Set.range (physicalMatrixProductPins colour) := by
  obtain ⟨⟨left,right⟩,rfl⟩ := (Fin.appendEquiv 2 2).surjective pins
  have leftTyped (i : Fin 2) : shoreSide (left i) = sites i := by
    simpa only [Fin.appendEquiv_apply,Fin.append_left] using typed (Fin.castAdd 2 i)
  have rightTyped (i : Fin 2) : shoreSide (right i) = sites i := by
    simpa only [Fin.appendEquiv_apply,Fin.append_right] using typed (Fin.natAdd 2 i)
  obtain ⟨p,rfl⟩ := physicalChannelNumbering_complete colour complete left leftTyped
  obtain ⟨q,rfl⟩ := physicalChannelNumbering_complete colour complete right rightTyped
  exact ⟨(p,q),rfl⟩

variable {I : Type} [DecidableEq I] (colour : I ↪ (Fin l ⊕ Fin r))

/-- The literal cap construction reads the matrix product on the
complete physical pins, with three copies of the identity scalar. -/
theorem nativeMatrixHostProduct_table
    (s : P.field.K)
    (identity : ∀ i j : I, G.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0)
    (i j x y z w : I) :
    (G.nativeMatrixHostProduct).table (physicalChannelNumbering colour (i,j))
      (physicalMatrixProductPins colour ((x,y),(z,w))) =
        if i = x ∧ y = z ∧ j = w then s^3 else 0 := by
  rw [nativeMatrixHostProduct,table_castWordsAndCurrents]
  have input : physicalMatrixProductPins colour ((x,y),(z,w)) =
      Fin.append (fun _ : Fin 1 => colour x)
        (Fin.append ![colour y,colour z] (fun _ : Fin 1 => colour w)) := by
    funext a
    fin_cases a <;> rfl
  have output : physicalChannelNumbering colour (i,j) =
      Fin.append (fun _ : Fin 1 => colour i) (Fin.append Fin.elim0 (fun _ : Fin 1 => colour j)) := by
    funext a
    fin_cases a <;> rfl
  rw [input,output,table_parallel,table_parallel,G.identityCap_table,identity,identity,identity]
  by_cases left : i = x <;> by_cases middle : y = z <;> by_cases right : j = w <;>
    simp [left,middle,right,Ne.symm,pow_succ,mul_assoc]

/-- Pair two native neutral matrix-host operators, keeping the
current word neutral on the whole four-site cut. -/
def parallelNeutralMatrixHosts
    (A B : MarkedRectangularOperator R sites sites (fun _ => 0) (fun _ => 0)) :
    MarkedRectangularOperator R fourSites fourSites (fun _ => 0) (fun _ => 0) :=
  (A.parallel B).castWordsAndCurrents rfl rfl
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

/-- The table of two neutral matrix hosts in parallel at product pins is the product of their
    tables at the corresponding channel numberings. -/
theorem table_parallelNeutralMatrixHosts
    (A B : MarkedRectangularOperator R sites sites (fun _ => 0) (fun _ => 0))
    {I : Type} (colour : I ↪ (Fin l ⊕ Fin r)) (p q : (I×I)×(I×I)) :
    (parallelNeutralMatrixHosts A B).table
      (physicalMatrixProductPins colour p) (physicalMatrixProductPins colour q) =
    A.table (physicalChannelNumbering colour p.1) (physicalChannelNumbering colour q.1) *
      B.table (physicalChannelNumbering colour p.2) (physicalChannelNumbering colour q.2) := by
  unfold parallelNeutralMatrixHosts
  rw [table_castWordsAndCurrents]
  exact A.table_parallel B _ _ _ _

end SymPlGH.TwoSorted.MarkedRectangularOperator
