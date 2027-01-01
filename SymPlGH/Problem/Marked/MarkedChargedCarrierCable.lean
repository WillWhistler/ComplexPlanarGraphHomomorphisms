module

public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# A code through a carrier and its opposite

The same two-rail composition works for either host shore. The
charge at the untouched rail fixes its equality wire, and the dual
turn uses the original passage with its incidences and marks intact.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {code host : Bool} {d : R.PortCurrent}
  (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])

local notation "Colour" => Fin l ⊕ Fin r
local notation "Site[" s "]" => (fun _ : Fin 1 => s)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)

variable (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
  (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d])

def carrierCableFirst :
    MarkedRectangularOperator R ![code,host,host] ![host,code,host]
      ![0,d,-d] ![d,0,-d] := by
  refine (G.parallel plus).castWordsAndCurrents ?_ ?_ ?_ ?_
  all_goals funext p; fin_cases p <;> rfl

def carrierCableSecond :
    MarkedRectangularOperator R ![host,code,host] ![host,host,code]
      ![d,0,-d] ![d,-d,0] := by
  refine (minus.parallel G.dualTranspose).castWordsAndCurrents ?_ ?_ ?_ ?_
  all_goals funext p; fin_cases p <;> first | rfl | exact neg_zero

/-- Two placed equality wires hold the opposite currents while the
original code crosses the carrier and its dual. The code wire is neutral and can be on either shore. -/
def carrierCable :
    MarkedRectangularOperator R ![code,host,host] ![host,host,code]
      ![0,d,-d] ![d,-d,0] :=
  (G.carrierCableFirst plus).series (G.carrierCableSecond minus)

/-- The ordered assignment of a single carrier site. -/
def MarkedChargedCarrierCable.onePins (x : Colour) : Fin 1 → Colour := fun _ => x
open MarkedChargedCarrierCable

private theorem append_two_one (x y z : Colour) :
    Fin.append (![x,y] : Fin 2 → Colour) (onePins z) = ![x,y,z] := by
  funext p
  fin_cases p <;> rfl

private theorem append_one_two (x y z : Colour) :
    Fin.append (onePins x) (![y,z] : Fin 2 → Colour) = ![x,y,z] := by
  funext p
  fin_cases p <;> rfl

private theorem reverse_two (x y : Colour) :
    (![x,y] : Fin 2 → Colour) ∘ Fin.rev = ![y,x] := by
  funext p
  fin_cases p <;> rfl

private theorem carrierCableFirst_table (i b c x k y : Colour) :
    (G.carrierCableFirst plus).table ![x,k,y] ![i,b,c] =
      G.table ![x,k] ![i,b] * plus.table (onePins y) (onePins c) := by
  rw [carrierCableFirst,table_castWordsAndCurrents]
  simpa only [append_two_one] using table_parallel G plus ![i,b] (onePins c) ![x,k] (onePins y)

private theorem carrierCableSecond_table (x k y a f j : Colour) :
    (G.carrierCableSecond minus).table ![a,f,j] ![x,k,y] =
      minus.table (onePins a) (onePins x) * G.table ![y,k] ![j,f] := by
  rw [carrierCableSecond,table_castWordsAndCurrents]
  have read := table_parallel minus G.dualTranspose (onePins x) ![k,y] (onePins a) ![f,j]
  rw [append_one_two,append_one_two] at read
  have dual := G.table_dualTranspose ![j,f] ![y,k]
  rw [reverse_two,reverse_two] at dual
  exact read.trans (congrArg (minus.table (onePins a) (onePins x) * ·) dual)

private def triplePins : Colour × Colour × Colour ≃ (Fin 3 → Colour) where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv x := rfl
  right_inv f := by funext p; fin_cases p <;> rfl

/-- The existing equality wires fix the two host sites. The
literal cable sums only the joined neutral probe. -/
theorem carrierCable_table_of_equalities
    (minusScale plusScale : P.field.K)
    (minusRead : ∀ y x : Colour, minus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide y = host then minusScale else 0)
    (plusRead : ∀ y x : Colour, plus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = host then plusScale else 0)
    (i b c a f j : Colour) (onA : shoreSide a = host) (onC : shoreSide c = host) :
    (G.carrierCable minus plus).table ![a,f,j] ![i,b,c] =
      (minusScale * plusScale) * ∑ k : Colour,
        G.table ![a,k] ![i,b] *
          G.table ![c,k] ![j,f] := by
  rw [carrierCable,table_series,Matrix.mul_apply,← Equiv.sum_comp (triplePins (l := l) (r := r))]
  simp only [Fintype.sum_prod_type]
  let term (x k y : Colour) := (G.carrierCableSecond minus).table ![a,f,j] ![x,k,y] *
    (G.carrierCableFirst plus).table ![x,k,y] ![i,b,c]
  change (∑ x, ∑ k, ∑ y, term x k y) = _
  have left (x : Colour) : minus.table (onePins a) (onePins x) =
      if a = x then minusScale else 0 := by
    simpa only [onA,true_and,and_true] using minusRead a x
  have right (y : Colour) : plus.table (onePins y) (onePins c) =
      if y = c then plusScale else 0 := by
    simpa only [onC,true_and,and_true] using plusRead y c
  simp only [term,G.carrierCableFirst_table plus,G.carrierCableSecond_table minus,left,right]
  rw [Finset.sum_eq_single (a : Colour)]
  · rw [ite_eq_left (Eq.refl (a : Colour)),Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single (c : Colour)]
    · rw [ite_eq_left (Eq.refl (c : Colour))]
      ring
    · intro y _ off
      simp [off]
    · simp
  · intro x _ off
    simp [Ne.symm off]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
