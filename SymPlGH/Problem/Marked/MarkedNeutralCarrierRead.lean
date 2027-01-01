module

public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Problem.Marked.MarkedNeutralCarrierCable
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage

/-!
# The neutral cable reads the adjoint product of a code slice

The dual turn exchanges the two carrier colours. Hermiticity at
fixed code indices and a real code chart make this exchange entrywise
conjugation. The original two field coefficients are multiplied
without conjugating either coefficient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {code host : Bool} {d : R.PortCurrent} {X D : Type} [Fintype X] [Fintype D]

local notation "Colour" => Fin l ⊕ Fin r
local notation "Site[" s "]" => (fun _ : Fin 1 => s)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)
abbrev one_markedNeutralCarrierRead (x : Colour) : Fin 1 → Colour := fun _ => x

private theorem placement_slice (pins : X ↪ (Fin 1 → Colour))
    (J : Matrix (Fin 1 → Colour) D ℂ) (W : Matrix (X × D) (D × X) ℂ)
    (a b : X) (i j : Fin 1 → Colour) :
    let K := physicalPinChart pins
    (orderedProductChart K J * W * (orderedProductChart J K)ᴴ)
        (Fin.append (pins a) j) (Fin.append i (pins b)) =
      (J * carrierCodePassageBlock W a b * Jᴴ) j i := by
  let K := physicalPinChart pins
  have out (x : X) (k : D) :
      orderedProductChart K J (Fin.append (pins a) j) (x,k) =
        if x = a then J j k else 0 := by
    change (K ⊗ₖ J) ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (pins a,j))) (x,k) = _
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    simp [K,physicalPinChart,pins.injective.eq_iff,eq_comm,ite_mul]
  have input (x : X) (k : D) :
      (orderedProductChart J K)ᴴ (k,x) (Fin.append i (pins b)) =
        if x = b then star (J i k) else 0 := by
    change star ((J ⊗ₖ K) ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (i,pins b))) (k,x)) = _
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    have atPin : K (pins b) x = if x = b then 1 else 0 := by
      change (if pins b = pins x then (1 : ℂ) else 0) = _
      by_cases same : x = b
      · subst x
        simp
      · rw [ite_eq_right (fun e => same (pins.injective e).symm), ite_eq_right same]
    rw [atPin]
    split <;> simp
  have mid (k : D) (x : X) :
      (orderedProductChart K J * W) (Fin.append (pins a) j) (k,x) =
        (J * carrierCodePassageBlock W a x) j k := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,out,ite_mul,zero_mul,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,carrierCodePassageBlock,
      Matrix.submatrix_apply]
  change (orderedProductChart K J * W * (orderedProductChart J K)ᴴ)
    (Fin.append (pins a) j) (Fin.append i (pins b)) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,input,mid,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.conjTranspose_apply]

omit [Fintype X] in
private theorem conjugate_slice (J : Matrix (Fin 1 → Colour) D ℂ)
    (real : ∀ x i, star (J x i) = J x i) (T : Matrix (X × D) (D × X) ℂ)
    (hermitian : ∀ i j, (passageBlock T j i).IsHermitian) (a b : X) :
    J * carrierCodePassageBlock T b a * Jᴴ =
      (J * carrierCodePassageBlock T a b * Jᴴ).map (starRingEnd ℂ) := by
  have compared : carrierCodePassageBlock T b a =
      (carrierCodePassageBlock T a b).map (starRingEnd ℂ) := by
    ext j i
    have mate : (passageBlock T j i)ᴴ = passageBlock T j i := hermitian i j
    exact (congrFun (congrFun mate b) a).symm
  have jReal : J.map (starRingEnd ℂ) = J := by ext x i; exact real x i
  have mateReal : Jᴴ.map (starRingEnd ℂ) = Jᴴ := by
    ext i x
    change star (star (J x i)) = star (J x i)
    rw [star_star,real]
  rw [Matrix.map_mul,Matrix.map_mul,jReal,mateReal,compared]

private theorem sum_code_slots (V : (Fin 1 → Colour) → ℂ) :
    (∑ k : Colour, V (one_markedNeutralCarrierRead k)) = ∑ x : Fin 1 → Colour, V x :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) Colour).symm _ _ (fun _ => rfl)

/-- At the numbered carrier pins, the two actual rails read the
neutral slice on the original code chart. -/
theorem neutralCarrierCable_read
    (G : MarkedRectangularOperator R ![code,host] ![host,code] ![0,d] ![d,0])
    (minus : MarkedRectangularOperator R Site[host] Site[host] Current[d] Current[d])
    (plus : MarkedRectangularOperator R Site[host] Site[host] Current[-d] Current[-d])
    (read : P.field.K →+* ℂ) (f : X ↪ Colour) (typed : ∀ a, shoreSide (f a) = host)
    (J : Matrix (Fin 1 → Colour) D ℂ) (real : ∀ x i, star (J x i) = J x i)
    [DecidableEq D] (jIso : Jᴴ * J = 1) (T : Matrix (X × D) (D × X) ℂ)
    (hermitian : ∀ i j, (passageBlock T j i).IsHermitian) (s m p : P.field.K)
    (readG : let K := physicalPinChart (singleHostNumbering f)
      G.table.map read = read s • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (readMinus : ∀ y x : Colour, minus.table (one_markedNeutralCarrierRead y) (one_markedNeutralCarrierRead x) =
      if y = x ∧ shoreSide y = host then m else 0)
    (readPlus : ∀ y x : Colour, plus.table (one_markedNeutralCarrierRead y) (one_markedNeutralCarrierRead x) =
      if y = x ∧ shoreSide x = host then p else 0)
    (a b : X) (i j : Colour) :
    read ((G.neutralCarrierCable minus plus).table ![f a,j] ![i,f b]) =
      read ((m*p)*s^2) * (J * carrierCodePassageBlock (neutralCodePassage T) a b * Jᴴ) (one_markedNeutralCarrierRead j) (one_markedNeutralCarrierRead i) := by
  let A (x y : X) := J * carrierCodePassageBlock T x y * Jᴴ
  have entries (x y : X) (u v : Colour) :
      read (G.table ![f x,v] ![u,f y]) = read s * A x y (one_markedNeutralCarrierRead v) (one_markedNeutralCarrierRead u) := by
    have entry := congrFun (congrFun readG (![f x,v] : Fin 2 → Colour)) (![u,f y] : Fin 2 → Colour)
    have out : Fin.append (singleHostNumbering f x) (one_markedNeutralCarrierRead v) = ![f x,v] := by
      funext n
      fin_cases n <;> rfl
    have input : Fin.append (one_markedNeutralCarrierRead u) (singleHostNumbering f y) = ![u,f y] := by
      funext n
      fin_cases n <;> rfl
    rw [← out,← input] at entry ⊢
    simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,placement_slice] using entry
  rw [neutralCarrierCable_table,carrierCable_table_of_equalities G minus plus m p readMinus readPlus
    i (f b) (f b) (f a) (f a) j (typed a) (typed b),map_mul,map_sum]
  simp only [map_mul,entries,map_pow]
  have reorder (k : Colour) :
      (read s * A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead i)) * (read s * A b a (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead j)) =
        (read s)^2 * (star (A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead j)) * A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead i)) := by
    have flip := congrFun (congrFun (conjugate_slice J real T hermitian a b) (one_markedNeutralCarrierRead k)) (one_markedNeutralCarrierRead j)
    change A b a (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead j) = star (A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead j)) at flip
    rw [flip]
    ring
  simp_rw [reorder]
  have expandSum : (∑ k : Colour, star (A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead j)) * A a b (one_markedNeutralCarrierRead k) (one_markedNeutralCarrierRead i)) =
      ∑ x : Fin 1 → Colour, star (A a b x (one_markedNeutralCarrierRead j)) * A a b x (one_markedNeutralCarrierRead i) :=
    sum_code_slots (fun x => star (A a b x (one_markedNeutralCarrierRead j)) * A a b x (one_markedNeutralCarrierRead i))
  rw [← Finset.mul_sum,expandSum]
  have norm : (A a b)ᴴ * A a b = J * carrierCodePassageBlock (neutralCodePassage T) a b * Jᴴ := by
    let B := carrierCodePassageBlock T a b
    change (J * B * Jᴴ)ᴴ * (J * B * Jᴴ) = J * (Bᴴ * B) * Jᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = J * (Bᴴ * ((Jᴴ * J) * (B * Jᴴ))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [jIso,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have collect : (∑ x : Fin 1 → Colour, star (A a b x (one_markedNeutralCarrierRead j)) * A a b x (one_markedNeutralCarrierRead i)) =
      ((A a b)ᴴ * A a b) (one_markedNeutralCarrierRead j) (one_markedNeutralCarrierRead i) := by
    rw [Matrix.mul_apply]
    rfl
  rw [collect,norm]
  ring

/-- Numbering the carrier and reading every code pin recovers the
full table on the two original cuts. -/
theorem table_map_numberedCarrierSlices {p u : Fin 2 → R.PortCurrent}
    (G : MarkedRectangularOperator R ![code,host] ![host,code] p u)
    (read : P.field.K →+* ℂ) (f : X ↪ Colour)
    (complete : ∀ x, (∀ i, shoreSide (x i) = host) → x ∈ Set.range (singleHostNumbering f))
    (J : Matrix (Fin 1 → Colour) D ℂ) (T : Matrix (X × D) (D × X) ℂ) (s : P.field.K)
    (entries : ∀ (a b : X) (i j : Colour), read (G.table ![f a,j] ![i,f b]) =
      read s * (J * carrierCodePassageBlock T a b * Jᴴ) (one_markedNeutralCarrierRead j) (one_markedNeutralCarrierRead i)) :
    let K := physicalPinChart (singleHostNumbering f)
    G.table.map read = read s • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ) := by
  let pins := singleHostNumbering f
  let K := physicalPinChart pins
  let C := Fin 1 → Colour
  let all : C ↪ C := Function.Embedding.refl C
  let source := returnAppendPins all pins
  let target := returnAppendPins pins all
  let I : Matrix X X ℂ := 1
  let A := J ⊗ₖ I
  let B := I ⊗ₖ J
  have allChart : physicalPinChart all = (1 : Matrix C C ℂ) := by
    ext x i
    change (if x = i then (1 : ℂ) else 0) = _
    rw [Matrix.one_apply]
  have out : orderedProductChart K J = physicalPinChart target * B := by
    simpa only [I,allChart,Matrix.one_mul,Matrix.mul_one] using orderedProductChart_numbered pins all I J
  have input : orderedProductChart J K = physicalPinChart source * A := by
    simpa only [I,allChart,Matrix.one_mul,Matrix.mul_one] using orderedProductChart_numbered all pins J I
  have inWord : Fin.append (Site[code]) (Site[host]) = (![code,host] : Fin 2 → Bool) := by
    funext i
    fin_cases i <;> rfl
  have outWord : Fin.append (Site[host]) (Site[code]) = (![host,code] : Fin 2 → Bool) := by
    funext i
    fin_cases i <;> rfl
  have allComplete (x : C) (_ : ∀ i, shoreSide (x i) = code) : x ∈ Set.range all := ⟨x,rfl⟩
  have inComplete : ∀ x, (∀ i, shoreSide (x i) = (![code,host] : Fin 2 → Bool) i) → x ∈ Set.range source := by
    simpa only [inWord] using returnAppendPins_complete all pins allComplete complete
  have outComplete : ∀ y, (∀ i, shoreSide (y i) = (![host,code] : Fin 2 → Bool) i) → y ∈ Set.range target := by
    simpa only [outWord] using returnAppendPins_complete pins all complete allComplete
  have cutRead : (G.table.submatrix target source).map read = read s •
      (orderedProductChart K J * T * (orderedProductChart J K)ᴴ).submatrix target source := by
    ext ⟨a,j⟩ ⟨i,b⟩
    change read (G.table (Fin.append (pins a) j) (Fin.append i (pins b))) =
      read s * (orderedProductChart K J * T * (orderedProductChart J K)ᴴ)
        (Fin.append (pins a) j) (Fin.append i (pins b))
    rw [placement_slice]
    have left : Fin.append (pins a) j = ![f a,j 0] := by
      funext k
      fin_cases k <;> rfl
    have right : Fin.append i (pins b) = ![i 0,f b] := by
      funext k
      fin_cases k <;> rfl
    have pinJ : one_markedNeutralCarrierRead (j 0) = j := funext (fun k => congrArg j (Fin.eq_zero k).symm)
    have pinI : one_markedNeutralCarrierRead (i 0) = i := funext (fun k => congrArg i (Fin.eq_zero k).symm)
    rw [left,right]
    simpa only [pinJ,pinI] using entries a b (i 0) (j 0)
  have chartRead (E : C × X ↪ (Fin 2 → Colour)) (J₀ : Matrix (C × X) (D × X) ℂ) :
      (physicalPinChart E * J₀).submatrix E id = J₀ := by
    rw [Matrix.submatrix_mul _ _ E id id Function.bijective_id,physicalPinChart_read,
      Matrix.submatrix_id_id,Matrix.one_mul]
  have targetRead : (physicalPinChart target * B).submatrix target id = B := by
    rw [Matrix.submatrix_mul _ _ target id id Function.bijective_id,physicalPinChart_read,
      Matrix.submatrix_id_id,Matrix.one_mul]
  rw [out,input,Matrix.submatrix_mul _ _ target id source Function.bijective_id,
    Matrix.submatrix_mul _ _ target id id Function.bijective_id,targetRead,
    ← Matrix.conjTranspose_submatrix, chartRead source A] at cutRead
  have full := G.table_map_numberedSupport source target inComplete outComplete read (B*T*Aᴴ) s cutRead
  change G.table.map read = read s • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ)
  rw [full,out,input,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
