module

public import SymPlGH.Problem.Marked.MarkedSuccessiveProbePlacement
public import SymPlGH.Problem.Native.NativePhysicalHostChart
public import SymPlGH.Core.MixedProbeCableSuccessive

/-!
# Read a mixed passage in the original supported charts

At fixed physical host colours each passage is a probe matrix.
The selected host cuts retain the actual colour numbering. The
probe chart is used once at the seam and its dual is used at
the turned passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

/-- The probe action at one fixed pair of input and output host
assignments. -/
def probeHostSlice (M : Matrix (I×D) (D×I) ℂ) (u x : I) : Matrix D D ℂ :=
  Matrix.of fun j i => M (u,j) (i,x)

/-- Fixing the numbered host pins in a supported passage leaves
its selected probe slice, in the same isometric probe chart. -/
theorem orderedProbeChart_read
    (pins : I ↪ (Fin a → Colour)) (J : Matrix (Fin b → Colour) D ℂ)
    (M : Matrix (I×D) (D×I) ℂ) (u x : I) (p q : Fin b → Colour) :
    (orderedProductChart (physicalPinChart pins) J * M *
      (orderedProductChart J (physicalPinChart pins))ᴴ) (Fin.append (pins u) q) (Fin.append p (pins x)) =
      (J * probeHostSlice M u x * Jᴴ) q p := by
  let L := orderedProductChart (physicalPinChart pins) J
  let S := orderedProductChart J (physicalPinChart pins)
  have target (i : I) (j : D) : L (Fin.append (pins u) q) (i,j) = if u = i then J q j else 0 := by
    unfold L orderedProductChart
    change ((physicalPinChart pins) ⊗ₖ J) ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (pins u,q))) (i,j) = _
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    simp only [physicalPinChart,Matrix.of_apply,pins.injective.eq_iff,ite_mul,one_mul,zero_mul]
  have source (i : I) (j : D) : Sᴴ (j,i) (Fin.append p (pins x)) = if x = i then star (J p j) else 0 := by
    unfold S orderedProductChart
    rw [Matrix.conjTranspose_apply]
    change star ((J ⊗ₖ (physicalPinChart pins)) ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (p,pins x))) (j,i)) = _
    rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
    by_cases same : x = i <;>
      simp [physicalPinChart,pins.injective.eq_iff,same]
  have input (i : I) (j : D) : (M*Sᴴ) (i,j) (Fin.append p (pins x)) =
      ∑ k : D, M (i,j) (k,x) * star (J p k) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [source,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change (L*M*Sᴴ) (Fin.append (pins u) q) (Fin.append p (pins x)) = _
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [target,ite_mul,zero_mul]
  rw [Finset.sum_eq_single u]
  · rw [Matrix.mul_assoc J]
    simp only [ite_true,input,probeHostSlice,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  · intro i _ off
    simp [Ne.symm off]
  · simp

omit [Fintype I] [DecidableEq I] in
private theorem mixedProbeSlice_product [DecidableEq D]
    (A B : Matrix (I×D) (D×I) ℂ) (u v x y : I) :
    probeHostSlice (mixedProbePassage A B) (u,v) (x,y) =
      probeHostSlice (oppositeProbePassage B) v y * probeHostSlice A u x := by
  ext j i
  change mixedProbePassage A B ((u,v),j) (i,(x,y)) = _
  rw [mixedProbePassage_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change A (u,k) (i,x) * B (y,k) (j,v) = B (y,k) (j,v) * A (u,k) (i,x)
  exact mul_comm _ _

/-- Reversing the ordered dual probe word conjugates its basis
coefficients. After the literal turn, the original probe chart
appears on the two retained cuts. -/
def reverseDualProbeChart (J : Matrix (Fin b → Colour) D ℂ) : Matrix (Fin b → Colour) D ℂ :=
  Matrix.of fun p i => star (J (p ∘ Fin.rev) i)

omit [Fintype D] in
private theorem reverseDualProbeChart_read
    (J : Matrix (Fin b → Colour) D ℂ) (p : Fin b → Colour) (i : D) :
    reverseDualProbeChart J (p ∘ Fin.rev) i = star (J p i) := by
  change star (J ((p ∘ Fin.rev) ∘ Fin.rev) i) = _
  have same : (p ∘ Fin.rev) ∘ Fin.rev = p := by
    funext k
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [same]

omit [Fintype I] [DecidableEq I] in
private theorem turn_probe_host_slice
    (J : Matrix (Fin b → Colour) D ℂ) (B : Matrix (I×D) (D×I) ℂ)
    (v y : I) (p q : Fin b → Colour) :
    (reverseDualProbeChart J * probeHostSlice B y v * (reverseDualProbeChart J)ᴴ) (p ∘ Fin.rev) (q ∘ Fin.rev) =
      (J * probeHostSlice (oppositeProbePassage B) v y * Jᴴ) q p := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,probeHostSlice,Matrix.of_apply,
    reverseDualProbeChart_read,star_star,oppositeProbePassage,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = J q j * B (y,i) (j,v) * star (J p i)
  ring


variable {side : Bool} {probe : Fin b → Bool} [DecidableEq D]

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site

/-- The one-site host numbering lists exactly its physical
colours as assignments to the singleton site. -/
def singleHostNumbering (colour : I ↪ Colour) : I ↪ (Fin 1 → Colour) where
  toFun i _ := colour i
  inj' := by
    intro i j h
    exact colour.injective (congrFun h 0)

variable (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)

local notation "sitePins" => singleHostNumbering colour
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "Jdual" => reverseDualProbeChart J

/-- The actual dual turn followed by the physical series seam
reads the complete mixed coefficient on every numbered host
assignment. The two straight rails contribute their squares. -/
theorem exists_placedMixedProbe_onHost
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) 0 0)
    (embed : P.field.K →+* ℂ) (t sA sB : P.field.K)
    (wireOut : ∀ i (x : Fin 1 → Colour), wire.table (sitePins i) x = if x = sitePins i then t else 0)
    (wireIn : ∀ i (x : Fin 1 → Colour), wire.table x (sitePins i) = if x = sitePins i then t else 0)
    (readA : G.table.map embed = embed sA •
      (orderedProductChart S J * A * (orderedProductChart J S)ᴴ))
    (readB : H.table.map embed = embed sB •
      (orderedProductChart S Jdual * B * (orderedProductChart Jdual S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
      ∀ u v x y : I, ∀ p q : Fin b → Colour,
        embed (L.table (Fin.append (Fin.append (sitePins u) (sitePins v)) q)
          (Fin.append p (Fin.append (sitePins x) (sitePins y)))) =
      embed (t^2 * sA * sB) * (J * probeHostSlice (mixedProbePassage A B) (u,v) (x,y) * Jᴴ) q p := by
  obtain ⟨O,turned⟩ := H.exists_oppositeProbePlacement
  refine ⟨placedSuccessiveProbe wire G O,?_⟩
  intro u v x y p q
  let X := probeHostSlice A u x
  let Y := probeHostSlice (oppositeProbePassage B) v y
  have aEntry (k : Fin b → Colour) : embed (G.table (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) =
      embed sA * (J*X*Jᴴ) k p := by
    have read := congrArg (fun T : Matrix (Fin (1+b) → Colour) (Fin (b+1) → Colour) ℂ =>
      T (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) readA
    exact read.trans (congrArg (embed sA * ·) (orderedProbeChart_read sitePins J A u x p k))
  have bEntry (k : Fin b → Colour) : embed (O.table (Fin.append (sitePins v) q) (Fin.append k (sitePins y))) =
      embed sB * (J*Y*Jᴴ) q k := by
    rw [turned]
    have read := congrArg (fun T : Matrix (Fin (1+b) → Colour) (Fin (b+1) → Colour) ℂ =>
      T (Fin.append (sitePins y) (k ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) (sitePins v))) readB
    refine read.trans ?_
    rw [Matrix.smul_apply,smul_eq_mul,orderedProbeChart_read,turn_probe_host_slice]
  rw [placedSuccessiveProbe_table]
  simp only [wireOut,wireIn,map_sum,map_mul]
  rw [Finset.sum_eq_single (sitePins u)]
  · simp only [ite_true]
    have collapsed (k : Fin b → Colour) :
        (∑ j : Fin 1 → Colour,
          (embed t * embed (O.table (Fin.append (sitePins v) q) (Fin.append k j))) *
            (embed (G.table (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) *
              embed (if j = sitePins y then t else 0))) =
        (embed t * (embed sB * (J*Y*Jᴴ) q k)) * ((embed sA * (J*X*Jᴴ) k p) * embed t) := by
      rw [Finset.sum_eq_single (sitePins y)]
      · simp only [ite_true,aEntry,bEntry]
      · intro j _ off
        simp [off]
      · simp
    simp only [collapsed]
    have fused : (J*Y*Jᴴ) * (J*X*Jᴴ) = J*(Y*X)*Jᴴ := by
      calc
        _ = J*Y*(Jᴴ*J)*X*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [jIso,Matrix.mul_one,Matrix.mul_assoc J]
    have total : (∑ k, (J*Y*Jᴴ) q k * (J*X*Jᴴ) k p) =
        (J * probeHostSlice (mixedProbePassage A B) (u,v) (x,y) * Jᴴ) q p := by
      rw [← Matrix.mul_apply,fused,mixedProbeSlice_product]
    rw [← total, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_pow]
    ring
  · intro i _ off
    simp [off]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
