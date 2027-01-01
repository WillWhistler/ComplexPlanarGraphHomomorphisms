module

public import SymPlGH.Problem.Native.NativeAtomProbeChart
public import SymPlGH.Problem.Marked.MarkedBoundaryUnitPadding
public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.SplitExpectationUniformAtom

/-!
# The uniform atom on the original physical colours

Apply the marked code projection to two isolated vertices. This
places the common uniform atom with the original two colour pins.
Actual pointwise powers compare the moduli of its occupied entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The nonzero coefficients of a placed binary, after one
common normalization, have equal modulus under finite raw type. -/
theorem norm_eq_of_finite_binary_read {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)
    (finite : (rays R word).Finite) (embed : P.field.K →+* ℂ)
    {I : Type*} (pins : I → Fin 2 → Fin l ⊕ Fin r) (coeff : I → ℂ)
    (s : P.field.K) (live : s ≠ 0) (read : ∀ i, embed (G.tensor (pins i)) = embed s * coeff i)
    {i j : I} (first : coeff i ≠ 0) (second : coeff j ≠ 0) :
    ‖coeff i‖ = ‖coeff j‖ := by
  choose powers table using G.exists_tensor_power
  let family := Set.range (fun n => (powers n).tensor)
  have frame : (projectiveRay P.field.K '' family).Finite :=
    finite_linearRead_rays powers (LinearMap.id (R := P.field.K)) finite
  have occupied (a : I) (nonzero : coeff a ≠ 0) : G.tensor (pins a) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [read]
    exact mul_ne_zero ((map_ne_zero embed).mpr live) nonzero
  obtain ⟨n,positive,torsion⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    family frame G.tensor id 1 Nat.one_pos (fun n => (powers n).tensor) (fun n => ⟨n,rfl⟩)
    (fun n p => by simpa only [id_eq,mul_one] using table n p)
    (occupied i first) (occupied j second)
  have ratio : (embed (G.tensor (pins i)) / embed (G.tensor (pins j))) ^ n = 1 := by
    rw [← map_div₀, ← map_pow, torsion, map_one]
  have norm := Complex.norm_eq_one_of_pow_eq_one ratio positive.ne'
  rw [norm_div, read, read, norm_mul, norm_mul] at norm
  have scale : ‖embed s‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero embed).mpr live)
  have denominator : ‖embed s‖ * ‖coeff j‖ ≠ 0 :=
    mul_ne_zero scale (norm_ne_zero_iff.mpr second)
  apply mul_left_cancel₀ scale
  simpa only [one_mul] using (div_eq_iff denominator).mp norm

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

local notation "pins" => physicalChannelNumbering colour
local notation "host" => neutralChannelWord side

/-- Sew the two actual isolated input vertices to the placed
split commutant. The output keeps the original two colour pins. -/
theorem exists_nativeSplitUniformAtomPlacement [Nonempty I]
    {T : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I T)
    (placedCode : ∃ G : MarkedRectangularOperator R host host 0 0, ∃ s : P.field.K, s ≠ 0 ∧
      (G.table.submatrix pins pins).map embed = embed s • D.commutantChannel)
    (a₀ : Fin D.blockCount) (one : ∀ a, D.multiplicity a = 1)
    (line : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    ∃ G : ResidueBoundaryGadget R host, ∃ s : P.field.K, s ≠ 0 ∧
      ∀ i j, embed (G.tensor (pins (i,j))) = embed s * D.codeAtom a₀ i j := by
  let U := ResidueBoundaryGadget.unitBoundary R host
  let emptyWord : Fin 0 → Bool := fun _ => side
  have word : operatorContour emptyWord host = host := by
    funext k
    fin_cases k <;> rfl
  let state : MarkedRectangularOperator R emptyWord host 0 0 :=
    { gadget := word.symm ▸ U
      entry := fun i => i.elim0
      exit := fun i => by
        rw [ResidueBoundaryGadget.castMarkedWord_current,
          ResidueBoundaryGadget.unitBoundary_portCurrent]
        change R.CurrentNeutral (host i) (0 - 0)
        cases host i <;> simp [ResiduePalette.CurrentNeutral] }
  let x : Fin 0 → Fin l ⊕ Fin r := Fin.elim0
  let input : Unit → (Fin 0 → Fin l ⊕ Fin r) := fun _ => x
  let ones : Matrix (I × I) Unit ℂ := Matrix.of fun _ _ => 1
  have contour (p : I × I) : operatorContour x (pins p) = pins p := by
    funext k
    fin_cases k <;> rfl
  have unit (p : I × I) : state.table (pins p) x = 1 := by
    change (word.symm ▸ U : ResidueBoundaryGadget R (operatorContour emptyWord host)).tensor
      (operatorContour x (pins p)) = 1
    rw [ResidueBoundaryGadget.castMarkedWord_tensor, contour]
    apply ResidueBoundaryGadget.unitBoundary_tensor
    intro i
    fin_cases i
    · exact typed p.1
    · exact typed p.2
  obtain ⟨G,t,live,placed⟩ := placedCode
  let H := state.series G
  let _ : CharZero P.field.K := P.field.charZero
  let factor : P.field.K := (Fintype.card I : P.field.K) / (D.size a₀ : P.field.K)
  have factorLive : factor ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr (D.size_pos a₀).ne')
  refine ⟨word ▸ H.gadget,t * factor,mul_ne_zero live factorLive,?_⟩
  intro i j
  have full :
      (H.table.submatrix pins input).map embed =
        (embed t • D.commutantChannel) * ones := by
    -- The sole input is the empty colour assignment.
    rw [show H = state.series G from rfl,table_series_submatrix _ _ _ _ _
      (physicalChannelNumbering_complete colour complete),Matrix.map_mul,placed]
    congr 1
    ext p z
    simp only [Matrix.map_apply, Matrix.submatrix_apply,input,unit,map_one,ones,Matrix.of_apply]
  have printed := congrArg (fun T : Matrix (I × I) Unit ℂ => T (i,j) ()) full
  have evaluated := congrFun (D.commutantChannel_mulVec_uniformAtom a₀ one line) (i,j)
  change embed (H.table (pins (i,j)) x) =
    ((embed t • D.commutantChannel) * ones) (i,j) () at printed
  have output : H.gadget.tensor (pins (i,j)) = H.table (pins (i,j)) x := by
    change _ = H.gadget.tensor (operatorContour x (pins (i,j)))
    rw [contour]
  have applyOnes : (D.commutantChannel * ones) (i,j) () =
      (D.commutantChannel *ᵥ (1 : I × I → ℂ)) (i,j) := rfl
  have atom : (D.commutantChannel *ᵥ (1 : I × I → ℂ)) (i,j) =
      embed factor * D.codeAtom a₀ i j := by
    rw [evaluated]
    simp only [factor,map_div₀,map_natCast,Pi.smul_apply,smul_eq_mul,entries]
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,output,printed,
    Matrix.smul_mul,Matrix.smul_apply,map_mul,smul_eq_mul,applyOnes,atom,mul_assoc]

namespace NativeUniformCodeModel

variable [Nonempty I] (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom

omit [Nonempty I] in
/-- The original common projection reads its own uniform atom. -/
theorem commutantChannel_mulVec_uniform (a₀ : Atom)
    (line : ∀ a, A a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) :
    C.split.commutantChannel *ᵥ (1 : I × I → ℂ) =
      ((Fintype.card I : ℂ) / (C.split.size a₀ : ℂ)) • entries (A a₀) :=
  C.split.commutantChannel_mulVec_uniformAtom a₀ C.oneMultiplicity line

/-- Place the common uniform atom on the original native word. -/
theorem exists_nativeUniformAtomPlacement (a₀ : Atom)
    (line : ∀ a, A a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    ∃ G : ResidueBoundaryGadget R host, ∃ s : P.field.K, s ≠ 0 ∧
      ∀ i j, embed (G.tensor (pins (i,j))) = embed s * A a₀ i j :=
  exists_nativeSplitUniformAtomPlacement C.split C.codePlacement a₀ C.oneMultiplicity line typed complete

/-- Finite type on the binary physical word makes every
nonzero coefficient of the placed atom have one modulus. -/
theorem uniformAtom_norm_eq_of_finite_binary (a₀ : Atom)
    (line : ∀ a, A a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R host).Finite)
    {i j k m : I} (first : A a₀ i j ≠ 0) (second : A a₀ k m ≠ 0) :
    ‖A a₀ i j‖ = ‖A a₀ k m‖ := by
  obtain ⟨G,s,live,read⟩ := C.exists_nativeUniformAtomPlacement a₀ line typed complete
  exact G.norm_eq_of_finite_binary_read finite embed pins (fun p => A a₀ p.1 p.2)
    s live (fun p => read p.1 p.2) (i := (i,j)) (j := (k,m)) first second

end NativeUniformCodeModel
end SymPlGH.TwoSorted
