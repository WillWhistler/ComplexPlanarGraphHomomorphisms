module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Core.Boolean.BooleanGroupQuadraticPhase
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback
public import SymPlGH.Problem.Binary.BinaryAffineCoordinates
public import SymPlGH.Problem.Binary.BinaryAffineXorShift
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

noncomputable section

/-!
# The Boolean affine class as quadratic coset marks

The literal complex affine class and the quadratic coset class on
Boolean vector spaces describe the same tables. This identifies the
published signature class with the semantic operations on
quadratic marks.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.GHStatement

private theorem affineSupport_iff_groupCoordinates
    {n : ℕ} (rows : List ((Fin n → ZMod 2) × ZMod 2)) (v : Fin n → ZMod 2) :
    BinaryAffineSupport rows ((binaryWordBitsEquiv n).symm v) ↔
      ∀ row ∈ rows, affineCoefficientLinear row.1 v = row.2 := by
  simp only [BinaryAffineSupport, binaryAffineRowEval_eq_coefficientLinear, binaryWordBits_wordBitsEquiv_symm]

/-- An affine table is one scalar times a quadratic phase on its
support coset when viewed in Boolean vector coordinates. -/
theorem groupCopyEasyMark_of_caiFuAffine (f : SymPlGH.Statement.Signature ℂ 2)
    (affine : IsCFGWBinaryAffine Complex.I f) :
    GroupCopyEasyMark (fun v => f.table ((binaryWordBitsEquiv f.arity).symm v)) := by
  classical
  let V := Fin f.arity → ZMod 2
  let mark (v : V) := f.table ((binaryWordBitsEquiv f.arity).symm v)
  change GroupCopyEasyMark mark
  by_cases zero : mark = 0
  · exact Or.inl zero
  have live : ∃ anchor : V, mark anchor ≠ 0 := by
    by_contra none
    apply zero
    funext v
    by_contra nz
    exact none ⟨v, nz⟩
  obtain ⟨anchor, anchorNZ⟩ := live
  obtain ⟨scalar, rows, terms, value⟩ := affine
  let L : AddSubgroup V := {
    carrier := {v | ∀ row ∈ rows, affineCoefficientLinear row.1 v = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy row present
      rw [map_add, hx row present, hy row present, add_zero]
    neg_mem' := by
      intro x hx row present
      rw [map_neg, hx row present, neg_zero] }
  have atAnchor : BinaryAffineSupport rows ((binaryWordBitsEquiv f.arity).symm anchor) := by
    by_contra outside
    exact anchorNZ ((value _).trans (ite_eq_right outside))
  have anchorRows := (affineSupport_iff_groupCoordinates rows anchor).mp atAnchor
  have supported (v : V) :
      BinaryAffineSupport rows ((binaryWordBitsEquiv f.arity).symm v) ↔ v - anchor ∈ L := by
    rw [affineSupport_iff_groupCoordinates]
    change (∀ row ∈ rows, affineCoefficientLinear row.1 v = row.2) ↔
      ∀ row ∈ rows, affineCoefficientLinear row.1 (v - anchor) = 0
    simp only [map_sub, sub_eq_zero]
    constructor
    · intro h row present
      rw [h row present, anchorRows row present]
    · intro h row present
      exact (h row present).trans (anchorRows row present)
  let Q := affineCoefficientPhase terms
  let shifted := Q.affinePullback anchor (LinearMap.id : V →ₗ[ZMod 2] V)
  refine Or.inr ⟨{
    subgroup := L
    shift := anchor
    scalar := mark anchor
    scalar_ne_zero := anchorNZ
    phase := fun x => fourthPhase Complex.I (shifted x.val)
    phase_quadratic := shifted.group_copy_phase L
    on_coset := ?_
    outside_coset := ?_ }⟩
  · intro x
    have inside := (supported (anchor + x.val)).mpr (by
      rw [add_sub_cancel_left]
      exact x.property)
    change f.table ((binaryWordBitsEquiv f.arity).symm (anchor + x.val)) =
      f.table ((binaryWordBitsEquiv f.arity).symm anchor) * fourthPhase Complex.I (shifted x.val)
    simp only [value, ite_eq_left inside, ite_eq_left atAnchor,
      binaryWordBits_wordBitsEquiv_symm, affineCoefficientRawExponent_eq]
    have expansion : Q (anchor + x.val) = Q anchor + shifted x.val :=
      Q.affinePullback_reconstruct anchor LinearMap.id x.val
    change scalar * fourthPhase Complex.I (affineCoefficientOffsetExponent terms + Q (anchor + x.val)) = _
    rw [expansion, ← add_assoc, fourthPhase_add _ Complex.I_sq]
    ring
  · intro v outside
    exact (value _).trans (ite_eq_right ((supported v).not.mpr outside))

private def booleanSupportSubmodule (n : ℕ) (L : AddSubgroup (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := L.add_mem
  smul_mem' := by
    intro s v member
    change v ∈ L at member
    change s • v ∈ L
    have either : s = 0 ∨ s = 1 := by
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases either with rfl | rfl
    · simpa only [zero_smul] using L.zero_mem
    · simpa only [one_smul] using member

private theorem groupQuadraticMark_affineSupport (f : SymPlGH.Statement.Signature ℂ 2)
    (mark : GroupCopyQuadraticOnCoset (fun v => f.table ((binaryWordBitsEquiv f.arity).symm v))) :
    IsBinaryAffineSupport f := by
  have read (word : Fin f.arity → Fin 2) : f.table word ≠ 0 ↔
      binaryWordBits word - mark.shift ∈ mark.subgroup := by
    have h := mark.support_iff ((binaryWordBitsEquiv f.arity) word)
    rw [Equiv.symm_apply_apply] at h
    exact h
  apply IsBinaryAffineSupport.of_tripleXor f
  · exact ⟨(binaryWordBitsEquiv f.arity).symm mark.shift, mark.at_shift ▸ mark.scalar_ne_zero⟩
  intro a b c ha hb hc
  apply (read _).mpr
  rw [binaryWordBits_xor, binaryWordBits_xor]
  have shifted : (binaryWordBits a - mark.shift) + (binaryWordBits b - mark.shift) +
      (binaryWordBits c - mark.shift) = binaryWordBits a + binaryWordBits b + binaryWordBits c - mark.shift := by
    have bit : ∀ u v w s : ZMod 2, (u - s) + (v - s) + (w - s) = u + v + w - s := by decide
    funext i
    exact bit _ _ _ _
  rw [← shifted]
  exact mark.subgroup.add_mem
    (mark.subgroup.add_mem ((read a).mp ha) ((read b).mp hb)) ((read c).mp hc)

/-- A quadratic coset mark on Boolean coordinates has the literal
Cai–Fu affine-form witness, including its fourth-root phase. -/
theorem caiFuAffine_of_groupCopyEasyMark (f : SymPlGH.Statement.Signature ℂ 2)
    (easy : GroupCopyEasyMark (fun v => f.table ((binaryWordBitsEquiv f.arity).symm v))) :
    IsCFGWBinaryAffine Complex.I f := by
  classical
  rcases easy with zero | nonzero
  · refine ⟨0, [], [], fun word => ?_⟩
    have read := congrFun zero ((binaryWordBitsEquiv f.arity) word)
    simpa using read
  obtain ⟨mark⟩ := nonzero
  let V := Fin f.arity → ZMod 2
  let S := booleanSupportSubmodule f.arity mark.subgroup
  obtain ⟨T, complement⟩ := Submodule.exists_isCompl S
  let project : V →+ mark.subgroup := (S.projectionOnto T complement).toAddMonoidHom
  have projectMem (x : mark.subgroup) : project x.val = x := by
    exact Submodule.projectionOnto_apply_left complement (show S from x)
  obtain ⟨B, Q, realize⟩ := mark.phase_quadratic.exists_modFourPullback project
  let shifted := Q.affinePullback (-mark.shift) (LinearMap.id : V →ₗ[ZMod 2] V)
  let coeff : CaiFuAffinePolynomial f.arity :=
    ⟨Q (-mark.shift), fun i => shifted (Pi.single i 1),
      fun i j => (BooleanModFourQuadratic.pullbackPolar B (LinearMap.id : V →ₗ[ZMod 2] V))
        (Pi.single i 1) (Pi.single j 1)⟩
  have exponent (v : V) : coeff.rawExponent v = Q (v - mark.shift) := by
    unfold CaiFuAffinePolynomial.rawExponent coeff
    rw [← shifted.coordinateExpansion v]
    simpa only [LinearMap.id_apply, sub_eq_add_neg, add_comm] using
      (Q.affinePullback_reconstruct (-mark.shift) LinearMap.id v).symm
  obtain ⟨rows, supportRows⟩ := groupQuadraticMark_affineSupport f mark
  refine ⟨mark.scalar, rows, affinePolynomialTerms coeff, fun word => ?_⟩
  rw [affinePolynomialTerms_rawExponent, exponent]
  by_cases inside : BinaryAffineSupport rows word
  · rw [ite_eq_left inside]
    let v : V := (binaryWordBitsEquiv f.arity) word
    have back : (binaryWordBitsEquiv f.arity).symm v = word :=
      (binaryWordBitsEquiv f.arity).symm_apply_apply word
    have member : v - mark.shift ∈ mark.subgroup := by
      apply (mark.support_iff v).mp
      rw [back]
      exact (supportRows word).mpr inside
    let point : mark.subgroup := ⟨v - mark.shift, member⟩
    have sumShift : mark.shift + point.val = v := by simp [point, add_sub_cancel]
    have phase := realize point.val
    rw [projectMem point] at phase
    have read := mark.on_coset point
    change f.table ((binaryWordBitsEquiv f.arity).symm (mark.shift + point.val)) = _ at read
    rw [sumShift, back, phase] at read
    exact read
  · rw [ite_eq_right inside]
    exact not_ne_iff.mp (mt (supportRows word).mp inside)

end SymPlGH.Bridge
