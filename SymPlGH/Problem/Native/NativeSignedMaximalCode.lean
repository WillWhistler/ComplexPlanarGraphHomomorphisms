module

public import SymPlGH.Problem.Native.NativeSignedMatrixTwirl
public import SymPlGH.Problem.Native.NativeFullRankOutputCurrent
public import SymPlGH.Problem.Native.NativeSaturatedProbePlacement
public import SymPlGH.Core.MixedProbeTransportRank

/-!
# The signed packet keeps the original maximal anchored code

The Kraus span after the physical twirl has at least the original
code dimension by unitarity and at most that dimension by native
finite type. It contains the matrix identity, so the spatial
representative supplied by classification lies in the old code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  (Q : NativeUniformCodeModel R side colour emb)
  {A : NativePacketCut R emb word p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Atom" => Fin Q.split.blockCount
local notation "host" => neutralChannelWord side
local notation "atoms" => Q.split.codeAtom
local notation "F" => checkerboardCodeAtomFactor atoms

omit [Nonempty I] in
private theorem code_kraus_basis (root : Atom) :
    krausColumnFactor F = Q.codeAtomLength root • Q.codeAtomProbeChart root := by
  ext ⟨i,j⟩ a
  exact congrFun (Q.codeAtomProbeChart_scaled root a) (i,j)

omit [Nonempty I] in
private theorem codeKraus_chart (root : Atom) (v : I × I → ℂ) :
    v ∈ krausColumnSpan F ↔ ∃ x : Atom → ℂ, Q.codeAtomProbeChart root *ᵥ x = v := by
  let J := Q.codeAtomProbeChart root
  rw [krausColumnSpan,Q.code_kraus_basis root,← Matrix.range_mulVecLin]
  have scaled : (Q.codeAtomLength root • J).mulVecLin = Q.codeAtomLength root • J.mulVecLin := by
    apply LinearMap.ext
    intro y
    exact Matrix.smul_mulVec _ J y
  rw [scaled, LinearMap.range_smul _ _ (Q.atomChartLength_live root)]
  rfl

omit [Nonempty I] in
private theorem identity_mem_codeKraus : entries (1 : Matrix I I ℂ) ∈ krausColumnSpan F := by
  have sum : entries (1 : Matrix I I ℂ) = ∑ a : Atom, (krausColumnFactor F).col a := by
    funext ⟨i,j⟩
    have read := congrArg (fun M : Matrix I I ℂ => M i j) Q.split.codeAtom_sum
    simp only [Finset.sum_apply]
    change (1 : Matrix I I ℂ) i j = ∑ a : Atom, atoms a i j
    simpa only [Matrix.sum_apply] using read.symm
  rw [sum]
  exact Submodule.sum_mem _ (fun a _ => Submodule.subset_span (Set.mem_range_self a))

omit [Nonempty I] in
/-- A spatial representative whose current contains the matrix
identity contributes no new occupied line to the common code. -/
private theorem carriedChart_in_code_of_identity (T : Matrix I I ℂ)
    (iso : Tᴴ * T = 1) (root : Atom)
    (identity : ∃ v : Atom → ℂ, Q.carriedAtomProbeChart T root *ᵥ v = entries (1 : Matrix I I ℂ)) :
    ∀ v : Atom → ℂ, ∃ x : Atom → ℂ,
      Q.codeAtomProbeChart root *ᵥ x = Q.carriedAtomProbeChart T root *ᵥ v := by
  let J := Q.carriedAtomProbeChart T root
  let H := Q.codeAtomProbeChart root
  let α := Q.codeAtomLength root
  have live : α ≠ 0 := Q.atomChartLength_live root
  obtain ⟨e,read⟩ := identity
  let E := ∑ a : Atom, (e a * α⁻¹) • atoms a
  have written : T * E = 1 := by
    ext i j
    have coeff (a : Atom) : (T * atoms a) i j = α * J (i,j) a :=
      congrFun (Q.carriedAtomProbeChart_scaled T root a) (i,j)
    simp only [E,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,coeff]
    have step (a : Atom) : e a * α⁻¹ * (α * J (i,j) a) = J (i,j) a * e a := by
      rw [mul_assoc (e a),← mul_assoc α⁻¹,inv_mul_cancel₀ live,one_mul,mul_comm]
    simp only [step]
    exact congrFun read (i,j)
  have actual : Tᴴ = E := by
    have left := congrArg (Tᴴ * ·) written
    rw [← Matrix.mul_assoc,iso,Matrix.one_mul,Matrix.mul_one] at left
    exact left.symm
  have restored : T = ∑ a : Atom, star (e a * α⁻¹) • atoms a := by
    have equal := congrArg Matrix.conjTranspose actual
    simp only [Matrix.conjTranspose_conjTranspose,E,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul] at equal
    simpa only [show ∀ a : Atom, (atoms a)ᴴ = atoms a from Q.split.codeAtom_hermitian] using equal
  have multiply (a : Atom) : T * atoms a = star (e a * α⁻¹) • atoms a := by
    rw [restored,Matrix.sum_mul]
    simp only [Matrix.smul_mul,Q.split.codeAtom_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ different
      simp [different]
    · simp
  have col (i j : I) (a : Atom) : J (i,j) a = star (e a * α⁻¹) * H (i,j) a := by
    have first := congrFun (Q.carriedAtomProbeChart_scaled T root a) (i,j)
    have next := congrFun (Q.codeAtomProbeChart_scaled root a) (i,j)
    change (T * atoms a) i j = α * J (i,j) a at first
    change atoms a i j = α * H (i,j) a at next
    rw [multiply, Matrix.smul_apply, smul_eq_mul, next] at first
    apply mul_left_cancel₀ live
    calc
      _ = star (e a * α⁻¹) * (α * H (i,j) a) := first.symm
      _ = _ := by ring
  intro v
  refine ⟨fun a => star (e a * α⁻¹) * v a,?_⟩
  funext ⟨i,j⟩
  change (H *ᵥ (fun a => star (e a * α⁻¹) * v a)) (i,j) = (J *ᵥ v) (i,j)
  simp only [Matrix.mulVec,dotProduct,col]
  apply Finset.sum_congr rfl
  intro a _
  ring

include control in
/-- The signed passage preserves the actual fixed same-shore
maximal code, on the original finite atom chart. -/
theorem signedMatrixEnd_keeps_code (root : Atom)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    ∀ j i (v : Atom → ℂ), ∃ u : Atom → ℂ,
      passageBlock W.sameShoreEnd j i *ᵥ (Q.codeAtomProbeChart root *ᵥ v) =
        Q.codeAtomProbeChart root *ᵥ u := by
  let K := Q.codeAtomProbeChart root
  let U := W.operatorᴴ
  let B := W.sameShoreCompanion
  let V := mixedProbeFactor U B F
  have eq : Q.expectation = normalizedGramChannel F 1 := Q.split.normalizedGramChannel_codeAtoms Q.oneMultiplicity
  have source : NativeAnchoredChannel R host (physicalChannelNumbering colour) emb (normalizedGramChannel F 1) :=
    eq ▸ Q.member.1
  have beforeRank : (krausColumnFactor F).rank = Q.split.blockCount :=
    Q.saturatedKrausRank_eq_blockCount control.complete finite F Nat.zero_lt_one source
      (source.mate control.mirror control.conjugate control.compatible control.edge control.left control.right)
      (by rw [← eq]; exact Q.member.2.2.eq)
  obtain ⟨placed,mate⟩ := W.native_signed_matrix_twirl control F Nat.zero_lt_one source
  rw [one_mul] at placed mate
  have bound := Q.nativeKrausRank_le_blockCount control.complete ‹Nonempty I› finite V
    Fintype.card_pos placed mate
  have less := mixedProbeTransport_finrank_le U B (krausColumnSpan F) (krausColumnSpan V)
    (by rw [← W.sameShoreEnd_eq_mixed]; exact W.sameShoreEnd_unitary.1)
    (mixedProbeBlock_mem_mixedKrausSpan U B F)
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (krausColumnFactor F).col)) ≤
    Module.finrank ℂ (Submodule.span ℂ (Set.range (krausColumnFactor V).col)) at less
  rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col,beforeRank] at less
  obtain ⟨T,iso,_,_,_,_,chart⟩ := Q.exists_nativeFullRankOutputCurrent control.complete finite root V
    (Nat.le_antisymm bound less) Fintype.card_pos placed mate
  have idMem : entries (1 : Matrix I I ℂ) ∈ krausColumnSpan V := by
    let c := Classical.choice ‹Nonempty X›
    have mem := mixedProbeBlock_mem_mixedKrausSpan U B F c c 1 Q.identity_mem_codeKraus
    have fixed := W.sameShoreEnd_block_identity c c
    rw [W.sameShoreEnd_eq_mixed,mixedProbePassage_block_mulVec,ite_eq_left rfl] at fixed
    rw [show mixedProbeBlock U B c c (1 : Matrix I I ℂ) = mixedProbeBlock W.operatorᴴ
      W.sameShoreCompanion c c 1 from rfl, fixed] at mem
    exact mem
  have lands := Q.carriedChart_in_code_of_identity T iso root ((chart _).mp idMem)
  intro j i v
  let M : Matrix I I ℂ := Matrix.of fun a b => (K *ᵥ v) (a,b)
  have mem := (Q.codeKraus_chart root (entries M)).mpr ⟨v,rfl⟩
  have next := mixedProbeBlock_mem_mixedKrausSpan U B F i j M mem
  obtain ⟨t,read⟩ := (chart _).mp next
  obtain ⟨u,retained⟩ := lands t
  refine ⟨u,?_⟩
  rw [W.sameShoreEnd_eq_mixed,show Q.codeAtomProbeChart root *ᵥ v = entries M from rfl,
    mixedProbePassage_block_mulVec]
  exact read.symm.trans retained.symm

end SymPlGH.TwoSorted.NativeUniformCodeModel
