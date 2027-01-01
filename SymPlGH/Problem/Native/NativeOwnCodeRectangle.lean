module

public import SymPlGH.Core.OwnCodeSchurBlocks
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Problem.Native.NativeBankEntryPlacement

/-!
# The original maximal code through its physical shore

The two ends use the actual identity-current placement and the
physical code chart. Their table is the same open Schur rectangle
whose opposite blocks give the resolved original current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] [inhabited : Nonempty I]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour emb} (B : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom
local notation "J" => C.codeAtomProbeChart B.root
local notation "K" => C.physicalCodeAtomProbeChart B.root
local notation "α" => C.codeAtomLength B.root
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- The same two-site code through one physical source at the
identity current, in the original input and output chart. -/
def originalOwnCodePassage : Matrix (I × Atom) (Atom × I) ℂ :=
  (checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J)ᴴ

omit inhabited in
private theorem identity_carried_chart (M : Matrix I I ℂ) (neutral : M = 1) :
    C.carriedAtomProbeChart M B.root = J := by
  ext ⟨i,j⟩ a
  rw [C.carriedAtomProbeChart_entry,neutral,Matrix.one_mul]
  rfl

include inhabited in
private theorem originalOwnCodePassage_block (g a : Atom) :
    passageBlock B.originalOwnCodePassage g a = codeSchurBlock B.size (A g) (A a) := by
  obtain ⟨count,_,_,_⟩ := C.flatCodeAtoms_of_uniformClassAverage B.root B.classes
    B.size B.sizeLive B.sizes B.average B.finiteSite
  let q : ℂ := Real.sqrt (Fintype.card I : ℝ)
  have volume : (Fintype.card I : ℂ) = (B.size : ℂ) * (C.split.size B.root : ℂ) := by
    have trace := congrArg Matrix.trace C.split.codeAtom_sum
    have each (a : Atom) : (A a).trace = (C.split.size B.root : ℂ) := by
      rw [C.split.codeAtom_trace,C.oneMultiplicity,mul_one,C.uniformSize a B.root]
    rw [Matrix.trace_sum,Matrix.trace_one] at trace
    simpa only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,count] using trace.symm
  have qSq : q * q = (Fintype.card I : ℂ) := by
    change ((Real.sqrt (Fintype.card I : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card I : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have aSq : α * α = (C.split.size B.root : ℂ) := by
    change ((Real.sqrt (C.split.size B.root : ℝ) : ℂ)) * ((Real.sqrt (C.split.size B.root : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have realQ : star q = q := Complex.conj_ofReal _
  have realA : star α = α := Complex.conj_ofReal _
  have ratio : q * q * (α⁻¹ * α⁻¹) = (B.size : ℂ) := by
    rw [qSq,volume,← aSq,← _root_.mul_inv_rev]
    field_simp [C.atomChartLength_live B.root]
  ext x y
  have h := congrFun₂ (checkerboardCurrentOppositePassage_block q J x y) a g
  have adj := congrArg star h
  change passageBlock B.originalOwnCodePassage g a x y = _
  change star (checkerboardCurrentOppositePassage q J (a,y) (x,g)) =
    star ((star q * q) * (star (J (x,y) a) * star (star (J (x,y) g)))) at adj
  change star (checkerboardCurrentOppositePassage q J (a,y) (x,g)) =
    (B.size : ℂ) * star (A g x y) * A a x y
  rw [adj]
  change star ((star q * q) * (star (α⁻¹ * A a x y) * star (star (α⁻¹ * A g x y)))) = _
  simp only [star_mul,star_star,star_inv₀,realQ,realA]
  calc
    _ = (q*q*(α⁻¹*α⁻¹)) * star (A g x y) * A a x y := by ring
    _ = _ := by rw [ratio]

include inhabited in
/-- Both actual block resolutions, the physical unit and the
matched vacuum row refer to the identity-current rectangle. -/
theorem originalOwnCodePassage_laws :
    let E := B.originalOwnCodePassage
    Eᴴ*E = 1 ∧ E*Eᴴ = 1 ∧ CheckerboardBlockProjections E ∧
      (∀ g a, passageBlock E g a *ᵥ (1 : I → ℂ) = if g = a then 1 else 0) ∧
      ∀ a, passageBlock E B.root a = A a := by
  intro E
  let q : ℂ := Real.sqrt (Fintype.card I : ℝ)
  let O := checkerboardCurrentOppositePassage q J
  obtain ⟨M,neutral⟩ := B.exists_identityBankPlacement
  let p : Equiv.Perm Atom := Equiv.refl Atom
  have atoms (a : Atom) : M.representative * A a * M.representativeᴴ = A (p a) := by simp [neutral,p]
  have laws := C.carriedAtomProbeChart_ownPassage_of_components B.root B.finiteSite M.representative M.iso
    p atoms B.classes B.size B.sizeLive B.sizes B.average M.componentPermutation M.components
  dsimp only at laws
  rw [B.identity_carried_chart M.representative neutral] at laws
  have op : CheckerboardBlockProjections O := laws.2.2.2
  have oUnit := checkerboardCurrentOppositePassage_unitary q J laws.2.1 laws.1 laws.2.2.1
  have iso : Eᴴ*E=1 := by simpa only [E,originalOwnCodePassage,Matrix.conjTranspose_conjTranspose] using oUnit.2
  have coiso : E*Eᴴ=1 := by simpa only [E,originalOwnCodePassage,Matrix.conjTranspose_conjTranspose] using oUnit.1
  obtain ⟨_,diag,off,_⟩ := C.flatCodeAtoms_of_uniformClassAverage B.root B.classes
    B.size B.sizeLive B.sizes B.average B.finiteSite
  have project (g a : Atom) : (passageBlock E g a).IsHermitian ∧ IsIdempotentElem (passageBlock E g a) := by
    rw [show passageBlock E g a = _ from B.originalOwnCodePassage_block g a]
    exact codeSchurBlock_projection B.classes B.size B.sizeLive B.sizes (A g) (A a)
      (C.split.codeAtom_hermitian g) (C.split.codeAtom_hermitian a)
      ((C.split.codeAtom_mul g g).trans (ite_eq_left rfl)) ((C.split.codeAtom_mul a a).trans (ite_eq_left rfl))
      (diag g) (diag a) (off g) (off a)
  refine ⟨iso,coiso,checkerboardBlockProjections_of_unitary_blocks E iso coiso
    (fun g a => (project g a).1) (fun g a => (project g a).2),?_,?_⟩
  · intro g a
    funext x
    change (∑ k : I, star (O (a,k) (x,g)) * 1) = (if g = a then (1 : I → ℂ) else 0) x
    have read := congrFun₂ (op.columnSum x) a g
    simp only [Matrix.sum_apply,passageBlock] at read
    rw [show (∑ k : I, star (O (a,k) (x,g)) * 1) = star (∑ k : I, O (a,k) (x,g)) by
      simp only [mul_one,star_sum],read]
    by_cases same : g = a
    · subst g; simp
    · simp [same,Ne.symm same]
  · intro a
    change passageBlock B.originalOwnCodePassage B.root a = _
    rw [B.originalOwnCodePassage_block,B.average]
    ext x y
    have live : (B.size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr B.sizeLive.ne'
    by_cases same : B.classes.r x y
    · simp only [codeSchurBlock,Matrix.map_apply,matrixClassAverage,same,ite_true,B.sizes,
        Complex.ofReal_inv,Complex.ofReal_natCast,star_inv₀,star_natCast,mul_inv_cancel₀ live,one_mul]
    · simp only [codeSchurBlock,off a x y same,mul_zero]

include inhabited in
/-- The exact placed identity-current row is read at the
original occupied chart, with its genuine field payment. -/
theorem exists_originalOwnCodeRectangle :
    ∃ G : MarkedRectangularOperator R (Fin.append host site) (Fin.append site host) 0 0,
      ∃ s : P.field.Kˣ, G.table.map emb = emb (s : P.field.K) •
        (orderedProductChart H K * B.originalOwnCodePassage * (orderedProductChart K H)ᴴ) := by
  obtain ⟨M,neutral⟩ := B.exists_identityBankPlacement
  obtain ⟨G,s,read⟩ := C.exists_markedBankOwnPassage B.control M
  refine ⟨G,s,?_⟩
  simpa only [NativeUniformCodeModel.physicalCarriedAtomChart, B.identity_carried_chart M.representative neutral,
    NativeUniformCodeModel.physicalCodeAtomProbeChart,originalOwnCodePassage] using read

end SymPlGH.TwoSorted.NativeBankShoreData
