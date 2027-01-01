module

public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch

/-!
# Joint support equality of a placed return

An extra label reads the zero pattern of the placed return. A single
interpolation compiles the support label along with the original
primitive and every old companion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.ProductCompatibility
open scoped Classical Matrix

variable {K I : Type} [Field K]

/-- The unit support indicator of a scalar. -/
def binarySupportIndicator (x : K) : K :=
  if x = 0 then 0 else 1

/-- The support indicator of a family has product maps over the family. -/
theorem binarySupportIndicator_hasProductMaps (A : I → K) :
    HasProductMaps A (fun i => binarySupportIndicator (A i)) := by
  apply hasProductMaps_of_compatible
  intro xs ys _ xsLive ysLive _
  have support_product (word : List I) (live : ∀ i ∈ word, A i ≠ 0) :
      (word.map (fun i => binarySupportIndicator (A i))).prod = 1 := by
    apply List.prod_eq_one
    intro z hit
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
    simp [binarySupportIndicator, live i mem]
  rw [support_product xs xsLive, support_product ys ysLive]

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact

/-- Pay the zero pattern of one placed table by finite-product
interpolation, preserving its whole input alphabet. -/
def binarySupportAppendStructuredFiniteQuery [Algebra ℚ K]
    {q b u dt dim : ℕ} (basis : Module.Basis (Fin dim) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (s t : Fin dt) (placed : B old s t) :
    let allowed (x y : Fin dt) := x = s ∧ y = t
    let support := Matrix.of fun x y => binarySupportIndicator (M old x y)
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B allowed) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B allowed) T g} =>
        totalEvaluation (appendOne M support) (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  dsimp only
  apply domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T (fun x y => x = s ∧ y = t) (Matrix.of fun x y => binarySupportIndicator (M old x y)) old
  · rintro x y ⟨rfl,rfl⟩
    exact placed
  · intro x y zero
    simp [binarySupportIndicator,zero]
  · exact binarySupportIndicator_hasProductMaps (fun xy : Fin q × Fin q => M old xy.1 xy.2)

namespace TwinPhaseCompletionData

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open SymPlGH.TypedPendant PlanarHom.HomogeneousSourceOrientation

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
variable {s t : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

/-- Append the binary support to the same typed language. The new
label can occur only at the original supplied shores. -/
def PaidNativeSchurBinary.withSupport
    (Q : D.PaidNativeSchurBinary s t A) :
    D.PaidNativeSchurBinary s t (Matrix.of fun x y => binarySupportIndicator (A x y)) := by
  let B (x y : Fin 2) := x = s ∧ y = t
  let U : Fin 0 → Fin (l+r) → F.K := Fin.elim0
  let indicator := Matrix.of fun x y => binarySupportIndicator (A x y)
  refine {
    count := Q.count+1
    tables := appendOne Q.tables indicator
    policy := appendOne Q.policy B
    original := Fin.castAdd 1 Q.original
    selected := Fin.last Q.count
    originalTable := (appendOne_old _ _ _).trans Q.originalTable
    originalPolicy := (appendOne_old _ _ _).trans Q.originalPolicy
    selectedTable := appendOne_aux _ _
    placed := ?_
    access := ?_ }
  · rw [appendOne_aux]
    exact ⟨rfl,rfl⟩
  · let append := binarySupportAppendStructuredFiniteQuery F.planarHomBasis Q.tables U
      (crossDomains l r) Q.policy emptyPolicies Q.selected s t Q.placed
    dsimp only at append
    rw [Q.selectedTable] at append
    exact Q.access.comp append

/-- Restricting to the joint support keeps each sample. -/
theorem PaidNativeSchurBinary.withSupport_retains
    (Q : D.PaidNativeSchurBinary s t A) (i : Fin Q.count) :
    Q.withSupport.tables (Fin.castAdd 1 i) = Q.tables i ∧
      Q.withSupport.policy (Fin.castAdd 1 i) = Q.policy i := by
  simp only [PaidNativeSchurBinary.withSupport, appendOne_old, and_self]

/-- This includes the component relation itself as a paid binary
when its support is exactly the supplied partition. -/
theorem PaidNativeSchurBinary.withSupport_reads_component {L : Type}
    {s : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}
    (Q : D.PaidNativeSchurBinary s s A)
    (component : crossDomains l r s → L)
    (read : ∀ x y : crossDomains l r s, A x.val y.val ≠ 0 ↔ component x = component y)
    (x y : crossDomains l r s) :
    Q.withSupport.tables Q.withSupport.selected x.val y.val =
      if component x = component y then 1 else 0 := by
  rw [Q.withSupport.selectedTable]
  simp [binarySupportIndicator, ← read x y, ite_not]

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
