module

public import SymPlGH.Problem.PhasedCoreNativeSchur
public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility

/-!
# Public payment of native Schur constructions

The original typed block pays for every construction in the native
Schur grammar. Actual binaries use planar substitution, a closure
point uses fixed-field product interpolation, and a Gram uses a
transpose followed by a typed two-edge path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open PlanarHom.ProductCompatibility PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TypedPendant SymPlGH
open scoped Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable (D : TwinPhaseCompletionData F l r c d)

/-- A placed native table and the original primitive available
jointly in the exact public oracle. -/
structure PaidNativeSchurBinary (s t : Fin 2)
    (A : Matrix (Fin (l + r)) (Fin (l + r)) F.K) where
  count : ℕ
  tables : Fin count → Matrix (Fin (l + r)) (Fin (l + r)) F.K
  policy : Fin count → Fin 2 → Fin 2 → Prop
  original : Fin count
  selected : Fin count
  originalTable : tables original = D.nativeTable
  originalPolicy : policy original = sidePolicies 0
  selectedTable : tables selected = A
  placed : policy selected s t
  access : DomainProductQuery F.planarHomBasis tables (fun i : Fin 0 => Fin.elim0 i)
    (fun _ => 1) (crossDomains l r) policy emptyPolicies
    SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
    (value D.originalPresentation.symmetricBlockPresentation)

private def paidActualBinary {p e : ℕ} (G : TwoTerminal (Fin p) (Fin e))
    (privateTag : Fin p → Fin 2) (s t : Fin 2) (plane : TwoTerminal.PlanarEdgeGadget G)
    (edges : ∀ k, TwoTerminal.extend s t privateTag (G.src k) ≠
      TwoTerminal.extend s t privateTag (G.dst k)) :
    D.PaidNativeSchurBinary s t (D.nativeBinaryValue G privateTag) := by
  let primitive : Fin 1 → Matrix (Fin (l + r)) (Fin (l + r)) F.K := fun _ => D.nativeTable
  let A := D.nativeBinaryValue G privateTag
  let typed (x y : Fin 2) := x = s ∧ y = t
  refine {
    count := 2
    tables := appendOne primitive A
    policy := appendOne sidePolicies typed
    original := Fin.castAdd 1 0
    selected := Fin.last 1
    originalTable := appendOne_old _ _ _
    originalPolicy := appendOne_old _ _ _
    selectedTable := appendOne_aux _ _
    placed := ?_
    access := ?_
  }
  · rw [appendOne_aux]
    exact ⟨rfl, rfl⟩
  · exact (crossDomainProductQuery D.originalPresentation).comp
      (coloredAppendStructuredFiniteQuery_on_domains F.planarHomBasis G (fun _ => 0) privateTag plane
        primitive (fun i : Fin 0 => Fin.elim0 i) (crossDomains l r) sidePolicies emptyPolicies
        typed s (fun x y ⟨hx, hy⟩ => by subst x; subst y; exact edges)
        A (fun _ _ _ _ _ _ _ => rfl))

private theorem productMaps_of_projectiveHadamardClosure {I K : Type} [Field K]
    (A B : I → K) (scale : Kˣ)
    (target : B ∈ polynomialClosure (positiveHadamardPowers (fun i => A i / (scale : K)))) :
    HasProductMaps A B := by
  apply hasProductMaps_of_compatible
  have compat := positiveHadamardClosure_compatible _ B target
  intro xs ys length liveX liveY read
  have shifted (xs : List I) : (xs.map (fun i => A i / (scale : K))).prod =
      (xs.map A).prod / (scale : K) ^ xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
                      rw [div_mul_div_comm, mul_comm ((scale : K) ^ xs.length) (scale : K)]
  apply compat xs ys length
    (fun i hi => div_ne_zero (liveX i hi) scale.ne_zero)
    (fun i hi => div_ne_zero (liveY i hi) scale.ne_zero)
  rw [shifted, shifted, length, read]

set_option backward.isDefEq.respectTransparency false in
/-- Every finite native Schur construction has joint public payment. -/
theorem NativeSchurBinary.has_payment {s t : Fin 2}
    {A : Matrix (Fin (l + r)) (Fin (l + r)) F.K}
    (construction : D.NativeSchurBinary s t A) : Nonempty (D.PaidNativeSchurBinary s t A) := by
  induction construction with
  | primitive cross =>
      exact ⟨{
        count := 1
        tables := fun _ => D.nativeTable
        policy := sidePolicies
        original := 0
        selected := 0
        originalTable := rfl
        originalPolicy := rfl
        selectedTable := rfl
        placed := cross
        access := crossDomainProductQuery D.originalPresentation }⟩
  | @actual p e G privateTag s t plane edges =>
      exact ⟨D.paidActualBinary G privateTag s t plane edges⟩
  | @hadamard p e G privateTag s t A plane edges scale target =>
      let S := D.paidActualBinary G privateTag s t plane edges
      let newPolicy (x y : Fin 2) := x = s ∧ y = t
      have compatible : HasProductMaps (fun ij : Fin (l + r) × Fin (l + r) =>
          S.tables S.selected ij.1 ij.2) (fun ij => A ij.1 ij.2) := by
        rw [S.selectedTable]
        exact productMaps_of_projectiveHadamardClosure _ _ scale target
      have support (x y : Fin (l + r)) (zero : S.tables S.selected x y = 0) : A x y = 0 := by
        rw [S.selectedTable] at zero
        exact positiveHadamardClosure_zero _ _ target (x, y) (by simp [zero])
      refine ⟨{
        count := S.count + 1
        tables := appendOne S.tables A
        policy := appendOne S.policy newPolicy
        original := Fin.castAdd 1 S.original
        selected := Fin.last S.count
        originalTable := (appendOne_old _ _ _).trans S.originalTable
        originalPolicy := (appendOne_old _ _ _).trans S.originalPolicy
        selectedTable := appendOne_aux _ _
        placed := ?_
        access := ?_ }⟩
      · rw [appendOne_aux]
        exact ⟨rfl, rfl⟩
      · exact S.access.comp (domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis S.tables
          (fun i : Fin 0 => Fin.elim0 i) (fun _ => 1) (crossDomains l r) S.policy emptyPolicies
          newPolicy A S.selected (fun x y ⟨hx, hy⟩ => hx.symm ▸ hy.symm ▸ S.placed) support compatible)
  | @gram s t A _ ih =>
      obtain ⟨S⟩ := ih
      let U : Fin 0 → Fin (l + r) → F.K := Fin.elim0
      let M := appendOne S.tables (S.tables S.selected)ᵀ
      let B := appendOne S.policy (fun x y => S.policy S.selected y x)
      let old := Fin.castAdd 1 S.selected
      let rev := Fin.last S.count
      let newPolicy (x y : Fin 2) := x = s ∧ y = s
      have oldPlaced : B old s t := by simpa only [B, old, appendOne_old] using S.placed
      have revPlaced : B rev t s := by simpa only [B, rev, appendOne_aux] using S.placed
      have aligned : M rev = (M old)ᵀ := by simp only [M, rev, old, appendOne_aux, appendOne_old]
      let payTranspose := transposeAppendStructuredFiniteQuery F.planarHomBasis S.tables U
        (crossDomains l r) S.policy emptyPolicies S.selected s
      let payGram := restrictedGramAppendStructuredFiniteQuery F.planarHomBasis M U
        (crossDomains l r) B emptyPolicies old rev s t oldPlaced revPlaced aligned
      refine ⟨{
        count := S.count + 1 + 1
        tables := appendOne M (restrictedGramTable (M old) (crossDomains l r t))
        policy := appendOne B newPolicy
        original := Fin.castAdd 1 (Fin.castAdd 1 S.original)
        selected := Fin.last (S.count + 1)
        originalTable := ?_
        originalPolicy := ?_
        selectedTable := ?_
        placed := ?_
        access := S.access.comp (payTranspose.comp payGram) }⟩
      · simpa only [M, appendOne_old] using S.originalTable
      · simpa only [B, appendOne_old] using S.originalPolicy
      · simp only [M, old, appendOne_aux, appendOne_old, S.selectedTable]
      · rw [appendOne_aux]
        exact ⟨rfl, rfl⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
