module

public import SymPlGH.Problem.NormalizedHermitianGramPayment
public import SymPlGH.Problem.Source.SourceHermitianRowNorm
public import SymPlGH.Problem.InverseSquareRootUnary
public import SymPlGH.Problem.ConjugateClosedExtension
public import SymPlGH.Problem.ConjugateEdgeInterpolation

/-!
# Joint payment of the normalized row Gram

The original interaction, its conjugate, and the inverse row norm
are carried in one prescribed-domain language. The conjugate and
the inverse norm are paid by product interpolation. After the
ordered path replacement, the original companions and the new Gram
are available together in a single exact overfield.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases

variable {q b u dt : ℕ}

/-- Add the unit-normalized Hermitian row Gram to a paid language.
The Gram is placed on the two row ends. Its internal column-colour
sum uses exactly the declared column domain. -/
theorem exists_paidNormalizedHermitianRowGram
    {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [DecidablePred (· ∈ D colTag)]
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (H : Matrix (Fin q) (Fin q) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i j, G.complexEmbedding (H i j) = unitNormalizedRowGram
        (fun (x : Fin q) (a : D colTag) => F.complexEmbedding (M old x a.val)) i j) ∧
      Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (fun l i j => φ (M l i j)) H) (fun l i => φ (U l i)) (fun _ => 1)
        D (appendOne B (fun x y => x = rowTag ∧ y = rowTag)) T qbits wbits oracle) := by
  let cross : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = colTag
  let same : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let rowPolicy : Fin dt → Prop := (· = rowTag)
  let Fc := F.conjugateExtension
  let ψ := F.conjugateExtensionMap
  let χ : Fc.K →+* Fc.K := SymPlGH.GHStatement.conjugateClosedExactFieldConj F.extensionConstants
  let M₀ : Fin b → Matrix (Fin q) (Fin q) Fc.K := fun l i j => ψ (M l i j)
  let U₀ : Fin u → Fin q → Fc.K := fun l i => ψ (U l i)
  let V : Matrix (Fin q) (Fin q) Fc.K := fun i j => χ (M₀ old i j)
  let M₁ := appendOne M₀ V
  let B₁ := appendOne B cross
  let a₁ := Fin.castAdd 1 old
  let v₁ := Fin.last b
  have field := domainFieldMapStructuredFiniteQuery F.planarHomBasis Fc.planarHomBasis
    ψ M U (fun _ => 1) D B T
  have weight₀ : (fun _ : Fin q => ψ (1 : F.K)) = (fun _ => (1 : Fc.K)) :=
    funext (fun _ => map_one ψ)
  rw [weight₀] at field
  have conj := domainBinaryAppendProductStructuredFiniteQuery Fc.planarHomBasis
    M₀ U₀ (fun _ => 1) D B T cross V old
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact placed)
    (fun i j zero => by change χ (M₀ old i j) = 0; rw [zero, map_zero])
    (SymPlGH.ConjugateInterpolation.hasProductMaps_ringHom
      (fun p : Fin q × Fin q => M₀ old p.1 p.2) χ)
  have a₁Placed : B₁ a₁ rowTag colTag := by
    simpa only [B₁, a₁, appendOne_old] using placed
  have v₁Placed : B₁ v₁ rowTag colTag := by
    simp only [B₁, v₁, appendOne_aux, cross, and_self]
  have leftRead : M₁ a₁ = M₀ old := appendOne_old _ _ _
  have rightRead : M₁ v₁ = V := appendOne_aux _ _
  have norm := restrictedRowNormSquaredAppendStructuredFiniteQuery Fc.planarHomBasis
    M₁ U₀ D B₁ T a₁ v₁ rowTag colTag a₁Placed v₁Placed
  rw [leftRead, rightRead] at norm
  let normTable := restrictedRowNormSquared (M₀ old) V (D colTag)
  let U₁ := appendOne U₀ normTable
  let T₁ := appendOne T rowPolicy
  let input : Matrix (Fin q) (D colTag) ℂ := fun i a => F.complexEmbedding (M old i a.val)
  let r : Fin q → ℝ := rowSquaredNorm input
  have nonnegative (i : Fin q) : 0 ≤ r i :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have evaluatesConj (i j : Fin q) : Fc.complexEmbedding (V i j) =
      star (Fc.complexEmbedding (M₀ old i j)) :=
    SymPlGH.GHStatement.conjugateClosedExactFieldConj_complex F.extensionConstants (M₀ old i j)
  have evaluatesNorm (i : Fin q) : Fc.complexEmbedding (U₁ (Fin.last u) i) = (r i : ℂ) := by
    have read : U₁ (Fin.last u) = normTable := appendOne_aux _ _
    rw [read]
    exact embed_restrictedRowNormSquared (M₀ old) V (D colTag) Fc.complexEmbedding evaluatesConj i
  obtain ⟨G, ρ, v, preserve, evaluate, ⟨root⟩⟩ := exists_paidInverseSquareRootUnary
    Fc M₁ U₁ (fun _ => 1) D B₁ T₁ (Fin.last u) r nonnegative evaluatesNorm
    (available.comp (field.comp (conj.comp norm)))
  let φ := ρ.comp ψ
  let M₂ : Fin (b + 1) → Matrix (Fin q) (Fin q) G.K := fun l i j => ρ (M₁ l i j)
  let U₂ := appendOne (fun l i => ρ (U₁ l i)) v
  let T₂ := appendOne T₁ (T₁ (Fin.last u))
  have weight₁ : (fun _ : Fin q => ρ (1 : Fc.K)) = (fun _ => (1 : G.K)) :=
    funext (fun _ => map_one ρ)
  rw [weight₁] at root
  have vPlaced : T₂ (Fin.last (u + 1)) rowTag := by
    simp only [T₂, T₁, appendOne_aux, rowPolicy]
  have gram := normalizedHermitianGramAppendStructuredFiniteQuery G.planarHomBasis
    M₂ U₂ D B₁ T₂ a₁ v₁ (Fin.last (u + 1)) rowTag colTag a₁Placed v₁Placed vPlaced
  have read : U₂ (Fin.last (u + 1)) = v := appendOne_aux _ _
  rw [read] at gram
  let H := normalizedHermitianRowGramK (M₂ a₁) (M₂ v₁) v (D colTag)
  have preservesComplex (x : Fc.K) : G.complexEmbedding (ρ x) = Fc.complexEmbedding x :=
    congrArg SymPlGH.Bridge.qbarComplexEmbedding (preserve x)
  have first (i j : Fin q) : G.complexEmbedding (M₂ a₁ i j) =
      F.complexEmbedding (M old i j) := by
    change G.complexEmbedding (ρ (M₁ a₁ i j)) = _
    rw [preservesComplex, leftRead]
    rfl
  have other (i j : Fin q) : G.complexEmbedding (M₂ v₁ i j) =
      star (F.complexEmbedding (M old i j)) := by
    change G.complexEmbedding (ρ (M₁ v₁ i j)) = _
    rw [preservesComplex, rightRead, evaluatesConj]
    rfl
  refine ⟨G, φ, H, fun x => preserve (ψ x), ?_, ?_⟩
  · intro i j
    have h := embed_normalizedHermitianRowGram_eq (M₂ a₁) (M₂ v₁) v (D colTag)
      G.complexEmbedding (id : Fin q → Fin q)
      (fun x a => (other x a.val).trans (congrArg star (first x a.val).symm))
    have inputEq :
        (fun (x : Fin q) (a : D colTag) => G.complexEmbedding (M₂ a₁ x a.val)) = input :=
      funext (fun x => funext (fun a => first x a.val))
    simp only [id_eq, inputEq] at h
    exact h (fun x => evaluate x) i j
  · let M₃ := appendOne M₂ H
    let B₃ := appendOne B₁ same
    let M₄ : Fin (b + 1) → Matrix (Fin q) (Fin q) G.K :=
      appendOne (fun l i j => φ (M l i j)) H
    let B₄ := appendOne B same
    let binaryAlias : Fin (b + 1) → Fin (b + 2) :=
      appendOne (fun l : Fin b => Fin.castAdd 1 (Fin.castAdd 1 l)) (Fin.last (b + 1))
    have keepBinary (l : Fin (b + 1)) (x y : Fin dt) : B₄ l x y → B₃ (binaryAlias l) x y := by
      refine Fin.lastCases ?_ ?_ l
      · simp only [B₄, B₃, binaryAlias, appendOne_aux]
        exact id
      · intro j
        rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
        simp only [B₄, B₃, B₁, binaryAlias, appendOne_old]
        exact id
    have readBinary : M₃ ∘ binaryAlias = M₄ := by
      funext l
      refine Fin.lastCases ?_ ?_ l
      · simp only [binaryAlias, Function.comp_apply, appendOne_aux]
        exact (appendOne_aux M₂ H).trans (appendOne_aux _ H).symm
      · intro j
        rw [show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl]
        simp only [binaryAlias, Function.comp_apply, appendOne_old]
        have inner : M₃ (Fin.castAdd 1 (Fin.castAdd 1 j)) = M₂ (Fin.castAdd 1 j) :=
          appendOne_old _ _ _
        have outer : M₄ (Fin.castAdd 1 j) = (fun x y => φ (M j x y)) :=
          appendOne_old _ _ _
        rw [inner, outer]
        funext x y
        change ρ (M₁ (Fin.castAdd 1 j) x y) = φ (M j x y)
        rw [show M₁ (Fin.castAdd 1 j) = M₀ j from appendOne_old _ _ _]
        rfl
    have payBinary := domainBinaryRelabelStructuredFiniteQuery
      G.planarHomBasis binaryAlias M₃ U₂ (fun _ => 1) D B₄ B₃ T₂ keepBinary
    rw [readBinary] at payBinary
    let unaryAlias : Fin u → Fin (u + 2) := fun l => Fin.castAdd 1 (Fin.castAdd 1 l)
    have keepUnary (l : Fin u) (x : Fin dt) : T l x → T₂ (unaryAlias l) x := by
      simp only [T₂, T₁, unaryAlias, appendOne_old]
      exact id
    have readUnary : U₂ ∘ unaryAlias = (fun l i => φ (U l i)) := by
      funext l
      rw [Function.comp_apply, show U₂ (unaryAlias l) = (fun i => ρ (U₁ (Fin.castAdd 1 l) i))
        from appendOne_old _ _ _]
      have hu : U₁ (Fin.castAdd 1 l) = U₀ l := appendOne_old _ _ _
      rw [hu]
      rfl
    have payUnary := domainUnaryRelabelStructuredFiniteQuery
      G.planarHomBasis unaryAlias M₄ U₂ (fun _ => 1) D B₄ T T₂ keepUnary
    rw [readUnary] at payUnary
    exact ⟨root.comp (gram.comp (payBinary.comp payUnary))⟩

end SymPlGH.TwoSorted
