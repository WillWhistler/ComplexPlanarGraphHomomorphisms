module

public import SymPlGH.Problem.CompensatedPowerClassReadout
public import SymPlGH.Problem.ConstantDomainSupportClass

/-!
# Joint compensated-power queries on a chosen class component

The original prescribed-domain query supplies the Gram and its
modulus-square label. Every compensated power extends the same
class palette on one support component. The query uses the actual
uniform-fibre pullbacks and preserves all original companions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.MixedRootedClass
open SymPlGH.Reduction.Exact
open scoped Classical

variable {q b u dt n : ℕ}

/-- Pay each compensated power as one extra binary label on a fixed
component of a jointly placed uniform class palette. Restriction
uses the same component label and support mask at every power.
The new table includes one factor of the common fibre size. -/
theorem exists_paidCompensatedClassComponentFamily
    {Q W A : Type} [Fintype A] {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (gram modulus : Fin b) (tag : Fin dt)
    (gramPlaced : B gram tag tag)
    (square : ∀ i j, F.complexEmbedding (M modulus i j) =
      ((‖F.complexEmbedding (M gram i j)‖ ^ 2 : ℝ) : ℂ))
    (S : Setoid (D tag)) (width : ℕ) (positive : 0 < width)
    (fibres : ∀ c : Quotient S, Fintype.card {x : D tag // Quotient.mk S x = c} = width)
    (ρ : D tag → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (N : Matrix (Quotient S) (Quotient S) ℂ)
    (gauge : ∀ x y : D tag, F.complexEmbedding (M gram x.val y.val) =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y))
    (Y : Fin n → Matrix (Quotient S) (Quotient S) F.K)
    (labels : Fin n → Fin b) (placed : ∀ l, B (labels l) tag tag)
    (reads : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (Quotient.mk S x) (Quotient.mk S y))
    (source : Fin n) (sourceReads : labels source = modulus)
    (component : Quotient S → A) (selected : A)
    (gramPreserves : ∀ i j, component i ≠ component j → N i j = 0)
    (preserves : ∀ l i j, component i ≠ component j → Y l i j = 0)
    (support : ∀ i j, Y source i j ≠ 0 ↔ component i = component j)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
        (sample : ℕ → Matrix (Quotient S) (Quotient S) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ power i j, G.complexEmbedding (sample power i j) =
        (width : ℂ) * representativePowerCompensatedSquare N power i j) ∧
      ∀ power, Nonempty (StructuredFiniteQuery
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid (n + 1) 0))
        qbits (numberFieldEncoding G.planarHomBasis).toFinEncoding wbits
        (fun g : {g : MixedCode // g.PlanarValid (n + 1) 0} =>
          totalEvaluation
            (supportComponentTables (appendOne (fun l i j => φ (Y l i j)) (sample power))
              component selected) Fin.elim0 (fun _ => 1) g.val)
        oracle) := by
  classical
  have modulusPlaced : B modulus tag tag := by rw [← sourceReads]; exact placed source
  let r (i j : Fin q) := ‖F.complexEmbedding (M gram i j)‖ ^ 2
  obtain ⟨G, φ, root, fixed, rootRead, paid⟩ := exists_paidCompensatedPowerSquares F M U D B T
    gram modulus tag gramPlaced modulusPlaced r (fun _ _ => sq_nonneg _) square available
  let M₀ : Fin b → Matrix (Fin q) (Fin q) G.K := fun l i j => φ (M l i j)
  let U₀ : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let Y₀ : Fin n → Matrix (Quotient S) (Quotient S) G.K := fun l i j => φ (Y l i j)
  let squareTable (power : ℕ) := binaryCompensatedPowerSample (M₀ gram) (M₀ modulus) root (D tag) power
  have fieldRead (x : F.K) : G.complexEmbedding (φ x) = F.complexEmbedding x :=
    congrArg SymPlGH.Bridge.qbarComplexEmbedding (fixed x)
  have GramRead (i j : Fin q) : G.complexEmbedding (M₀ gram i j) =
      F.complexEmbedding (M gram i j) := fieldRead _
  have gauge₀ (x y : D tag) : G.complexEmbedding (M₀ gram x.val y.val) =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y) :=
    (GramRead x.val y.val).trans (gauge x y)
  have square₀ (x y : D tag) : G.complexEmbedding (M₀ modulus x.val y.val) =
      ((‖G.complexEmbedding (M₀ gram x.val y.val)‖ ^ 2 : ℝ) : ℂ) := by
    rw [show G.complexEmbedding (M₀ modulus x.val y.val) = F.complexEmbedding (M modulus x.val y.val)
        from fieldRead _, GramRead, square]
  have root₀ (x y : D tag) : G.complexEmbedding (root x.val y.val) =
      (Real.sqrt (‖G.complexEmbedding (M₀ gram x.val y.val)‖ ^ 2) : ℂ) := by
    rw [rootRead, GramRead]
  have existsSample (power : ℕ) := exists_classPullback_compensatedPowerSample
    (M₀ gram) (M₀ modulus) root (D tag) G.complexEmbedding S width fibres ρ unit
    N gauge₀ square₀ root₀ component gramPreserves power
  choose newTable tableRead valueRead zeroRead using existsSample
  refine ⟨G, φ, newTable, fixed, valueRead, ?_⟩
  intro power
  obtain ⟨usePaid⟩ := paid power
  let same : Fin dt → Fin dt → Prop := fun x y => x = tag ∧ y = tag
  let M₁ := appendOne M₀ root
  let M₂ := appendOne M₁ (binaryRelativeRootPower (M₀ modulus) root power)
  let M₃ := appendOne M₂ (squareTable power)
  let B₁ := appendOne B same
  let B₂ := appendOne B₁ same
  let B₃ := appendOne B₂ same
  let Y₁ := appendOne Y₀ (newTable power)
  let useLabel : Fin (n + 1) → Fin (b + 3) :=
    appendOne (fun l => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (labels l)))) (Fin.last (b + 2))
  have legal (l : Fin (n + 1)) : B₃ (useLabel l) tag tag := by
    refine Fin.lastCases ?_ ?_ l
    · simp only [useLabel, B₃, appendOne_aux, same, and_self]
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      simpa only [useLabel, B₃, B₂, B₁, appendOne_old] using placed i
  have read (l : Fin (n + 1)) (x y : D tag) :
      M₃ (useLabel l) x.val y.val = Y₁ l (Quotient.mk S x) (Quotient.mk S y) := by
    refine Fin.lastCases ?_ ?_ l
    · have read₁ : M₃ (Fin.last (b + 2)) = squareTable power := appendOne_aux _ _
      have read₂ : Y₁ (Fin.last n) = newTable power := appendOne_aux _ _
      rw [show useLabel (Fin.last n) = Fin.last (b + 2) from appendOne_aux _ _, read₁, read₂]
      exact tableRead power x y
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      have read₁ : M₃ (useLabel (Fin.castAdd 1 i)) = M₀ (labels i) := by
        simp only [M₃, M₂, M₁, useLabel, appendOne_old]
      have read₂ : Y₁ (Fin.castAdd 1 i) = Y₀ i := appendOne_old _ _ _
      rw [read₁, read₂]
      exact congrArg φ (reads i x y)
  have preserves₁ (l : Fin (n + 1)) (i j : Quotient S) (different : component i ≠ component j) :
      Y₁ l i j = 0 := by
    refine Fin.lastCases ?_ ?_ l
    · rw [show Y₁ (Fin.last n) = newTable power from appendOne_aux _ _]
      exact zeroRead power i j different
    · intro l
      rw [show l.castSucc = Fin.castAdd 1 l from Fin.ext rfl,
        show Y₁ (Fin.castAdd 1 l) = Y₀ l from appendOne_old _ _ _]
      change φ (Y l i j) = _
      rw [preserves l i j different, map_zero]
  have support₁ (i j : Quotient S) :
      Y₁ (Fin.castAdd 1 source) i j ≠ 0 ↔ component i = component j := by
    rw [show Y₁ (Fin.castAdd 1 source) = Y₀ source from appendOne_old _ _ _]
    change φ (Y source i j) ≠ 0 ↔ component i = component j
    rw [map_ne_zero, support]
  have restrict := constantDomainSupportClassStructuredFiniteQuery G.planarHomBasis
    M₃ U₀ D B₃ T useLabel tag legal (Quotient.mk S) width positive
    (fun c => (Nat.card_eq_fintype_card).trans (fibres c)) Y₁ read component selected
    preserves₁ (Fin.castAdd 1 source) support₁
  exact ⟨usePaid.comp restrict⟩

end SymPlGH.TwoSorted
