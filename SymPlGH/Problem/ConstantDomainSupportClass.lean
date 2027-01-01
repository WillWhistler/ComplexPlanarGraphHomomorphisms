module

public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.Ordered.OrderedSupportComponentQuery
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.Source.SourceUnarySupportBatch
public import SymPlGH.Problem.Source.SourceLabelAliasBatch

/-!
# A support component of a prescribed-domain class palette

A selected complete-support table pays the component equality
label by product interpolation. The uniform class reduction and
the rooted component reduction then act on the same finite roster.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.MixedRootedClass
open SymPlGH.Reduction.Exact
open scoped Classical

variable {q b u dt n dimension : ℕ}
variable {K I A : Type} [Field K] [Algebra ℚ K] [Fintype I] [Fintype A]

/-- A fixed support component of a quotient language has an exact
query to the original typed roster. The finitely many original
labels are present together and preserve the support partition.
The named label supplies equality of the component, without pins
to individual colours. -/
def constantDomainSupportClassStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (classOf : D tag → I) (width : ℕ) (positive : 0 < width)
    (fibres : ∀ a : I, Nat.card {i : D tag // classOf i = a} = width)
    (Y : Fin n → Matrix I I K)
    (reads : ∀ l (i j : D tag), M (labels l) i.val j.val = Y l (classOf i) (classOf j))
    (component : I → A) (chosen : A)
    (preserves : ∀ l i j, component i ≠ component j → Y l i j = 0)
    (source : Fin n) (support : ∀ i j, Y source i j ≠ 0 ↔ component i = component j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid n 0} =>
        totalEvaluation (supportComponentTables Y component chosen) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let same : Fin dt → Fin dt → Prop := fun x y => x = tag ∧ y = tag
  let E : Matrix I I K := fun i j => if component i = component j then 1 else 0
  let indicator : Matrix (Fin q) (Fin q) K := fun i j => if M (labels source) i j = 0 then 0 else 1
  let M' := appendOne M indicator
  let B' := appendOne B same
  let Y' := appendOne Y E
  let liftLabel : Fin (n + 1) → Fin (b + 1) :=
    appendOne (fun l => Fin.castAdd 1 (labels l)) (Fin.last b)
  have pays := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T same indicator (labels source)
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact placed source)
    (fun i j zero => by simp [indicator, zero])
    (supportUnary_hasProductMaps (fun p : Fin q × Fin q => M (labels source) p.1 p.2))
  have liftPlaced (l : Fin (n + 1)) : B' (liftLabel l) tag tag := by
    refine Fin.lastCases ?_ ?_ l
    · simp only [liftLabel, B', appendOne_aux, same, and_self]
    · intro l
      rw [show l.castSucc = Fin.castAdd 1 l from Fin.ext rfl]
      simpa only [liftLabel, B', appendOne_old] using placed l
  have liftRead (l : Fin (n + 1)) (i j : D tag) :
      M' (liftLabel l) i.val j.val = Y' l (classOf i) (classOf j) := by
    refine Fin.lastCases ?_ ?_ l
    · have mask : M' (Fin.last b) = indicator := appendOne_aux _ _
      have maskClass : Y' (Fin.last n) = E := appendOne_aux _ _
      rw [show liftLabel (Fin.last n) = Fin.last b from appendOne_aux _ _, mask, maskClass]
      rw [show indicator i.val j.val = (if Y source (classOf i) (classOf j) = 0 then 0 else 1) by
        simp only [indicator, reads source i j]]
      by_cases equal : component (classOf i) = component (classOf j)
      · simp [E, equal, (support _ _).mpr equal]
      · have zero := not_ne_iff.mp (fun h => equal ((support _ _).mp h))
        simp [E, equal, zero]
    · intro k
      rw [show k.castSucc = Fin.castAdd 1 k from Fin.ext rfl,
        show liftLabel (Fin.castAdd 1 k) = Fin.castAdd 1 (labels k) from appendOne_old _ _ _,
        show M' (Fin.castAdd 1 (labels k)) = M (labels k) from appendOne_old _ _ _,
        show Y' (Fin.castAdd 1 k) = Y k from appendOne_old _ _ _]
      exact reads k i j
  let quotient := constantDomainClassPaletteStructuredFiniteQuery basis M' U D B' T
    liftLabel tag liftPlaced classOf width positive fibres Y' liftRead
  have preserves' (l : Fin (n + 1)) (i j : I) (different : component i ≠ component j) :
      Y' l i j = 0 := by
    refine Fin.lastCases ?_ ?_ l
    · rw [show Y' (Fin.last n) = E from appendOne_aux _ _]
      simp only [E, ite_eq_right different]
    · intro l
      rw [show l.castSucc = Fin.castAdd 1 l from Fin.ext rfl,
        show Y' (Fin.castAdd 1 l) = Y l from appendOne_old _ _ _]
      exact preserves l i j different
  let restrict := orderedSupportComponentStructuredFiniteQuery basis Y' component chosen
    preserves' (Fin.last n) (fun i j => congrFun (congrFun (appendOne_aux Y E) i) j)
  let includeLabel (l : Fin n) := Fin.castAdd 1 l
  have keep : supportComponentTables Y' component chosen ∘ includeLabel =
      supportComponentTables Y component chosen := by
    funext l i j
    change Y' (Fin.castAdd 1 l) i.val j.val = Y l i.val j.val
    rw [show Y' (Fin.castAdd 1 l) = Y l from appendOne_old _ _ _]
  have old := binaryRelabelStructuredFiniteQuery basis includeLabel
    (supportComponentTables Y' component chosen) (fun l : Fin 0 => l.elim0) (fun _ => 1)
  rw [keep] at old
  exact pays.comp (quotient.comp (restrict.comp old))

end PlanarHom.Complexity.MixedCode
