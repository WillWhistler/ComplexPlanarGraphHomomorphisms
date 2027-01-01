module

public import SymPlGH.Hardness.Sorted.CyclesAccess
public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Problem.BoundaryGraphValue
public import SymPlGH.Problem.PromisePayment

/-!
# Tied edges at every weight

See Section 33. A tied edge of Cycles is Walsh-diagonal with
eigenvalues `2^e ∏ᵢ w(g(i), cᵢ)`; read entrywise it is the tied table
`∏ᵢ v(g(i), [xᵢ = yᵢ])` with `v(g, true) = w(g,0) + w(g,1)` and
`v(g, false) = w(g,0) − w(g,1)` (`tiedEdge_eq_tiedBinaryWeight`). The zero
binary is the tied edge of weight zero.

At label level, over any colour type `C` read into the cube by a map `κ`, a
neutral label reading the prime tied table pulled back along `κ` pays every
finite family of pulled-back tied tables masked by its support
(`binaryPaletteAccessOn_appendTied_of_prime`), and a zero-free point of the
all-ones component of the mixed frame of the neutral labels is paid
(`binaryPaletteAccessOn_appendPoint`), on any charge promise. On the cube a
tied binary frame on that mixed frame supplies the prime table
(`exists_promisePaidTiedWeights_of_liftedMixedFrame`). Hence a plane Holant palette that compiles into graphs over the
labels and the tied tables has access (`atomPaletteAccess_of_tiedFrame`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.Core
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}

/-- The entrywise weights of a tied edge. -/
def tiedPrimal (w : G → Bool → ℂ) : G × Bool → ℂ :=
  fun p => if p.2 then w p.1 false + w p.1 true else w p.1 false - w p.1 true

/-- **A tied edge is a tied table.** -/
theorem tiedEdge_eq_tiedBinaryWeight (group : Fin e → G) (w : G → Bool → ℂ) (x y : Cube e) :
    tiedEdge group w x y = tiedBinaryWeight group (tiedPrimal w) x y := by
  simp only [tiedEdge, Matrix.of_apply, tiedWeight, booleanCharacter, tiedBinaryWeight]
  have factor (c : Cube e) :
      (∏ i, w (group i) (c i)) *
        ((∏ i, if x i then (if c i then (-1 : ℂ) else 1) else 1) *
          ∏ i, if y i then (if c i then (-1 : ℂ) else 1) else 1) =
      ∏ i, (w (group i) (c i) * ((if x i then (if c i then (-1 : ℂ) else 1) else 1) *
          (if y i then (if c i then (-1 : ℂ) else 1) else 1))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [factor]
  rw [← Fintype.prod_sum (fun i b => w (group i) b *
    ((if x i then (if b then (-1 : ℂ) else 1) else 1) * (if y i then (if b then (-1 : ℂ) else 1) else 1)))]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fintype.sum_bool, tiedPrimal]
  cases x i <;> cases y i <;> simp <;> ring

variable {h d b t a : ℕ} {L : Type} [Fintype G] [Field L] [NeZero (2 : L)]

section Labels

variable {C : Type} [Fintype C] {K : Type} [Field K]

open PlanarHom.ProductCompatibility in
/-- Product compatibility is kept by reading both tables through a map, on
the support of the source. -/
theorem hasProductMaps_of_read {I J : Type} (A B : J → K) (A' B' : I → K) (f : I → J)
    (h : HasProductMaps A B) (readA : ∀ i, A' i ≠ 0 → A' i = A (f i))
    (readB : ∀ i, A' i ≠ 0 → B' i = B (f i)) : HasProductMaps A' B' := by
  apply hasProductMaps_of_compatible
  have c := compatible_of_hasProductMaps A B h
  intro xs ys hlen hxs hys heq
  have mapA : ∀ zs : List I, (∀ i ∈ zs, A' i ≠ 0) → (zs.map A').prod = ((zs.map f).map A).prod := by
    intro zs hz
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi => readA i (hz i hi))
  have mapB : ∀ zs : List I, (∀ i ∈ zs, A' i ≠ 0) → (zs.map B').prod = ((zs.map f).map B).prod := by
    intro zs hz
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i hi => readB i (hz i hi))
  have liveA : ∀ zs : List I, (∀ i ∈ zs, A' i ≠ 0) → ∀ j ∈ zs.map f, A j ≠ 0 := by
    intro zs hz j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rw [← readA i (hz i hi)]
    exact hz i hi
  rw [mapB xs hxs, mapB ys hys]
  exact c (xs.map f) (ys.map f) (by simpa using hlen) (liveA xs hxs) (liveA ys hys)
    (by rw [← mapA xs hxs, ← mapA ys hys]; exact heq)

/-- **Tied tables from a prime label, at label level.** A neutral label that
reads, on its support, the prime tied table pulled back along `κ : C → Cube e`
pays every finite family of tied tables pulled back along `κ` and masked by
its support, on any charge promise. -/
theorem binaryPaletteAccessOn_appendTied_of_prime (Pr : ChargePromise)
    (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (old : Fin b) (neutral : charge old = 0)
    (κ : C → Cube e) (group : Fin e → G) (prime : G × Bool → ℕ) (hprime : ∀ j, (prime j).Prime)
    (separate : Function.Injective prime)
    (read : ∀ x y, M old x y ≠ 0 →
      M old x y = tiedBinaryWeight group (fun j => (prime j : F.K)) (κ x) (κ y))
    (access : SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn (Pr.valid charge) host F M)
    (weight : Fin a → G × Bool → F.K) :
    SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn (Pr.valid (appendFamily charge (fun _ : Fin a => 0)))
      host F (appendFamily M (fun j => Matrix.of fun x y =>
        if M old x y = 0 then 0 else tiedBinaryWeight group (weight j) (κ x) (κ y))) := by
  let _ : CharZero F.K := F.charZero
  let N (j : Fin a) (_ : Fin 1) : Matrix C C F.K := fun x y =>
    if M old x y = 0 then 0 else tiedBinaryWeight group (weight j) (κ x) (κ y)
  have zero (j : Fin a) (i : Fin 1) (x y : C) (hz : M old x y = 0) : N j i x y = 0 := by
    simp only [N, hz, ↓reduceIte]
  have products (j : Fin a) (i : Fin 1) : PlanarHom.ProductCompatibility.HasProductMaps
      (fun p : C × C => M old p.1 p.2) (fun p => N j i p.1 p.2) :=
    hasProductMaps_of_read _ _ _ _ (fun p : C × C => (κ p.1, κ p.2))
      (tiedBinaryWeight_hasProductMaps group prime hprime separate (weight j))
      (fun p hp => read p.1 p.2 hp)
      (fun p hp => by simp only [N, hp, ↓reduceIte])
  obtain ⟨pay⟩ := exists_promiseAppendSpecializedProductRosterQuery Pr F.planarHomBasis M charge N
    (fun _ => old) (fun _ => neutral) zero products
  have familyRead : (fun j : Fin a => Matrix.of fun x y => ∏ i : Fin 1, N j i x y) =
      (fun j => Matrix.of fun x y =>
        if M old x y = 0 then 0 else tiedBinaryWeight group (weight j) (κ x) (κ y)) := by
    funext j
    apply Matrix.ext
    intro x y
    simp only [Matrix.of_apply, Fin.prod_univ_one, N]
  rw [familyRead] at pay
  obtain ⟨query⟩ := access
  exact ⟨query.comp pay⟩

/-- **A zero-free component point is paid, at label level.** -/
theorem binaryPaletteAccessOn_appendPoint (Pr : ChargePromise)
    (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b) (allowed : Pr.SidesOK (fun l i => charge (sides l i)))
    (A : Matrix C C F.K)
    (member : A ∈ matrixAllOnesComponent
      (mixedFrame {X | ∃ l, charge l = 0 ∧ M l = X} (Set.range (Code.cycleTable M sides)))
      (mixedFrame_ones _ _))
    (zeroFree : ∀ x y, A x y ≠ 0)
    (access : SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn (Pr.valid charge) host F M) :
    SymPlGH.Hardness.Ordinary.BinaryPaletteAccessOn (Pr.valid (appendFamily charge (fun _ : Fin 1 => 0)))
      host F (appendFamily M (fun _ : Fin 1 => A)) := by
  obtain ⟨pay⟩ := exists_promisePaidMixedCofacialAllOnesFamily Pr F M charge sides allowed
    (fun _ : Fin 1 => A) (fun _ => member) (fun _ => zeroFree)
  obtain ⟨query⟩ := access
  exact ⟨query.comp pay⟩

end Labels

end SymPlGH.Hardness.Sorted.Cycles
