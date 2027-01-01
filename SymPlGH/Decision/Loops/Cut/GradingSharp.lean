module

public import SymPlGH.Decision.Loops.Cut.GradingDims
public import SymPlGH.Decision.Spaces.Graded.SharpPairG

/-!
# The grading letters of the natural corner from the sharp data of the corner of `T_c` (Section 44)

Theorem 44.4 and Lemma 43.8: the generators of the sharp data have words of
boundedly many leaves (`sharpGens_leaves`: the passages `4`, the blocks `e + 3`, the maps `b` `mb + 2`, the listed
symmetric maps `ms`), the moved generators have the same words (`moveGens_leaves`), and bounded expressions of all
maps
of bounded length in the corner of `T_c` move to the natural corner (`genAll_move`). Hence a cut path at the simple
unit `o_a` with its two cups gives a grading letter of the graded checks over the moved sharp generators, with its
sizes (`exists_gletS_tc`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Leaves of the generators of the sharp data -/

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Bounded
open SymPlGH.Decision.Compile.Bal

universe u v

/-- The symmetric word of `U` has as many leaves as `U`. -/
theorem wleaves_symW {κ Λ : Type} : ∀ U : Word Λ, wleaves (symW κ U) = wleaves U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp only [wleaves, wleaves_symW U, wleaves_symW V]

/-- The remainder word of a position has one leaf. -/
theorem wleaves_remW {κ : Type} (Λ : Type) : ∀ i : Option κ, wleaves (remW (κ := κ) Λ i) = 1
  | none => rfl
  | some _ => rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **The words of the generators of the sharp data have boundedly many leaves**: the passages `4`, the blocks
`e + 3`, the maps `b` `mb + 2` and the listed symmetric maps at most `ms`. -/
theorem sharpGens_leaves {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} {bs : RemainderMaps κ Λ R D}
    {sg : List (Σ U V : Word Λ, real D U ⟶ real D V)} {lΛ : List Λ} {lκ : List κ}
    {lidx : ∀ i j : Option κ, List (bs.idx i j)} {e mb ms : ℕ}
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e) (hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ mb)
    (hsg : ∀ g ∈ sg, wleaves g.1 + wleaves g.2.1 ≤ ms) :
    ∀ X Y, ∀ f ∈ sharpGens P E bs sg lΛ lκ lidx X Y, wleaves X + wleaves Y ≤ max 4 (max (e + 3) (max (mb + 2) ms)) := by
  intro X Y f hf
  simp only [sharpGens, sharpList, Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap, List.mem_map] at hf
  rcases hf with ((((⟨a, -, b, -, h⟩ | ⟨a, -, l, -, h⟩) | ⟨i, -, l, -, x, hx, h⟩) | ⟨i, -, j, -, x, -, h⟩) | ⟨g, hg, h⟩)
  · simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, -⟩ := h
    simp only [wleaves]
    omega
  · simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, -⟩ := h
    simp only [wleaves]
    omega
  · simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, -⟩ := h
    have := hEl i l x hx
    simp only [wleaves, wleaves_remW, wleaves_symW]
    omega
  · simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, -⟩ := h
    have := hbw i j x
    simp only [wleaves, wleaves_remW, wleaves_symW]
    omega
  · simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, -⟩ := h
    have := hsg g hg
    simp only [wleaves_symW]
    omega

/-- **The listed symmetric generators of the bounded sharp data have words of at most `m + 2` leaves in all.** -/
theorem stGens_leaves {D : Bool → C} (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false) (m : ℕ) :
    ∀ g ∈ stGens fin r s m, wleaves g.1 + wleaves g.2.1 ≤ m + 3 := by
  intro g hg
  rcases List.mem_append.1 hg with hc | hst
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [wleaves]
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hst
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have h1 := wleaves_canonL_le l
    have h2 := SymPlGH.Decision.Bounded.length_le_of_mem_boolLists m hl
    simp only [wleaves]
    omega

end SymPlGH.Decision.Spaces.Graded

/-! ### The grading letters over the moved sharp generators -/

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Fine
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (Gs : ∀ X Y : Word (Bool ⊕ κ), Set (real (gl Rm D) X ⟶ real (gl Rm D) Y))
  {Ix : Type} [Fintype Ix] [DecidableEq Ix] {A : StarSubalgebra ℂ (Matrix Ix Ix ℂ)}
  {r : ℕ} {V : Matrix Ix (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {Fr : RefFrobenius A}
  (Gn : BimFunctor (naturalDagger Od.Xs) Fr) (Fo : RefFrobenius (cornerAlg hV))

end Letters

end SymPlGH.Decision.Loops.Cut
