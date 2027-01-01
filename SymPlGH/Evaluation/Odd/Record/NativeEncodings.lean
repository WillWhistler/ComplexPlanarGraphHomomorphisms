module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireEncVec
public import SymPlGH.Evaluation.Odd.Record.NativeStates

/-!
# The encodings and the leaves of a table read on the native span (Section 44)

Section 44 (the encoding `j(p) = η ⊗ p`; at a leaf `U_g = σ̂ π_g^*`, whose columns sum to `j(σ)`; the
ambient arrows are the spans of the native diagrams).

For a realized chain datum `D` with twisted lines `Tl`, read on the native span of its actual class (`D.native`,
`G.native act`, `Tl.native`):

* `nativeEnc`: **the encodings of the letters read on the native span** are those of the letters of `D`, the realized
  letters of the native chain datum being those of `D`; they are orthonormal over the reference from the right
  (`nativeEnc_rorth`), fixed by the twisted unitaries of the native lines (`nativeEnc_twist_fix`) and split the realized
  cups of the native chain datum (`native_cupVal`) when the encodings of `D` are, and their encoded literal states are
  those of `D` (`native_encVec`);
* `native_leaf_sum`: **the columns of the slot leaves of a row sum to its encoded literal state** over the words of the
  wires on the native span: the slot leaves of the twisted lines of `D`, with the encoded literal states of `D` as
  columns, read through `wireRead` on the native span, sum at every row to the encoded literal state of the row over
  the words of the wires (`wireLeafCol_sum` with `wireLeafCol_wireEnc`).

The letters and words of the native chain datum are recursions on a variable letter or word; their native and
underlying forms agree by unfolding them, done without smart unfolding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec)
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F} {n : ℕ}

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The encodings of the letters read on the native span**: those of the letters of `D`, the realized letters of the
native chain datum being those of `D`. -/
def nativeEnc (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) :
    ∀ b, Fin n → ((G.native act).obj (D.native.letter b)).bim.ι → ℂ :=
  enc

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The encodings read on the native span are orthonormal over the reference from the right** when those of `D`
are. -/
theorem nativeEnc_rorth (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ)
    (h : ∀ b i j (x : K), star (enc b j) ⬝ᵥ ((G.obj (D.letter b)).bim.right (MulOpposite.op x) *ᵥ enc b i) =
      if i = j then F.τ x else 0)
    (b : Bool) (i j : Fin n) (x : K) :
    star (nativeEnc enc b j) ⬝ᵥ
        (((G.native act).obj (D.native.letter b)).bim.right (MulOpposite.op x) *ᵥ nativeEnc enc b i) =
      if i = j then F.τ x else 0 :=
  h b i j x

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The twisted unitaries of the native lines fix the encodings read on the native span** when the twisted
unitaries of the lines fix those of `D`. -/
theorem nativeEnc_twist_fix (Tl : TwistLines D G) (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ)
    (h : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i) (g : Tl.native.Gl) (b : Bool) (i : Fin n) :
    ((Tl.native (act := act)).twist g b).U *ᵥ nativeEnc enc b i = nativeEnc enc b i :=
  h g b i

/-- **The realized cups of the native chain datum split by the encodings read on the native span** as those of `D`
split by the encodings of `D`. -/
theorem native_cupVal (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) (c : Bool → Fin n → Fin n → ℂ)
    (h : ∀ b, mat (TwistLines.realCup D G b) *ᵥ unitVec F =
      ∑ i, ∑ j, c b i j • balancedVec (enc b i) (enc (!b) j)) (b : Bool) :
    mat (TwistLines.realCup D.native (G.native act) b) *ᵥ unitVec F =
      ∑ i, ∑ j, c b i j • balancedVec (nativeEnc enc b i) (nativeEnc enc (!b) j) := by
  cases b
  · exact h false
  · exact h true

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The encoded literal states read on the native span are those of `D`.** -/
theorem native_encVec (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) (T : List Bool) (σ : FM) :
    encVec (G.native act) D.native (nativeEnc enc) T σ = encVec G D enc T σ :=
  rfl

/-- The slot permutations of the native lines are those of the lines. -/
instance TwistLines.fintypeNativeGl (Tl : TwistLines D G) [Fintype Tl.Gl] : Fintype (Tl.native (act := act)).Gl :=
  inferInstanceAs (Fintype Tl.Gl)

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec)
open scoped TensorProduct Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F} {n : ℕ}
  {Pk : Type} {S : Pk → D.native.ProbeSide} [D.native.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk)

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The columns of the slot leaves of a row sum to its encoded literal state over the words of the wires on the
native span** (Section 44): the slot leaves of the twisted lines of `D` with the encoded
literal states of `D` as columns, read on the native span through `wireRead`, sum at every row to the encoded literal
state of the row over the words of the wires, for elements `e g` summing to `1 ⊗ 1`. -/
theorem native_leaf_sum (Tl : TwistLines D G) [Fintype Tl.Gl] (e : Tl.Gl → K ⊗[ℂ] K)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (hsum : ∑ g, e g = 1 ⊗ₜ 1) (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool) (σ : ι → FM)
    (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) (ρ : ι) :
    ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
      mat (wireLeaves X kP kQ (Tl.native (act := act))
          (Tl.nativeLeaves (TwistLines.slotLeaves Tl e he ι wd fun ρ' => encVec G D enc (wd ρ') (σ ρ'))) i.1 ≫
        eqToHom (congrArg (fun r => (aWordsRealization (G.native act) (lobj X)).obj
          ((wireWordsChainData X kP kQ).wordObj (wd r))) i.2)) *ᵥ unitVec F =
      encVec (aWordsRealization (G.native act) (lobj X)) (wireWordsChainData X kP kQ)
        (wireEnc X kP kQ (G.native act) (nativeEnc enc)) (wd ρ) (σ ρ) := by
  have hcol : (fun ρ' => encVec G D enc (wd ρ') (σ ρ')) = fun ρ' =>
      wireLeafCol X kP kQ (G.native act) (wireEnc X kP kQ (G.native act) (nativeEnc enc)) (wd ρ') (σ ρ') :=
    funext fun ρ' => ((wireLeafCol_wireEnc X kP kQ (G.native act) (nativeEnc enc) (wd ρ') (σ ρ')).trans
      (native_encVec enc (wd ρ') (σ ρ'))).symm
  rw [hcol]
  exact wireLeafCol_sum X kP kQ (G.native act) (wireEnc X kP kQ (G.native act) (nativeEnc enc)) Tl.native e he hsum
    ι wd σ ρ

end SymPlGH.Evaluation.Odd.Detectors.Alpha
