module

public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# The maps of `𝔉₁` and `𝔉₀` with the conjugate passages

For the second structure of piece labels `J′` (Lemma 15.66) the product is composed of `cp*`, of the
conjugate `ū` of the passage of Step 1, of the passages of Step 1 and of the anchored projection of `J′`.
The conjugate passages are adjoined to the generators of `𝔉₁`:

* `FineMapC`: the maps of `FineMap` (`𝔉₁` of Lemma 15.50) with the generator `passConj i j`, the entrywise
  conjugate `ū` of the passage `strPass d i j` of Step 1;
* `F0MapC`: the compressions of maps of `FineMapC` between objects of grade zero (as `F0Map`, Lemma 15.43);
* `FineMapC.ofFineMap`, `F0MapC.ofF0Map`: every map of `𝔉₁`, `𝔉₀` is one; `FineMapC.transfer`,
  `F0MapC.reindex_iff`: they do not depend on the list algebra or on the place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))

/-- **The set `𝔉₁` with the conjugate passages** (Lemma 15.66): the generators of `FineMap` and the entrywise
conjugates `ū` of the passages of Step 1, closed under composition, adjoints and juxtaposition. -/
inductive FineMapC : (L L' : List FineLetter) → Matrix (stringWire d L') (stringWire d L) ℂ → Prop
  | mul (b : Bool) : FineMapC [(b, false), (b, false)] [(b, false)] (strMul d b)
  | unit (b : Bool) : FineMapC [] [(b, false)] (strUnit d b)
  | pass (i j : Bool) : FineMapC [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j)
  | passConj (i j : Bool) :
      FineMapC [(i, false), (j, false)] [(j, false), (i, false)] ((strPass d i j).map (starRingEnd ℂ))
  | cup (b dualFirst : Bool) : FineMapC [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst)
  | anchored (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      Anchored M d sort pc FP L e → FineMapC L L e
  | objProj (L : List FineLetter) (Pz : GradeZeroString d L) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      eᴴ = e → e * e = e → Pz.P * e = e → StringRealisable M d L L e → KeepsEveryWire M d L e →
      FineMapC L L e
  | id (L : List FineLetter) : FineMapC L L 1
  | comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
      {g : Matrix (stringWire d L'') (stringWire d L') ℂ} : FineMapC L L' f → FineMapC L' L'' g →
      FineMapC L L'' (g * f)
  | adjoint {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} :
      FineMapC L L' f → FineMapC L' L fᴴ
  | juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
      {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} : FineMapC L₁ L₁' f₁ → FineMapC L₂ L₂' f₂ →
      FineMapC (L₁ ++ L₂) (L₁' ++ L₂')
        ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂))

variable {M d sort pc FP}

/-- Every map of `𝔉₁` is a map of `𝔉₁` with the conjugate passages. -/
theorem FineMapC.ofFineMap {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (h : FineMap M d sort pc FP L L' g) : FineMapC M d sort pc FP L L' g := by
  induction h with
  | mul b => exact FineMapC.mul b
  | unit b => exact FineMapC.unit b
  | pass i j => exact FineMapC.pass i j
  | cup b df => exact FineMapC.cup b df
  | anchored L e he => exact FineMapC.anchored L e he
  | objProj L Pz e h1 h2 h3 h4 h5 => exact FineMapC.objProj L Pz e h1 h2 h3 h4 h5
  | id L => exact FineMapC.id L
  | comp _ _ ih₁ ih₂ => exact FineMapC.comp ih₁ ih₂
  | adjoint _ ih => exact FineMapC.adjoint ih
  | juxt _ _ ih₁ ih₂ => exact FineMapC.juxt ih₁ ih₂

/-- The maps of `FineMapC` do not depend on the list algebra or on the place. -/
theorem FineMapC.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)}
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ} (h : FineMapC M d sort pc FP L L' g) :
    FineMapC M d sort' pc' FP' L L' g := by
  induction h with
  | mul b => exact FineMapC.mul b
  | unit b => exact FineMapC.unit b
  | pass i j => exact FineMapC.pass i j
  | passConj i j => exact FineMapC.passConj i j
  | cup b df => exact FineMapC.cup b df
  | anchored L e he => exact FineMapC.anchored L e he.transfer
  | objProj L Pz e h1 h2 h3 h4 h5 => exact FineMapC.objProj L Pz e h1 h2 h3 h4 h5
  | id L => exact FineMapC.id L
  | comp _ _ ih₁ ih₂ => exact FineMapC.comp ih₁ ih₂
  | adjoint _ ih => exact FineMapC.adjoint ih
  | juxt _ _ ih₁ ih₂ => exact FineMapC.juxt ih₁ ih₂

/-- **The set `𝔉₀` with the conjugate passages**: the maps between objects of grade zero that are compressions of
maps of `FineMapC` between their strings which carry the one range into the other. -/
def F0MapC (X X' : GradeZeroRange M d sort pc FP) (f : Matrix X'.Xo X.Xo ℂ) : Prop :=
  ∃ g, FineMapC M d sort pc FP X.word X'.word g ∧ g * (X.incl * X.inclᴴ) = (X'.incl * X'.inclᴴ) * g ∧
    f = X'.inclᴴ * g * X.incl

/-- Every map of `𝔉₀` is a map of `𝔉₀` with the conjugate passages. -/
theorem F0MapC.ofF0Map {X X' : GradeZeroRange M d sort pc FP} {f : Matrix X'.Xo X.Xo ℂ} (h : F0Map X X' f) :
    F0MapC X X' f :=
  let ⟨g, hg, hc, hf⟩ := h
  ⟨g, FineMapC.ofFineMap hg, hc, hf⟩

/-- The maps of `F0MapC` do not depend on the list algebra or on the place. -/
theorem F0MapC.reindex_iff {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T))
    {X X' : GradeZeroRange M d sort pc FP} {f : Matrix X'.Xo X.Xo ℂ} :
    F0MapC (X.reindex FP') (X'.reindex FP') f ↔ F0MapC X X' f :=
  ⟨fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩, fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩⟩

end SymPlGH.Paper.Section15Steps
