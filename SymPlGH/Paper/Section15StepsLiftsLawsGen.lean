module

public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# Lemma 15.43 (8b) over a variable `K`: objects of grade zero, the maps that have lifts, and the rules of lifts

The declarations of `Section15StepsLiftsLaws` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

variable (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T))

variable {M K d sort pc} in
/-- **The passages of the fine classes of the side `b`** through a wire `T^c` that the fine classes pass. -/
def finePassOfGen {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc T) : (b : Bool) →
    Matrix ((G × strType q T) × fineWire d b) (fineWire d b × (G × strType q T)) ℂ
  | false => W.cL
  | true => W.cR

variable {M K d sort pc} in
/-- **A string returning to a place is a wire that the fine classes pass**, cut by `l(p_c) r(p_c)`. -/
def FinePasses.asTestGen {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc T) :
    PassageTest M d (CodeFamily.Tup (shoreFamily M) sort × strType q T) :=
  ⟨(K.listChart sort).tensor (K.legString T),
    returning K sort pc T, W.cL, W.cR, W.realL, W.realR, W.onRangeL, W.onRangeR,
    W.blocks_hermL, W.blocks_hermR, W.braid, W.seed, W.seed_mem, W.seed_ne, W.seed_transparentL,
    W.seed_transparentR⟩

variable {M K d sort pc} in
theorem FinePasses.asTest_passGen {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc T) :
    W.asTestGen.pass = finePassOfGen W := by
  funext b; cases b <;> rfl

variable {M K d} in
/-- At a string returning to a place, over any list algebra. -/
theorem PassesEveryWire.atListGen {L : List FineLetter} {x₀ : stringWire d L → ℂ} (h : PassesEveryWire M d L x₀)
    {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ} {T : List Bool}
    (W : FinePasses K sort' (shoreFineWires M d) pc' T) :
    PassesUnchanged (stringPass d (finePassOfGen W) L) (returning K sort' pc' T) x₀ := by
  have e := h W.asTestGen
  rwa [FinePasses.asTest_passGen] at e

variable {M K d} in
/-- At a string returning to a place, over any list algebra. -/
theorem KeepsEveryWire.atListGen {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : KeepsEveryWire M d L e)
    {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ} {T : List Bool}
    (W : FinePasses K sort' (shoreFineWires M d) pc' T) :
    ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort' × strType q T) ℂ) ⊗ₖ e) * stringPass d (finePassOfGen W) L =
      stringPass d (finePassOfGen W) L *
        (e ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q T)
          (CodeFamily.Tup (shoreFamily M) sort' × strType q T) ℂ)) := by
  have h' := h W.asTestGen
  rwa [FinePasses.asTest_passGen] at h'

/-- **The passage of the fine classes of the side `b` through the padded string `T⁺`.** -/
abbrev paddedFinePassGen (T : List Bool) (b : Bool) :
    Matrix ((G × strType q (padded T)) × fineWire d b) (fineWire d b × (G × strType q (padded T))) ℂ :=
  finePassOfGen (FP T) b

/-- **The passage of a string of fine classes through `T⁺`**, letter by letter. -/
abbrev stringThroughGen (T : List Bool) (L : List FineLetter) :
    Matrix ((G × strType q (padded T)) × stringWire d L) (stringWire d L × (G × strType q (padded T))) ℂ :=
  stringPass d (paddedFinePassGen M K d sort pc FP T) L

/-- **The maps of the kinds (PS1) to (PS3)** of Lemma 15.43 between strings of fine classes: the passages of
Lemma 15.26 (PS1); the products and units of the two sides, their adjoints and the cups of the letters
(PS2); the realisable projections that fix a nonzero vector which every wire that the fine classes pass passes
unchanged (PS3); with identities, composites and juxtapositions. -/
inductive QMapGen {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) :
    (L L' : List FineLetter) → Matrix (stringWire d L') (stringWire d L) ℂ → Prop
  | pass (i j : Bool) : QMapGen sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j)
  | mul (b : Bool) : QMapGen sort pc FP [(b, false), (b, false)] [(b, false)] (strMul d b)
  | mulAdj (b : Bool) : QMapGen sort pc FP [(b, false)] [(b, false), (b, false)] (strMul d b)ᴴ
  | unit (b : Bool) : QMapGen sort pc FP [] [(b, false)] (strUnit d b)
  | unitAdj (b : Bool) : QMapGen sort pc FP [(b, false)] [] (strUnit d b)ᴴ
  | cup (b dualFirst : Bool) : QMapGen sort pc FP [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst)
  | cupAdj (b dualFirst : Bool) : QMapGen sort pc FP [(b, dualFirst), (b, !dualFirst)] [] (strCup d b dualFirst)ᴴ
  | proj (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      StringRealisable M d L L e → eᴴ = e → e * e = e →
      (∃ x₀ : stringWire d L → ℂ, x₀ ≠ 0 ∧ e *ᵥ x₀ = x₀ ∧ PassesEveryWire M d L x₀) →
      QMapGen sort pc FP L L e
  | id (L : List FineLetter) : QMapGen sort pc FP L L 1
  | comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
      {g : Matrix (stringWire d L'') (stringWire d L') ℂ} : QMapGen sort pc FP L L' f → QMapGen sort pc FP L' L'' g →
      QMapGen sort pc FP L L'' (g * f)
  | juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
      {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} : QMapGen sort pc FP L₁ L₁' f₁ → QMapGen sort pc FP L₂ L₂' f₂ →
      QMapGen sort pc FP (L₁ ++ L₂) (L₁' ++ L₂')
        ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂))

/-- **The vectors of an anchor** (Lemma 15.43): obtained from the vectors that are `𝟙` on every letter of a
string and from the cups of the letters by maps of the kinds (PS1) to (PS3), and their juxtapositions. -/
inductive AnchorVectorGen : (L : List FineLetter) → (stringWire d L → ℂ) → Prop
  | ones (L : List FineLetter) : AnchorVectorGen L fun _ => 1
  | cup (b dualFirst : Bool) : AnchorVectorGen [(b, dualFirst), (b, !dualFirst)] fun y => strCup d b dualFirst y ()
  | map {L L' : List FineLetter} {x : stringWire d L → ℂ} {f : Matrix (stringWire d L') (stringWire d L) ℂ} :
      AnchorVectorGen L x → QMapGen M K d sort pc FP L L' f → AnchorVectorGen L' (f *ᵥ x)
  | juxt {L₁ L₂ : List FineLetter} {x₁ : stringWire d L₁ → ℂ} {x₂ : stringWire d L₂ → ℂ} :
      AnchorVectorGen L₁ x₁ → AnchorVectorGen L₂ x₂ →
      AnchorVectorGen (L₁ ++ L₂) fun z => x₁ (stringAppendEquiv d L₁ L₂ z).1 * x₂ (stringAppendEquiv d L₁ L₂ z).2

/-- **An anchored projection** (Lemma 15.43): a realisable orthogonal projection on a string that fixes a
nonzero vector of an anchor. -/
def AnchoredGen (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) : Prop :=
  StringRealisable M d L L e ∧ eᴴ = e ∧ e * e = e ∧
    ∃ x₀ : stringWire d L → ℂ, x₀ ≠ 0 ∧ e *ᵥ x₀ = x₀ ∧ AnchorVectorGen M K d sort pc FP L x₀

/-- **The set `𝔉₁`** (Lemma 15.50), with the projections onto objects of grade zero (and so `𝔉₀` of Lemma 15.43
on objects of grade zero): the maps between strings of fine classes composed, by composition, juxtaposition and
adjoints, of the products and units of the two sides, the passages of Lemma 15.26, the cups of the letters,
anchored projections, and the realisable projections below the part of grade zero that commute with the
passages of the letters through every wire that the fine classes pass (the projections onto the objects of grade
zero of (O2), counted among the maps of `𝔉₀`). -/
inductive FineMapGen : (L L' : List FineLetter) → Matrix (stringWire d L') (stringWire d L) ℂ → Prop
  | mul (b : Bool) : FineMapGen [(b, false), (b, false)] [(b, false)] (strMul d b)
  | unit (b : Bool) : FineMapGen [] [(b, false)] (strUnit d b)
  | pass (i j : Bool) : FineMapGen [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j)
  | cup (b dualFirst : Bool) : FineMapGen [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst)
  | anchored (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      AnchoredGen M K d sort pc FP L e → FineMapGen L L e
  | objProj (L : List FineLetter) (Pz : GradeZeroString d L) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      eᴴ = e → e * e = e → Pz.P * e = e → StringRealisable M d L L e → KeepsEveryWire M d L e →
      FineMapGen L L e
  | id (L : List FineLetter) : FineMapGen L L 1
  | comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
      {g : Matrix (stringWire d L'') (stringWire d L') ℂ} : FineMapGen L L' f → FineMapGen L' L'' g → FineMapGen L L'' (g * f)
  | adjoint {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} :
      FineMapGen L L' f → FineMapGen L' L fᴴ
  | juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
      {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} : FineMapGen L₁ L₁' f₁ → FineMapGen L₂ L₂' f₂ →
      FineMapGen (L₁ ++ L₂) (L₁' ++ L₂') ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂))

/-- **An object of grade zero** (Section 15.10, (O1) and (O2)): the range of the part of grade zero `P_X` of a
string of copies of `F_L`, `F_R` and their duals (Lemma 15.30), or of a realisable projection below it that
commutes with the passages of the letters of the string through every wire that the fine classes pass; given
with an isometry `incl` onto the range. Its passages are those of the letters, compressed to the range
(`GradeZeroRangeGen.pass`, through the padded strings by the passages `FP`). -/
structure GradeZeroRangeGen (FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) where
  word : List FineLetter
  Xo : Type
  [fin : Fintype Xo]
  [dec : DecidableEq Xo]
  incl : Matrix (stringWire d word) Xo ℂ
  iso : inclᴴ * incl = 1
  part : GradeZeroString d word
  admitted : incl * inclᴴ = part.P ∨
    (part.P * (incl * inclᴴ) = incl * inclᴴ ∧ StringRealisable M d word word (incl * inclᴴ) ∧
      KeepsEveryWire M d word (incl * inclᴴ))

attribute [instance] GradeZeroRangeGen.fin GradeZeroRangeGen.dec

variable {M K d sort pc FP}

/-- The maps of the kinds (PS1) to (PS3) do not depend on the list algebra or on the place. -/
theorem QMapGen.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T)}
    {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} (h : QMapGen M K d sort pc FP L L' f) :
    QMapGen M K d sort' pc' FP' L L' f := by
  induction h with
  | pass i j => exact QMapGen.pass i j
  | mul b => exact QMapGen.mul b
  | mulAdj b => exact QMapGen.mulAdj b
  | unit b => exact QMapGen.unit b
  | unitAdj b => exact QMapGen.unitAdj b
  | cup b df => exact QMapGen.cup b df
  | cupAdj b df => exact QMapGen.cupAdj b df
  | proj L e h1 h2 h3 h4 => exact QMapGen.proj L e h1 h2 h3 h4
  | id L => exact QMapGen.id L
  | comp _ _ ih₁ ih₂ => exact QMapGen.comp ih₁ ih₂
  | juxt _ _ ih₁ ih₂ => exact QMapGen.juxt ih₁ ih₂

/-- The vectors of an anchor do not depend on the list algebra or on the place. -/
theorem AnchorVectorGen.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T)}
    {L : List FineLetter} {x : stringWire d L → ℂ} (h : AnchorVectorGen M K d sort pc FP L x) :
    AnchorVectorGen M K d sort' pc' FP' L x := by
  induction h with
  | ones L => exact AnchorVectorGen.ones L
  | cup b df => exact AnchorVectorGen.cup b df
  | map _ hf ih => exact AnchorVectorGen.map ih hf.transfer
  | juxt _ _ ih₁ ih₂ => exact AnchorVectorGen.juxt ih₁ ih₂

/-- The anchored projections do not depend on the list algebra or on the place. -/
theorem AnchoredGen.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T)}
    {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ} (h : AnchoredGen M K d sort pc FP L e) :
    AnchoredGen M K d sort' pc' FP' L e := by
  obtain ⟨h1, h2, h3, x₀, h0, hfix, hx⟩ := h
  exact ⟨h1, h2, h3, x₀, h0, hfix, hx.transfer⟩

/-- The maps of `FineMapGen` do not depend on the list algebra or on the place. -/
theorem FineMapGen.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T)}
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ} (h : FineMapGen M K d sort pc FP L L' g) :
    FineMapGen M K d sort' pc' FP' L L' g := by
  induction h with
  | mul b => exact FineMapGen.mul b
  | unit b => exact FineMapGen.unit b
  | pass i j => exact FineMapGen.pass i j
  | cup b df => exact FineMapGen.cup b df
  | anchored L e he => exact FineMapGen.anchored L e he.transfer
  | objProj L Pz e h1 h2 h3 h4 h5 => exact FineMapGen.objProj L Pz e h1 h2 h3 h4 h5
  | id L => exact FineMapGen.id L
  | comp _ _ ih₁ ih₂ => exact FineMapGen.comp ih₁ ih₂
  | adjoint _ ih => exact FineMapGen.adjoint ih
  | juxt _ _ ih₁ ih₂ => exact FineMapGen.juxt ih₁ ih₂

/-- **An object of grade zero read over another list algebra or at another place**: the same string, inclusion and
part of grade zero; (O1) and (O2) do not depend on the list algebra or on the place. -/
def GradeZeroRangeGen.reindex {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    (X : GradeZeroRangeGen M K d sort pc FP)
    (FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T)) :
    GradeZeroRangeGen M K d sort' pc' FP' :=
  ⟨X.word, X.Xo, X.incl, X.iso, X.part, X.admitted⟩

/-- **The passage of an object of grade zero through `T⁺`**: those of the letters of its string,
compressed to the range, on `X ⊗ T⁺` cut to the padded string returning to the place. -/
def GradeZeroRangeGen.pass (X : GradeZeroRangeGen M K d sort pc FP) (T : List Bool) :
    Matrix ((G × strType q (padded T)) × X.Xo) (X.Xo × (G × strType q (padded T))) ℂ :=
  ((1 : Matrix (G × strType q (padded T)) _ ℂ) ⊗ₖ X.inclᴴ) * stringThroughGen M K d sort pc FP T X.word *
    (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) *
    ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc (padded T))

/-- **The set `𝔉₀`** (Lemma 15.43): the maps between objects of grade zero that are compressions of maps
of `𝔉₁` between their strings which carry the one range into the other. -/
def F0MapGen (X X' : GradeZeroRangeGen M K d sort pc FP) (f : Matrix X'.Xo X.Xo ℂ) : Prop :=
  ∃ g, FineMapGen M K d sort pc FP X.word X'.word g ∧ g * (X.incl * X.inclᴴ) = (X'.incl * X'.inclᴴ) * g ∧
    f = X'.inclᴴ * g * X.incl

/-- **The maps of `𝔉₀` do not depend on the list algebra or on the place**: a map of `𝔉₀` between two objects of
grade zero is one between the objects read over another list algebra or at another place, and conversely. -/
theorem F0MapGen.reindex_iff {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    (FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T))
    {X X' : GradeZeroRangeGen M K d sort pc FP} {f : Matrix X'.Xo X.Xo ℂ} :
    F0MapGen (X.reindex FP') (X'.reindex FP') f ↔ F0MapGen X X' f :=
  ⟨fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩, fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩⟩

/-- **An object with its lift at the place** (Lemma 15.43(iv)): an object `Xo` with its passages `cX` through
the padded strings, its lift `X^♮` and its passages `R_{X,T}` through the strings of legs. -/
structure PlaceLiftGen (Xo : Type) [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ) where
  Λ : LiftAt K sort pc Xo cX
  R : ∀ T : List Bool, Matrix ((G × strType q T) × Λ.L) (Λ.L × (G × strType q T)) ℂ
  isPass : ∀ T, IsLiftPassage Λ T (R T)

/-- **An object of grade zero with its lift at the place** and its passages `R_{X,T}`. -/
abbrev LiftedGen (X : GradeZeroRangeGen M K d sort pc FP) := PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) X.Xo X.pass

/-- **The passage of a string of fine classes through `T⁺`, on the cut space**: `C (1 ⊗ Q)`, with `Q` the
projection onto the padded string returning to the place (the same as `C` on nonempty strings). -/
abbrev cutStringThroughGen (T : List Bool) (L : List FineLetter) :
    Matrix ((G × strType q (padded T)) × stringWire d L) (stringWire d L × (G × strType q (padded T))) ℂ :=
  stringThroughGen M K d sort pc FP T L *
    ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc (padded T))

/-- **A string of fine classes with its lift at the place** (Lemmas 15.43(iv), 15.50) and its passages. -/
abbrev LiftedStringGen (L : List FineLetter) := PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (stringWire d L)
  (fun T => cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)

variable {X X' X'' : GradeZeroRangeGen M K d sort pc FP} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- The product over `𝒩` of the lift and the strings `T`, `T'`: the projection onto
`X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')`. -/
def liftDomGen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (T T' : List Bool) :
    Matrix (Y.Λ.L × ((G × strType q T) × (G × strType q T'))) (Y.Λ.L × ((G × strType q T) × (G × strType q T'))) ℂ :=
  ((balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) ⊗ₖ
      (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
    ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      balanceWith sort (adjRight Fo sort (K.strCarrier T)) (adjLeft (Y := strType q T') Fo sort))

/-- **(L1) Letter by letter**: `R_{X,T T'} = (1 ⊗ R_{X,T'}) (R_{X,T} ⊗ 1)`, on
`X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')`, the product of the two strings over `𝒩` read on `𝒩 ⊗ T T'` by
the concatenation. -/
def rule_L1Gen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) : Prop :=
  ∀ T T' : List Bool,
    (strConcat K sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm *
      liftDomGen Y T T' =
    Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat K sort T T') * liftDomGen Y T T'

/-- **A lift of a map** `f : X → X'`: a map of bimodules `f^♮ : X^♮ → X'^♮` whose padding is
`f ⊗ 1`, that is `φ' (f ⊗ 1) = (1 ⊗ f^♮) φ` on `X ⊗ M` and `ψ' (f^♮ ⊗ 1) = (1 ⊗ f) ψ` on `X^♮ ⊗ H`. -/
def IsLiftOfGen {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (Y' : PlaceLiftGen (K := K) (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) : Prop :=
  BimodHom sort Y.Λ.bim Y'.Λ.bim fl ∧
    Y'.Λ.φ * (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ fl) * Y.Λ.φ ∧
    Y'.Λ.ψ * (fl ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ f) * Y.Λ.ψ

/-- **(L2) Lifts of maps**, for two lifted objects: every map of `𝔉₀` has exactly one lift; lifting
respects adjoints (and composition, by uniqueness); and the lifts commute with the passages through
every string. -/
def rule_L2Gen (Y : LiftedGen X) (Y' : LiftedGen X') : Prop :=
  (∀ f, F0MapGen X X' f → ∃! fl, IsLiftOfGen Y Y' f fl) ∧
  (∀ f fl, F0MapGen X X' f → IsLiftOfGen Y Y' f fl → IsLiftOfGen Y' Y fᴴ flᴴ) ∧
  (∀ f fl, F0MapGen X X' f → IsLiftOfGen Y Y' f fl →
    ∀ T, Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T)

/-- `X''` is the juxtaposition `X ⊗ X'`, by the unitary `j`. -/
def IsJuxtGen (X X' X'' : GradeZeroRangeGen M K d sort pc FP) (j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ) : Prop :=
  jᴴ * j = 1 ∧ j * jᴴ = 1 ∧ ∃ hw : X''.word = X.word ++ X'.word,
    (X.incl ⊗ₖ X'.incl) * j =
      X''.incl.submatrix ((Equiv.cast (congrArg (stringWire d) hw)).trans (stringAppendEquiv d X.word X'.word)).symm id

/-- The unitary `U : X''^♮ → X^♮ ⊗_𝒩 X'^♮` identifies the lift of the juxtaposition `X'' = X ⊗ X'` (by the unitary
`j`) with the product of the lifts over `𝒩`: onto the product, carrying the two actions, with the passages
through every string made letter by letter, and with the paddings of the product (8b): `φ''` is
`(φ ⊗ 1)(1 ⊗ φ') : X X' M → X M X'^♮ → M X^♮ X'^♮` and `ψ''` is `(ψ ⊗ 1)(1 ⊗ ψ') : X^♮ X'^♮ H → X^♮ H X' → H X X'`,
read through `U` and `j`. -/
def IsProductLiftGen {Xo' Xo'' : Type} [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo''] [DecidableEq Xo'']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {cX'' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo'') (Xo'' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (Y' : PlaceLiftGen (K := K) (pc := pc) Xo' cX') (Y'' : PlaceLiftGen (K := K) (pc := pc) Xo'' cX'')
    (j : Matrix (Xo × Xo') Xo'' ℂ) (U : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l ∧
    (∀ η, U * Y''.Λ.bim.l η = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * U) ∧
    (∀ η, U * Y''.Λ.bim.r η = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * U) ∧
    (∀ T, ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ U) * Y''.R T =
      (Y.R T ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.R T).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (U ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) ∧
    -- the padding `φ''` of the product
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ U) * Y''.Λ.φ *
        (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (Y.Λ.φ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Y'.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ∧
    -- the padding `ψ''` of the product
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j) * Y''.Λ.ψ =
      (Y.Λ.ψ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.ψ).submatrix id (Equiv.prodAssoc _ _ _) *
        (U ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

/-- **(L2), the lift of a product**: `(X ⊗ X')^♮ = X^♮ ⊗_𝒩 X'^♮`. -/
def rule_L2_productGen (Y : LiftedGen X) (Y' : LiftedGen X') (Y'' : LiftedGen X'') : Prop :=
  ∀ j, IsJuxtGen X X' X'' j → ∃ U, IsProductLiftGen Y Y' Y'' j U

/-- **(L2), the lift of a product of maps**: `(f ⊗ f')^♮ = f^♮ ⊗_𝒩 f'^♮` for maps `f : X → X₁`,
`f' : X' → X₁'` of `𝔉₀`, between the juxtapositions `X'' = X ⊗ X'` and `X₁'' = X₁ ⊗ X₁'`, read through the
identifications `U`, `U₁` of their lifts with the products of the lifts. -/
def rule_L2_tensorGen {X₁ X₁' X₁'' : GradeZeroRangeGen M K d sort pc FP} (Y : LiftedGen X) (Y' : LiftedGen X')
    (Y'' : LiftedGen X'') (Y₁ : LiftedGen X₁) (Y₁' : LiftedGen X₁') (Y₁'' : LiftedGen X₁'') : Prop :=
  ∀ (j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ) (j₁ : Matrix (X₁.Xo × X₁'.Xo) X₁''.Xo ℂ) U U₁ f f' fl fl' Fl,
    IsJuxtGen X X' X'' j → IsJuxtGen X₁ X₁' X₁'' j₁ → IsProductLiftGen Y Y' Y'' j U → IsProductLiftGen Y₁ Y₁' Y₁'' j₁ U₁ →
    F0MapGen X X₁ f → F0MapGen X' X₁' f' → IsLiftOfGen Y Y₁ f fl → IsLiftOfGen Y' Y₁' f' fl' →
    IsLiftOfGen Y'' Y₁'' (j₁ᴴ * (f ⊗ₖ f') * j) Fl → U₁ * Fl = (fl ⊗ₖ fl') * U

variable (M K sort pc) in
/-- The unit `u_E` of the host `E = (V Vᵛ)^c`: the cup of `V Vᵛ` cut by the place. -/
def hostUnitGen : G × strType q (padded []) → ℂ :=
  returning K sort pc (padded []) *ᵥ
    fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0

variable (M K sort pc) in
/-- The element `ŷ` of the host by which a central element `y` of `𝒩` acts on `M` from the right:
`ŷ = r₁(y) u_E`. -/
def hostHatGen (y : G → ℂ) : G × strType q (padded []) → ℂ :=
  junctionAt K sort [true] [false] (T := padded []) rfl y *ᵥ hostUnitGen M K sort pc

variable (M K sort pc) in
/-- **The product of the host** `m_E = ε_{V,Vᵛ}` (Lemma 15.43(i)): on two copies of `E = (V Vᵛ)^c`, cut to
the place, the two strings concatenated, the cap of the leg applied to the two letters in the middle, cut
to the place. -/
def hostMulGen : Matrix (G × strType q (padded [])) ((G × strType q (padded [])) × (G × strType q (padded []))) ℂ :=
  returning K sort pc (padded []) * hostCapMid M sort *
    strConcatTo K sort (padded []) (padded []) [true, false, true, false] rfl *
    (returning K sort pc (padded []) ⊗ₖ returning K sort pc (padded []))

variable (M K sort pc) in
/-- **A central element of the host**: a vector of `E` that commutes with every vector of `E` for the
product of the host. -/
def HostCentralGen (h : G × strType q (padded []) → ℂ) : Prop :=
  returning K sort pc (padded []) *ᵥ h = h ∧
    ∀ h' : G × strType q (padded []) → ℂ, returning K sort pc (padded []) *ᵥ h' = h' →
      hostMulGen M K sort pc *ᵥ (fun p => h p.1 * h' p.2) = hostMulGen M K sort pc *ᵥ (fun p => h' p.1 * h p.2)

variable (M K sort pc) in
/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)): it carries central elements of `𝒩`
to central elements of the host, is multiplicative, and is a bijection of the two centres. -/
def hostHat_centresGen : Prop :=
  (∀ y, ListCentral M sort y → HostCentralGen M K sort pc (hostHatGen M K sort pc y)) ∧
  (∀ y y', ListCentral M sort y → ListCentral M sort y' →
    hostHatGen M K sort pc (CodeFamily.frameProd (shoreFamily M) sort y y') =
      hostMulGen M K sort pc *ᵥ (fun p => hostHatGen M K sort pc y p.1 * hostHatGen M K sort pc y' p.2)) ∧
  (∀ h, HostCentralGen M K sort pc h → ∃! y, ListCentral M sort y ∧ hostHatGen M K sort pc y = h)

/-- The passage of an object of grade zero through a wire `T^c` that the fine classes pass, by the
passages `W` of the fine classes: those of the letters of its string, compressed to the range. -/
def GradeZeroRangeGen.passAt (X : GradeZeroRangeGen M K d sort pc FP) {T : List Bool}
    (W : FinePasses K sort (shoreFineWires M d) pc T) :
    Matrix ((G × strType q T) × X.Xo) (X.Xo × (G × strType q T)) ℂ :=
  ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ X.inclᴴ) * stringPass d (finePassOfGen W) X.word *
    (X.incl ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))

/-- **(L3) The own place**: `y ↦ ŷ` is an isomorphism of the centres; the two actions of a central element
`y` on `X^♮` agree if and only if `ŷ` is transparent for the passage of `X` through the host; for `y = p_c`
they agree, `p_c X^♮ = p_c 𝒩 ⊗ X` (by `W`), and the passage `R_{X,T}`, cut by `p_c` at both ends, is the
passage of `X` through the string `T^c` returning to the place, by the passages `FPc` of Lemma 15.39. -/
def rule_L3Gen (Y : LiftedGen X)
    (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T) : Prop :=
  hostHat_centresGen M K sort pc ∧
  (∀ y : G → ℂ, ListCentral M sort y →
    (Y.Λ.bim.l y = Y.Λ.bim.r y ↔ Transparent (X.pass []) (hostHatGen M K sort pc y))) ∧
  Y.Λ.bim.l pc = Y.Λ.bim.r pc ∧
  ∃ W : Matrix Y.Λ.L (G × X.Xo) ℂ, Wᴴ * W = listLeft Fo sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) ∧
    W * Wᴴ = Y.Λ.bim.l pc ∧ (∀ η, W * (listLeft Fo sort η ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) = Y.Λ.bim.l η * W) ∧
    -- the passage `R_{X,T}`, cut by `p_c` at both ends, is the passage of Lemma 15.39 through `T^c`
    ∀ T : List Bool,
      Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) *
          ((W * Matrix.of fun (p : G × X.Xo) (x : X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
            (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc T) =
      balanceWith sort (adjRight Fo sort (K.strCarrier T)) Y.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (W * Matrix.of fun (p : G × X.Xo) (x : X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
        X.passAt (FPc T) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc T)

/-- **(15.relrule)**: the passage of the lift through `T` commutes with `E`. -/
def relRuleGen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ) : Prop :=
  Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T

variable (M K sort) in
/-- A map between strings with lists adjoined commutes with the two actions of `𝒩`. -/
def ActsCommuteGen (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) : Prop :=
  ∀ η, f * adjLeft Fo sort η = adjLeft Fo sort η * f ∧
    f * adjRight Fo sort (K.strCarrier T) η =
      adjRight Fo sort (K.strCarrier T') η * f

/-- **(L4) The projection rule**: for every realisable idempotent `E` of `𝒩 ⊗ T` that commutes with the
two actions, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`. (The form for a string of wires, each the range of a
realisable projection on a string of legs that commutes with the two actions, is the case of the
concatenated string, by (L1).) -/
def rule_L4Gen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) : Prop :=
  ∀ (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ),
    K.Realisable sort T T E → E * E = E → ActsCommuteGen M K sort T T E → relRuleGen Y T E

/-- **(15.anchor)**: `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`. -/
def anchorRuleGen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) : Prop :=
  Y.R T' * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T

/-- **The lift passes `g : 𝒩 → 𝒩 ⊗ T` unchanged**: `R_{X,T} (1 ⊗ g) = g ⊗ 1` on `X^♮`, with
`X^♮ = X^♮ ⊗_𝒩 𝒩 = 𝒩 ⊗_𝒩 X^♮`. -/
def LiftPassesUnchangedGen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (T : List Bool) (g : Matrix (G × strType q T) G ℂ) : Prop :=
  Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) =>
      if p.1 = x then (1 : ℂ) else 0) =
    (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
      (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0)

/-- **(L5) The anchor rule**: for a realisable map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with the two
actions and a map `g : 𝒩 → 𝒩 ⊗ T` that commutes with the two actions, with `f g ≠ 0`, such that the
lift passes `g` and `f g` unchanged, `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`, and the same for `f^*`. -/
def rule_L5Gen (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) : Prop :=
  ∀ (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ),
    K.Realisable sort T T' f → ActsCommuteGen M K sort T T' f →
    (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) →
    (∀ η, g * listRight Fo sort η = adjRight Fo sort (K.strCarrier T) η * g) →
    f * g ≠ 0 → LiftPassesUnchangedGen Y T g → LiftPassesUnchangedGen Y T' (f * g) →
    anchorRuleGen Y T T' f ∧ anchorRuleGen Y T' T fᴴ

end SymPlGH.Paper.Section15Steps
