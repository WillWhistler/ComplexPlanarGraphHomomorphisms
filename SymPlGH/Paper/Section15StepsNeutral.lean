module

public import SymPlGH.Paper.Section15StepsGrades

/-!
# Strings of fine classes, their parts of grade zero, and (15.neutral)

* `FineLetter`: a letter of a string of fine classes, `(side, dual)`: `F_L` (`false`) or `F_R`
  (`true`), or its dual.
* `stringWire d L`: the string `L` as a wire, the product of its letters (a dual letter has the same
  coordinates, the basis of a fine wire being real); `stringLen`, `stringWord`, `stringChart`: its word
  and its chart on the legs.
* `letterPassDual c`: the passage of the dual of a wire through `T`, obtained from the inverse of the
  passage `c` by the cups: `(t, ξ) ← (ξ', t')` has the entry `conj (c (t', ξ) (ξ', t))`.
* `letterPass c l`, `stringPass c L`: the passage of a letter, and of a string letter by letter, through
  a wire `T` that the fine classes pass by `c`.
* `gradeTable`, `zeroTable`, `placeRead`, `labelsRead`, `sideZeroProj`, `gradeZeroProj`: the table `ϑ`
  of Step 4, the table of `Θ_N` of a side at the labels of a string, the labels read on the string
  with their legs carried across the earlier letters, the projection of a side
  `Σ_x Θ_N(x) ∏_k (label x_k read at k)`, and `P_X`, the product of the projections of the two sides.
* `GradeZeroString d L`: `P_X` with its properties, a realisable orthogonal projection on the string,
  the part of grade zero (Lemma 15.30).
* `NeutralRelation P cX v`: (15.neutral), `c_X (x ⊗ v) = v ⊗ U_v x` for `x` in the range of `P`,
  with a unitary `U_v` of that range.
* `FinePassedWire d T`: a wire `T` that the fine classes of both sides pass as in Lemma 15.30.
* `FineSidesWire d B`, `FineSideWire d b`: a wire that the fine classes of the sides `B`, of the side `b`, pass
  (Lemma 15.31); `FinePassedWire.toSides`.
* `FineNeutral`: the statement of **Lemma 15.30** (Step 6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

/-- **A letter of a string of fine classes**: `(side, dual)`. -/
abbrev FineLetter : Type := Bool × Bool

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **A string of fine classes as a wire**: the product of its letters. -/
def stringWire : List FineLetter → Type
  | [] => Unit
  | l :: L => fineWire d l.1 × stringWire L

instance stringWire.fintype : (L : List FineLetter) → Fintype (stringWire d L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => @instFintypeProd (fineWire d l.1) (stringWire d L) _ (stringWire.fintype L)

instance stringWire.decEq : (L : List FineLetter) → DecidableEq (stringWire d L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | l :: L => @instDecidableEqProd (fineWire d l.1) (stringWire d L) _ (stringWire.decEq L)

/-- The number of sites of a string. -/
def stringLen : List FineLetter → ℕ
  | [] => 0
  | _ :: L => 1 + stringLen L

/-- **The word of a string**: the shores of its letters. -/
def stringWord : (L : List FineLetter) → Fin (stringLen L) → Bool
  | [] => Fin.elim0
  | l :: L => Fin.append (fun _ : Fin 1 => d.F.shore l.1) (stringWord L)

/-- **The chart of a string**: the ordered product of the charts of its letters. -/
def stringChart : (L : List FineLetter) →
    Matrix (Fin (stringLen L) → (Fin q ⊕ Fin q)) (stringWire d L) ℂ
  | [] => emptyPacketChart
  | l :: L => orderedProductChart (d.F.chart l.1) (stringChart L)

section Passages

variable {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- **The passage of the dual of a wire through `T`**, from the inverse of the passage `c` and the
cups: the mate of `c⁻¹ = cᴴ`. -/
def letterPassDual {D : Type} (c : Matrix (Tw × D) (D × Tw) ℂ) : Matrix (Tw × D) (D × Tw) ℂ :=
  Matrix.of fun p r => star (c (r.2, p.2) (r.1, p.1))

/-- **The passage of a letter through `T`**, from the passages `c b` of the fine classes of the two
sides. -/
def letterPass (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (l : FineLetter) :
    Matrix (Tw × fineWire d l.1) (fineWire d l.1 × Tw) ℂ :=
  if l.2 then letterPassDual (c l.1) else c l.1

/-- **The passage `c_X` of a string through `T`**, letter by letter. -/
def stringPass (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) :
    (L : List FineLetter) → Matrix (Tw × stringWire d L) (stringWire d L × Tw) ℂ
  | [] => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | l :: L => successiveCablePassage (letterPass d c l) (stringPass c L)

end Passages

/-! ### The projection `P_X` of Lemma 15.30 -/

/-- **The table `ϑ` of Step 4**, `ϑ(a, c, e) = (s / r_𝒜) tr (P_e μ ((P_a ⊗ 1) Q_c) μ^*)`, where
`Q_c` is the label `c` of the second letter carried across the first by the passage of the label
wire (`secondLabel`): the closed diagram with three label legs led to the exterior. -/
def gradeTable (b : Bool) (a c e : Fin (fineCount d b)) : ℂ :=
  ((fineCount d b : ℂ) / (fineRank d b : ℂ)) *
    (fineLabel d b e * (fineMul d b * ((fineLabel d b a ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      secondLabel d b b c) * (fineMul d b)ᴴ)).trace

/-- **The labels of a string**: one label of the grade code of its side for each letter. -/
def stringLabels : List FineLetter → Type
  | [] => Unit
  | l :: L => Fin (fineCount d l.1) × stringLabels L

instance stringLabels.fintype : (L : List FineLetter) → Fintype (stringLabels d L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => @instFintypeProd (Fin (fineCount d l.1)) (stringLabels d L) _ (stringLabels.fintype L)

/-- The labels of a string as a list of sides and labels. -/
def labelList₀ : (L : List FineLetter) → stringLabels d L → List (Σ b : Bool, Fin (fineCount d b))
  | [], _ => []
  | l :: L, x => ⟨l.1, x.1⟩ :: labelList₀ L x.2

/-- One letter in the running table: the table `ϑ(z, x, z')` of a letter with the label `x`, the
label of a dual letter first turned by the table `ϑ(y, x, 0)` (a dual letter counts with the
negative of its label). -/
def runStep (l : FineLetter) (x : Fin (fineCount d l.1)) (ρ : Fin (fineCount d l.1) → ℂ) :
    Fin (fineCount d l.1) → ℂ :=
  fun z' => ∑ z, ρ z * (if l.2 then ∑ y, gradeTable d l.1 y x (fineZero d l.1) * gradeTable d l.1 z y z'
    else gradeTable d l.1 z x z')

/-- **The running table of a string**: the tables `ϑ` of its letters contracted through the label
cups, one running label for each side. -/
def runTable : (L : List FineLetter) → stringLabels d L → (∀ b : Bool, Fin (fineCount d b) → ℂ) →
    ∀ b : Bool, Fin (fineCount d b) → ℂ
  | [], _, ρ => ρ
  | l :: L, x, ρ => runTable L x.2 (Function.update ρ l.1 (runStep d l x.1 (ρ l.1)))

/-- **The table of `Θ_N` of the side `b`** at the labels of a string: the running table of the side
started and closed at the label `0` of `P₀`; the labels of the letters of the other side are held at
`0`, where the actions of these letters are the identity. -/
def zeroTable (b : Bool) (L : List FineLetter) (x : stringLabels d L) : ℂ :=
  runTable d L x (fun b' z => if z = fineZero d b' then 1 else 0) b (fineZero d b) *
    (((labelList₀ d L x).filter fun p => p.1 ≠ b).map
      fun p : Σ b' : Bool, Fin (fineCount d b') => if p.2 = fineZero d p.1 then (1 : ℂ) else 0).prod

/-- **The label `x` read on a dual letter**, its leg led across the letter to the left:
`Q_x = Σ_a ϑ(x, a, 0) P_a`. -/
def dualHead (b : Bool) (x : Fin (fineCount d b)) : Matrix (fineWire d b) (fineWire d b) ℂ :=
  ∑ a, gradeTable d b x a (fineZero d b) • fineLabel d b a

/-- The label `x` of the side `b` read on a letter: `P_x`, or `Q_x` on a dual letter. -/
def letterRead : (l : FineLetter) → (b : Bool) → Fin (fineCount d b) →
    Matrix (fineWire d l.1) (fineWire d l.1) ℂ
  | (false, du), false, x => if du then dualHead d false x else fineLabel d false x
  | (true, du), true, x => if du then dualHead d true x else fineLabel d true x
  | (false, _), true, _ => 1
  | (true, _), false, _ => 1

/-- The passage of the label wire of the side `b` through the dual of a fine wire, from its
passage `c` through the wire and the cups. -/
def labelPassDual {D L : Type} (c : Matrix (D × L) (L × D) ℂ) : Matrix (D × L) (L × D) ℂ :=
  Matrix.of fun p r => star (c (p.1, r.1) (p.2, r.2))

/-- The passage of the label wire of the side `b` through a letter. -/
def labelCross (l : FineLetter) (b : Bool) :
    Matrix (fineWire d l.1 × Fin (d.s b)) (Fin (d.s b) × fineWire d l.1) ℂ :=
  if l.2 then labelPassDual (d.pass b l.1) else d.pass b l.1

/-- **The label of a letter read on the string**: the label `x` of the side `b` of the letter at
the place `k`, its leg carried across the earlier letters by the passages of the label wire. -/
def placeRead : (L : List FineLetter) → ℕ → (b : Bool) → Fin (fineCount d b) →
    Matrix (stringWire d L) (stringWire d L) ℂ
  | [], _, _, _ => 1
  | l :: _, 0, b, x => letterRead d l b x ⊗ₖ 1
  | l :: L, k + 1, b, x => ∑ y, (passageBlock (labelCross d l b) y x)ᴴ ⊗ₖ placeRead L k b y

/-- The labels of a string as a list of places and labels. -/
def labelList : (L : List FineLetter) → stringLabels d L → List (ℕ × Σ b : Bool, Fin (fineCount d b))
  | [], _ => []
  | l :: L, x => (0, ⟨l.1, x.1⟩) :: (labelList L x.2).map fun p => (p.1 + 1, p.2)

/-- **The product of the labels of the side `b` of a string read on it**, the later letters first:
`(label x_N read at N) ⋯ (label x_1 read at 1)`. In this order the contraction of the tables `ϑ`
letter by letter is, with the numbering adjoined, the sum of the products of the numbered parts of
total grade zero (Lemma 15.30). -/
def labelsRead (b : Bool) (L : List FineLetter) (x : stringLabels d L) :
    Matrix (stringWire d L) (stringWire d L) ℂ :=
  (((labelList d L x).filter fun p => p.2.1 = b).map fun p => placeRead d L p.1 p.2.1 p.2.2).reverse.prod

/-- **The projection of the side `b`**: the actions of the letters of the side applied to `Θ_N`,
the legs of `Θ_N` carried across the earlier letters by the passages of the label wire. -/
def sideZeroProj (b : Bool) (L : List FineLetter) : Matrix (stringWire d L) (stringWire d L) ℂ :=
  ∑ x : stringLabels d L, zeroTable d b L x • labelsRead d b L x

/-- **The projection `P_X` of Lemma 15.30**: the product of the projections of the two sides. -/
def gradeZeroProj (L : List FineLetter) : Matrix (stringWire d L) (stringWire d L) ℂ :=
  sideZeroProj d false L * sideZeroProj d true L

/-- **The part of grade zero of a string** (Lemma 15.30): the realisable orthogonal projection `P_X`
on the string. -/
structure GradeZeroString (L : List FineLetter) where
  P : Matrix (stringWire d L) (stringWire d L) ℂ
  eq : P = gradeZeroProj d L
  herm : Pᴴ = P
  idem : P * P = P
  actual : P ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
    (stringChart d L)

/-- **(15.neutral)**: the passage `c_X` of the string carries `x ⊗ v` to `v ⊗ U_v x` for every `x` in
the range of `P`, with a unitary `U_v` of that range. -/
def NeutralRelation {Xs Tw : Type} [Fintype Xs] [DecidableEq Xs] [Fintype Tw]
    (P : Matrix Xs Xs ℂ) (cX : Matrix (Tw × Xs) (Xs × Tw) ℂ) (v : Tw → ℂ) : Prop :=
  ∃ U : Matrix Xs Xs ℂ, U * P = P * U ∧ Uᴴ * U * P = P ∧
    ∀ x : Xs → ℂ, P *ᵥ x = x → cX *ᵥ (fun r => x r.1 * v r.2) = fun p => v p.1 * (U *ᵥ x) p.2

/-- **A wire that the fine classes pass** as in Lemma 15.30: a wire `T` (a word with an isometric
chart and a realisable identity) and, for each side, a realisable passage of the fine classes
through `T` that is unitary, carries `𝟙` across and respects the product `μ`, with a realisable
passage through the dual wire for which the pair passes the cup of `T`. -/
structure FinePassedWire where
  len : ℕ
  word : Fin len → Bool
  Tw : Type
  [fin : Fintype Tw]
  [dec : DecidableEq Tw]
  chart : Matrix (Fin len → (Fin q ⊕ Fin q)) Tw ℂ
  iso : chartᴴ * chart = 1
  wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word 0 0 chart chart
  pass : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  pass_actual : ∀ b, pass b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) word) (Fin.append word (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) chart) (orderedProductChart chart (d.F.chart b))
  pass_unitary : ∀ b, (pass b)ᴴ * pass b = 1 ∧ pass b * (pass b)ᴴ = 1
  pass_unit : ∀ b (t : Tw → ℂ), pass b *ᵥ (fun r => t r.2) = fun p => t p.1
  pass_mul : ∀ b, MatrixPassNatural (successiveCablePassage (pass b) (pass b)) (pass b) (fineMul d b)
  mate : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  mate_actual : ∀ b, mate b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (word ∘ Fin.rev))
    (Fin.append (word ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) (reverseDualProbeChart chart))
    (orderedProductChart (reverseDualProbeChart chart) (d.F.chart b))
  mate_cup : ∀ b (x : fineWire d b → ℂ),
    successiveCarrierPassage (pass b) (mate b) *ᵥ
        (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2

attribute [instance] FinePassedWire.fin FinePassedWire.dec

/-- **A wire that the fine classes of the sides `B` pass** (Lemma 15.31): a wire `T` (a word with an isometric
chart and a realisable identity), passages of the fine classes of both sides through `T` and through the dual
wire, and, at each side of `B`, the properties of a wire that the fine classes pass: the passage is realisable,
unitary, carries `𝟙` across and respects the product `μ`, and its realisable mate passes the cup of `T` with it.
At a side outside `B` the passages are arbitrary. -/
structure FineSidesWire (B : Bool → Prop) where
  len : ℕ
  word : Fin len → Bool
  Tw : Type
  [fin : Fintype Tw]
  [dec : DecidableEq Tw]
  chart : Matrix (Fin len → (Fin q ⊕ Fin q)) Tw ℂ
  iso : chartᴴ * chart = 1
  wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank word word 0 0 chart chart
  pass : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  pass_actual : ∀ b, B b → pass b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) word) (Fin.append word (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) chart) (orderedProductChart chart (d.F.chart b))
  pass_unitary : ∀ b, B b → (pass b)ᴴ * pass b = 1 ∧ pass b * (pass b)ᴴ = 1
  pass_unit : ∀ b, B b → ∀ t : Tw → ℂ, pass b *ᵥ (fun r => t r.2) = fun p => t p.1
  pass_mul : ∀ b, B b → MatrixPassNatural (successiveCablePassage (pass b) (pass b)) (pass b) (fineMul d b)
  mate : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ
  mate_actual : ∀ b, B b → mate b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (word ∘ Fin.rev))
    (Fin.append (word ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) (reverseDualProbeChart chart))
    (orderedProductChart (reverseDualProbeChart chart) (d.F.chart b))
  mate_cup : ∀ b, B b → ∀ x : fineWire d b → ℂ,
    successiveCarrierPassage (pass b) (mate b) *ᵥ
        (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2

attribute [instance] FineSidesWire.fin FineSidesWire.dec

/-- **A wire that the fine classes of the side `b` pass** (Lemma 15.31, first sentence). -/
abbrev FineSideWire (b : Bool) := FineSidesWire d fun b' => b' = b

/-- A wire that the fine classes of both sides pass, as a wire that the fine classes of every side pass. -/
@[reducible] def FinePassedWire.toSides (W : FinePassedWire d) : FineSidesWire d fun _ => True where
  len := W.len
  word := W.word
  Tw := W.Tw
  chart := W.chart
  iso := W.iso
  wire := W.wire
  pass := W.pass
  pass_actual b _ := W.pass_actual b
  pass_unitary b _ := W.pass_unitary b
  pass_unit b _ := W.pass_unit b
  pass_mul b _ := W.pass_mul b
  mate := W.mate
  mate_actual b _ := W.mate_actual b
  mate_cup b _ := W.mate_cup b

/-- **The statement of Lemma 15.30** (Step 6): for a wire `T` that the fine classes pass, and a
realisable nonzero vector `v` of `T`, the passage of the part of grade zero of every string of fine
classes of one side satisfies (15.neutral); the same holds for strings with letters of both sides
when the two passages satisfy the Yang–Baxter relation with the passage of Lemma 15.25. -/
def FineNeutral (W : FinePassedWire d) (v : W.Tw → ℂ) : Prop :=
  (Matrix.of fun t (_ : Unit) => v t) ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
  v ≠ 0 →
  (∀ (b : Bool) (L : List FineLetter), (∀ l ∈ L, l.1 = b) → ∀ Pz : GradeZeroString d L,
    NeutralRelation Pz.P (stringPass d W.pass L) v) ∧
  ((∀ i j : Bool, ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) →
    ∀ (L : List FineLetter) (Pz : GradeZeroString d L), NeutralRelation Pz.P (stringPass d W.pass L) v)

end SymPlGH.Paper.Section15Steps
