module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Record.KeptLetters
public import SymPlGH.Evaluation.Odd.Record.DegreeLetters
public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard
public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Evaluation.Odd.Structure.MixedFourCycle
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# A new code of the verification component realized in an opened word of the letters of charge `±1`

Section 15 (the bundle `X_` of a lift `X` is the ordinary Hilbert space underlying `X` as a bimodule over `A`;
the bundles have actual half-passages through `V` and `V^v`, with the source identification, and actual mutual
symmetries, including with the old codes; the crossings with the old codes are the old passage and its inverse, the
mixed half-braid with an old code being the old naturality; the maps defining the representative of a chain are
natural for the passages of another copy; the leg expansion into words on `V` and `V^v`), Lemma 13.19 (successive
passages through a word; maps of carriers natural for the codes).

A new code is realized in the opening `O_L ⊗ O_R ⊗ T` of the typed word `T` of a list of charged letters of charge `±1`
(`openedKeptWord`), on the coordinates `oneSlotPt S × WordIdx w` (`openedIdx`) at the opened pin chart
(`openedKeptChart`). An outer code passes the opened word by its crossings with the two outer codes at the pins and by
the carriers of the letters (`oldCarrier`, a carrier of the outer codes: the tensor of their lines and of the letter
carriers). A map between opened words is natural for the outer codes when it is a map of these carriers
(`Frames.CodeFamily.Carrier.Hom`): such maps are closed under composition, tensor products and adjoints Lemma 13.19.

`OpenedCode S` collects a code of Lemma 13.28 realized in an opened word: the isometry of its coordinates into the
coordinates of the word, the members of the palette realizing its range, unit and product, its half-passages through
the right and the left carriers of the kept grades with the members realizing them at the letters, the mates at dual
grades, the source identification, the naturality of the readers of the charged letters, the naturality of its
members for the outer codes, algebraic entries and the mixed point flips. The passage of an outer code through the code
is the restriction of its passage through the opened word (`oldMix`), as Lemma 15.17 has it.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

open scoped Notation.Lp

/-! ## The opened word of a word of charged letters -/

section Words

variable (D period)

/-- **The typed word of a word of charged letters** on the local palette. -/
abbrev keptPalWord (w : List (Fin (Charged.dLetters period))) :
    Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
    (localPalette_rightOrder_dvd D period) w

/-- **The opened word of a word of charged letters** (Lemma 15.17): `O_L ⊗ O_R ⊗ T`. -/
abbrev openedKeptWord (w : List (Fin (Charged.dLetters period))) :
    Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  openedWord D period (keptPalWord D period w)

end Words

variable (S : ChargedSupportInputs D period pair)

/-- **The coordinates of the opened word of a word of charged letters**: a point of the one-slot algebra and a basis
index for every letter. -/
abbrev openedIdx (w : List (Fin (Charged.dLetters period))) : Type :=
  oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) w

/-- **The chart of the opened word of a word of charged letters**: the chart of the one-slot algebra and the pin chart
of the word. -/
abbrev openedKeptChart (w : List (Fin (Charged.dLetters period))) :
    Matrix (Fin (len (openedKeptWord D period w)) → Fin q ⊕ Fin q) (openedIdx S w) ℂ :=
  openedChart S (keptPalWord D period w) (chargedWordChart D period w)

/-- The kept chart of an opened word is an isometry. -/
theorem openedKeptChart_iso (w : List (Fin (Charged.dLetters period))) :
    (openedKeptChart S w)ᴴ * openedKeptChart S w = 1 :=
  openedChart_iso S (chargedWordChart_iso w)

/-- The kept chart of an opened word vanishes on coordinates whose shore sides do not match. -/
theorem openedKeptChart_typed (w : List (Fin (Charged.dLetters period))) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (openedKeptWord D period w) j) → ∀ x, openedKeptChart S w z x = 0 :=
  openedChart_typed S (chargedWordChart_typed w)

/-- Every entry of the kept chart of an opened word is algebraic over `ℚ`. -/
theorem openedKeptChart_algebraic (w : List (Fin (Charged.dLetters period))) :
    ∀ z x, IsAlgebraic ℚ (openedKeptChart S w z x) :=
  openedChart_algebraic S (chargedWordChart_algebraic w)

/-! ## The outer codes passing an opened word -/

/-- **The carrier of a word of charged letters for the outer codes**: the tensor of the carriers of its letters. -/
def oldWordCarrier : ∀ w : List (Fin (Charged.dLetters period)),
    S.outer.Carrier (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
  | [] => CodeFamily.Carrier.unitC S.outer
  | a :: w => (chargedDCarrier period S.V S.W a).tensor (oldWordCarrier w)

/-- **The carrier of the one-slot algebra for the outer codes**: the lines of the two outer codes. -/
abbrev pinCarrier : S.outer.Carrier (oneSlotPt S) :=
  (S.outer.lineCarrier false).tensor (S.outer.lineCarrier true)

/-- **The carrier of an opened word for the outer codes** (Lemmas 15.17 and 13.19): an outer code passes the two outer
codes by its crossings with them and the letters by their carriers. -/
abbrev oldCarrier (w : List (Fin (Charged.dLetters period))) : S.outer.Carrier (openedIdx S w) :=
  (pinCarrier S).tensor (oldWordCarrier S w)

/-- The passage of an outer code through an opened word. -/
abbrev oldCable (o : Bool) (w : List (Fin (Charged.dLetters period))) :
    Matrix (openedIdx S w × S.outer.X o) (S.outer.X o × openedIdx S w) ℂ :=
  (oldCarrier S w).pass o

/-- **The passage of an outer code through a code realized in an opened word** (Section 15: the crossings with the
old codes are the old passage and its inverse): the restriction of its passage through the opened word. -/
def oldMix (K : FrobCode) (w : List (Fin (Charged.dLetters period))) (emb : Matrix (openedIdx S w) K.H ℂ)
    (o : Bool) : Matrix (K.H × S.outer.X o) (S.outer.X o × K.H) ℂ :=
  (emb ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ))ᴴ * oldCable S o w *
    ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ emb)

/-! ## The letters of the kept grades -/

namespace Charged

variable (N : ℕ) [NeZero N]

/-- The degree of the letter of a shore carried at a kept grade: on the right shore `−1` at the grade `1` and `1` at
the grade `N − 1`, on the left shore `1` at the grade `1` and `−1` at the grade `N − 1`. -/
def keptDeg : Bool → KeptGrade N → Degree N
  | true, m => if m.1 = 1 % N then Degree.negOne else Degree.one
  | false, m => if m.1 = 1 % N then Degree.one else Degree.negOne

/-- **The degree letter of a shore carried at a kept grade.** -/
def keptDLetter (s : Bool) (m : KeptGrade N) : Fin (dLetters N) := dletter N s (keptDeg N s m)

/-- Every kept letter is kept. -/
theorem isKeptD_keptDLetter (s : Bool) (m : KeptGrade N) : IsKeptD N (keptDLetter N s m) := by
  unfold keptDLetter
  cases s
  · by_cases h : m.1 = 1 % N
    · simp only [keptDeg, h, ↓reduceIte]; exact isKeptD_one N false
    · simp only [keptDeg, h, ↓reduceIte]; exact isKeptD_negOne N false
  · by_cases h : m.1 = 1 % N
    · simp only [keptDeg, h, ↓reduceIte]; exact isKeptD_negOne N true
    · simp only [keptDeg, h, ↓reduceIte]; exact isKeptD_one N true

/-- The letter equivalence sends the charge of a kept letter to its shore and the charge of its
degree. -/
theorem letterEquiv_keptDLetter (s : Bool) (m : KeptGrade N) :
    letterEquiv N (chargeOf N (keptDLetter N s m)) = (s, (keptDeg N s m).charge) := by
  unfold keptDLetter
  rw [chargeOf_dletter]
  exact (letterEquiv N).apply_symm_apply _

/-- The grade of the true-shore kept degree of `m` is `m`. -/
theorem grade_keptDeg (m : KeptGrade N) : grade N (keptDeg N true m).charge = m.1 := by
  by_cases h : m.1 = 1 % N
  · simp only [keptDeg, h, ↓reduceIte, Degree.charge_negOne, grade, neg_neg]
    exact ZMod.val_one_eq_one_mod N
  · simp only [keptDeg, h, ↓reduceIte, Degree.charge_one, grade]
    exact (negOne_val N).trans (m.2.resolve_left h).symm

/-- The false-shore kept degree of `m` has value `m`. -/
theorem val_keptDeg (m : KeptGrade N) : (keptDeg N false m).charge.val = m.1 := by
  by_cases h : m.1 = 1 % N
  · simp only [keptDeg, h, ↓reduceIte, Degree.charge_one]
    exact ZMod.val_one_eq_one_mod N
  · simp only [keptDeg, h, ↓reduceIte, Degree.charge_negOne]
    exact (negOne_val N).trans (m.2.resolve_left h).symm

/-- The kept grade of a kept charge is its grade on the true shore and its value on the false shore.
-/
theorem keptGradeOf_val (x : Fin (2 * N)) (h : IsKept N x) :
    (keptGradeOf N x h).1 = if (letterEquiv N x).1 then grade N (letterEquiv N x).2 else (letterEquiv N x).2.val := by
  unfold keptGradeOf
  split <;> rfl

/-- The kept grade of the charge of a kept letter of grade `m` is `m`. -/
theorem keptGradeOf_keptDLetter (s : Bool) (m : KeptGrade N) (h : IsKept N (chargeOf N (keptDLetter N s m))) :
    keptGradeOf N (chargeOf N (keptDLetter N s m)) h = m := by
  apply Subtype.ext
  rw [keptGradeOf_val, letterEquiv_keptDLetter]
  cases s
  · exact val_keptDeg N m
  · exact grade_keptDeg N m

/-- The carrier at the letter of a shore at a kept grade is the carrier of that grade. -/
theorem keptSel_keptDLetter {α : Type} (V W : KeptGrade N → α) (s : Bool) (m : KeptGrade N)
    (h : IsKept N (chargeOf N (keptDLetter N s m))) :
    keptSel N V W (chargeOf N (keptDLetter N s m)) h = if s then V m else W m := by
  unfold keptSel
  rw [keptGradeOf_keptDLetter, letterEquiv_keptDLetter]

end Charged

/-- The outer carrier at the letter of a shore at a kept grade is the carrier of that grade. -/
theorem chargedDCarrier_keptDLetter (s : Bool) (m : Charged.KeptGrade period) :
    chargedDCarrier period S.V S.W (Charged.keptDLetter period s m) = if s then S.V m.1 else S.W m.1 := by
  unfold chargedDCarrier chargedCarrier
  rw [Charged.letterEquiv_keptDLetter]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Charged.val_keptDeg]
  · simp only [↓reduceIte]
    rw [Charged.grade_keptDeg]

/-! ## The datum of a new code -/

/-- **A new code of the verification component realized in an opened word** (for Lemma 15.17): a code of Lemma 13.28;
a list of charged letters of charge `±1` and an isometry of the code into the coordinates of their opened word;
members of the palette realizing the range, the unit and the product; the half-passages through the right and the left
carriers of the kept grades, realized at the letters by members keeping the range; mates at dual grades; the source
identification; the naturality of the readers of the charged letters for the half-passages; the naturality of its
members for the outer codes (Lemma 15.17, old naturality); algebraic entries; and the mixed point flips at the
reference points (Section 15). -/
structure OpenedCode where
  /-- The code. -/
  code : FrobCode
  /-- The letters of the word in which the code is realized. -/
  word : List (Fin (Charged.dLetters period))
  /-- The letters have charge `±1` (for Lemma 15.17). -/
  kept : ∀ a ∈ word, Charged.IsKeptD period a
  /-- The isometry of the code into the coordinates of the opened word. -/
  emb : Matrix (openedIdx S word) code.H ℂ
  embIso : embᴴ * emb = 1
  embAlgebraic : ∀ i x, IsAlgebraic ℚ (emb i x)
  /-- The identity of the range of the code is a member. -/
  full : emb * embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period word))
    (shores (openedKeptWord D period word)) (currents (openedKeptWord D period word))
    (currents (openedKeptWord D period word)) (openedKeptChart S word) (openedKeptChart S word)
  /-- The projection of the code is a member. -/
  proj : emb * code.P * embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period word))
    (shores (openedKeptWord D period word)) (currents (openedKeptWord D period word))
    (currents (openedKeptWord D period word)) (openedKeptChart S word) (openedKeptChart S word)
  /-- The unit at the opened word. -/
  unitW : Matrix (openedIdx S word) Unit ℂ
  unitMem : unitW ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
    (shores (openedKeptWord D period word)) (currents (.empty : Word (Letter Lp)))
    (currents (openedKeptWord D period word)) (emptyChart q) (openedKeptChart S word)
  unitEq : embᴴ * unitW = code.η
  /-- The product at the opened word. -/
  mulW : Matrix (openedIdx S word) (openedIdx S word × openedIdx S word) ℂ
  mulMem : mulW ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (openedKeptWord D period word)) (shores (openedKeptWord D period word)))
    (shores (openedKeptWord D period word))
    (Fin.append (currents (openedKeptWord D period word)) (currents (openedKeptWord D period word)))
    (currents (openedKeptWord D period word))
    (orderedProductChart (openedKeptChart S word) (openedKeptChart S word)) (openedKeptChart S word)
  mulEq : embᴴ * mulW * (emb ⊗ₖ emb) = code.m
  /-- The half-passages through the right carriers of the kept grades (Lemma 15.17). -/
  passV : Charged.KeptGrade period → Matrix (Fin q × code.H) (code.H × Fin q) ℂ
  /-- The half-passages through the left carriers of the kept grades (Lemma 15.17). -/
  passW : Charged.KeptGrade period → Matrix (Fin q × code.H) (code.H × Fin q) ℂ
  passV_laws : ∀ m, FrobPassLaws code (passV m)
  passW_laws : ∀ m, FrobPassLaws code (passW m)
  /-- The half-passages at the opened word through the letters of charge `±1`. -/
  passA : ∀ a, Charged.IsKeptD period a → Matrix (Fin q × openedIdx S word) (openedIdx S word × Fin q) ℂ
  passMem : ∀ a ha, passA a ha ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (openedKeptWord D period word)) (shores (chargedLetterWord D period a)))
    (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period word)))
    (Fin.append (currents (openedKeptWord D period word)) (currents (chargedLetterWord D period a)))
    (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period word)))
    (orderedProductChart (openedKeptChart S word) (wordPinChart (chargedLetterWord D period a)))
    (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S word))
  passEq : ∀ a ha, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ emb)ᴴ * passA a ha * (emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    Charged.keptSel period passV passW (Charged.chargeOf period a) ha
  /-- The half-passages at the opened word keep the range of the code. -/
  passRange : ∀ a ha, passA a ha * ((emb * embᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (emb * embᴴ)) * passA a ha
  /-- The passages at dual grades are mates (for Lemma 15.17). -/
  mateV : ∀ m (y₂ : Fin q) (h' h : code.H) (y : Fin q),
    passV (Charged.KeptGrade.dual period m) (y₂, h') (h, y) = starRingEnd ℂ (passV m (y₂, h) (h', y))
  mateW : ∀ m (y₂ : Fin q) (h' h : code.H) (y : Fin q),
    passW (Charged.KeptGrade.dual period m) (y₂, h') (h, y) = starRingEnd ℂ (passW m (y₂, h) (h', y))
  /-- **The source identification** (Lemma 15.17): the core of the presentation intertwines the half-passages through
  the right and the left carriers of grade one. -/
  source : ∀ b b', passageBlock (passW (Charged.KeptGrade.one period)) b b' * core D.presentation =
    core D.presentation * passageBlock (passV (Charged.KeptGrade.one period)) b b'
  /-- The readers of the charged letters of charge `±1` are natural for the half-passages Lemmas 15.17 and 13.19. -/
  readerNew : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x) (b d : code.H)
    (y : S.outer.X (chargedShore period x)),
    passageBlock (Charged.keptSel period passV passW x hx) b d * (S.rd x).proj y =
      ∑ b', ∑ y', passageBlock (oldMix S code word emb (chargedShore period x))ᴴ b' d y' y •
        ((S.rd x).proj y' * passageBlock (Charged.keptSel period passV passW x hx) b b')
  /-- **Old naturality** (Lemma 15.17): the range, the projection, the product, the unit and the half-passages at the
  opened word are natural for the outer codes. -/
  oldE : CodeFamily.Carrier.Hom (oldCarrier S word) (oldCarrier S word) (emb * embᴴ)
  oldP : CodeFamily.Carrier.Hom (oldCarrier S word) (oldCarrier S word) (emb * code.P * embᴴ)
  oldMul : CodeFamily.Carrier.Hom ((oldCarrier S word).tensor (oldCarrier S word)) (oldCarrier S word) mulW
  oldUnit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S word) unitW
  oldPass : ∀ a ha, CodeFamily.Carrier.Hom ((oldCarrier S word).tensor (chargedDCarrier period S.V S.W a))
    ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S word)) (passA a ha)
  /-- Algebraic entries (for Lemma 15.17). -/
  P_algebraic : ∀ a b, IsAlgebraic ℚ (code.P a b)
  m_algebraic : ∀ a p, IsAlgebraic ℚ (code.m a p)
  η_algebraic : ∀ a u, IsAlgebraic ℚ (code.η a u)
  passV_algebraic : ∀ m p r, IsAlgebraic ℚ (passV m p r)
  passW_algebraic : ∀ m p r, IsAlgebraic ℚ (passW m p r)
  /-- **The mixed point flips** (for Lemma 15.17): the reference points of the outer codes cross the code
  literally. -/
  flipL : oldMix S code word emb false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ code.P) =
    (code.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)
  flipR : oldMix S code word emb true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ code.P) =
    (code.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)

/-! ## The outer codes passing a new code -/

/-- **A carrier map natural for a unitary passage is natural for the inverse passages** on the code leg: from
`c_Q (1 ⊗ M) = (M ⊗ 1) c_P` with `c_P` coisometric and `c_Q` isometric, `c_Qᴴ (M ⊗ 1) = (1 ⊗ M) c_Pᴴ`. -/
theorem passNatural_adjoint_of_carrier {A Y Z : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {src : Matrix (Y × A) (A × Y) ℂ} {tgt : Matrix (Z × A) (A × Z) ℂ}
    {M : Matrix Z Y ℂ} (h : tgt * ((1 : Matrix A A ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix A A ℂ)) * src)
    (srcU : src * srcᴴ = 1) (tgtU : tgtᴴ * tgt = 1) : MatrixPassNatural srcᴴ tgtᴴ M := by
  unfold MatrixPassNatural
  calc tgtᴴ * (M ⊗ₖ (1 : Matrix A A ℂ)) = tgtᴴ * (M ⊗ₖ (1 : Matrix A A ℂ)) * (src * srcᴴ) := by
        rw [srcU, Matrix.mul_one]
    _ = tgtᴴ * ((M ⊗ₖ (1 : Matrix A A ℂ)) * src) * srcᴴ := by simp only [Matrix.mul_assoc]
    _ = tgtᴴ * (tgt * ((1 : Matrix A A ℂ) ⊗ₖ M)) * srcᴴ := by rw [h]
    _ = ((1 : Matrix A A ℂ) ⊗ₖ M) * srcᴴ := by rw [← Matrix.mul_assoc tgtᴴ, tgtU, Matrix.one_mul]

/-- The inverse of the literal passage of the unit carrier is the unit passage of Lemma 13.19. -/
theorem unitC_pass_conjTranspose {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) :
    ((CodeFamily.Carrier.unitC F).pass s)ᴴ = unitCarrierPassage (H := F.X s) := by
  ext ⟨x, u⟩ ⟨u', x'⟩
  simp [CodeFamily.Carrier.unitC, unitCarrierPassage, coordinateCodeExchange, Matrix.conjTranspose_apply,
    Matrix.one_apply, eq_comm]

namespace OpenedCode

variable {S} (O : OpenedCode S)

/-- The passages of the outer codes through the opened word keep the range of the code. -/
theorem inv (s : Bool) (a b : S.outer.X s) :
    passageBlock ((oldCarrier S O.word).pass s) a b * O.emb =
      O.emb * (O.embᴴ * passageBlock ((oldCarrier S O.word).pass s) a b * O.emb) := by
  calc passageBlock ((oldCarrier S O.word).pass s) a b * O.emb
      = passageBlock ((oldCarrier S O.word).pass s) a b * (O.emb * O.embᴴ) * O.emb := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, O.embIso, Matrix.mul_one]
    _ = O.emb * (O.embᴴ * passageBlock ((oldCarrier S O.word).pass s) a b * O.emb) := by
        rw [O.oldE s a b]; simp only [Matrix.mul_assoc]

/-- **The code as a carrier of the outer codes** (Lemma 15.17): the outer codes pass the code by the restrictions of
their passages through the opened word. -/
def codeCarrier : S.outer.Carrier O.code.H :=
  (oldCarrier S O.word).restrict O.emb O.embIso O.inv

/-- The passage of an outer code through the code is the restriction of its passage through the opened word. -/
theorem codeCarrier_pass (s : Bool) : O.codeCarrier.pass s = oldMix S O.code O.word O.emb s := by
  show restrictProbePassage O.emb ((oldCarrier S O.word).pass s) = _
  rw [restrictProbePassage_eq_kron]
  unfold oldMix
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The isometry of the code is natural for the outer codes. -/
theorem hom_emb : CodeFamily.Carrier.Hom O.codeCarrier (oldCarrier S O.word) O.emb :=
  CodeFamily.Carrier.Hom.restrict _ _ _ _

/-- **The projection of the code is natural for the outer codes.** -/
theorem hom_P : CodeFamily.Carrier.Hom O.codeCarrier O.codeCarrier O.code.P := by
  have h := (O.hom_emb.comp O.oldP).comp O.hom_emb.adjoint
  have e : O.embᴴ * (O.emb * O.code.P * O.embᴴ * O.emb) = O.code.P := by
    simp only [← Matrix.mul_assoc, O.embIso, Matrix.one_mul]
    rw [Matrix.mul_assoc, O.embIso, Matrix.mul_one]
  rwa [e] at h

/-- **The product of the code is natural for the outer codes.** -/
theorem hom_m : CodeFamily.Carrier.Hom (O.codeCarrier.tensor O.codeCarrier) O.codeCarrier O.code.m := by
  have h := ((CodeFamily.Carrier.Hom.kron O.hom_emb O.hom_emb).comp O.oldMul).comp O.hom_emb.adjoint
  rw [← O.mulEq]
  simpa only [Matrix.mul_assoc] using h

/-- **The unit of the code is natural for the outer codes.** -/
theorem hom_η : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) O.codeCarrier O.code.η := by
  rw [← O.unitEq]
  exact O.oldUnit.comp O.hom_emb.adjoint

/-- The passage of an outer code through the code is unitary. -/
theorem oldMix_unitary (s : Bool) :
    (oldMix S O.code O.word O.emb s)ᴴ * oldMix S O.code O.word O.emb s = 1 ∧
      oldMix S O.code O.word O.emb s * (oldMix S O.code O.word O.emb s)ᴴ = 1 := by
  rw [← O.codeCarrier_pass]
  exact O.codeCarrier.unitary s

/-- **The passage of an outer code through the code has the passage laws of the outer code** (Lemma 15.17). -/
theorem mix_laws (s : Bool) : FrobPassLaws (S.outer.toFrob.code s) (oldMix S O.code O.word O.emb s) := by
  rw [← O.codeCarrier_pass]
  exact FrobCode.copy_passLaws (O.codeCarrier.unitary s) (O.codeCarrier.magic s)

/-- The passage of an outer code through the code keeps the range of the code. -/
theorem mix_carrier (s : Bool) :
    oldMix S O.code O.word O.emb s * ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ O.code.P) =
      (O.code.P ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) * oldMix S O.code O.word O.emb s := by
  rw [← O.codeCarrier_pass]
  exact (matrixCarrierNaturality_iff_block _ _ _).mpr (O.hom_P s)

/-- **The passage of the code through an outer code has the passage laws of the code** (Section 15: the crossings
are natural for the flattened algebra products, units and adjoints). -/
theorem mix_laws_adj (s : Bool) : FrobPassLaws O.code (oldMix S O.code O.word O.emb s)ᴴ where
  iso := by rw [Matrix.conjTranspose_conjTranspose]; exact (O.oldMix_unitary s).2
  coiso := by rw [Matrix.conjTranspose_conjTranspose]; exact (O.oldMix_unitary s).1
  support := by
    have h := congrArg Matrix.conjTranspose (O.mix_carrier s)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, O.code.adj] at h
    exact h.symm
  mul := by
    have h := (matrixCarrierNaturality_iff_block _ _ _).mpr (O.hom_m s)
    rw [CodeFamily.Carrier.tensor_pass, O.codeCarrier_pass] at h
    have hu := successiveCarrierPassage_unitary (oldMix S O.code O.word O.emb s) (oldMix S O.code O.word O.emb s)
      (O.oldMix_unitary s).1 (O.oldMix_unitary s).2 (O.oldMix_unitary s).1 (O.oldMix_unitary s).2
    have n := passNatural_adjoint_of_carrier h hu.2 (O.oldMix_unitary s).1
    rwa [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose] at n
  unit := by
    have h := (matrixCarrierNaturality_iff_block _ _ _).mpr (O.hom_η s)
    rw [O.codeCarrier_pass] at h
    have n := passNatural_adjoint_of_carrier h ((CodeFamily.Carrier.unitC S.outer).unitary s).2
      (O.oldMix_unitary s).1
    rwa [unitC_pass_conjTranspose] at n

/-- **Two outer codes and the code** (Lemma 15.17): the crossing of two outer codes is a half-braid for their passages
through the code. -/
theorem braid_oon (s t : Bool) :
    ProbeHalfBraid (S.outer.toFrob.T s t) (oldMix S O.code O.word O.emb s) (oldMix S O.code O.word O.emb t) := by
  rw [← O.codeCarrier_pass, ← O.codeCarrier_pass]
  exact O.codeCarrier.braid s t

/-- An outer code, the code and an outer code. -/
theorem braid_ono (s u : Bool) :
    ProbeHalfBraid (oldMix S O.code O.word O.emb s) (S.outer.toFrob.T s u) (oldMix S O.code O.word O.emb u)ᴴ :=
  (O.braid_oon s u).rotate (O.oldMix_unitary u).1 (O.oldMix_unitary u).2

/-- The code and two outer codes. -/
theorem braid_noo (t u : Bool) :
    ProbeHalfBraid (oldMix S O.code O.word O.emb t)ᴴ (oldMix S O.code O.word O.emb u)ᴴ (S.outer.toFrob.T t u) :=
  ((O.braid_oon t u).rotate (O.oldMix_unitary u).1 (O.oldMix_unitary u).2).reversed (O.oldMix_unitary t).1
    (O.oldMix_unitary t).2

/-- The emb's range projection fixes the isometry. -/
theorem E_emb : O.emb * O.embᴴ * O.emb = O.emb := by
  rw [Matrix.mul_assoc, O.embIso, Matrix.mul_one]

/-- **The passage of an outer code slides through the isometry of the code** onto its passage through the code. -/
theorem slide_old (s : Bool) :
    (oldCarrier S O.word).pass s * ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ O.emb) =
      (O.emb ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) * oldMix S O.code O.word O.emb s := by
  have kE := (matrixCarrierNaturality_iff_block ((oldCarrier S O.word).pass s) ((oldCarrier S O.word).pass s)
    (O.emb * O.embᴴ)).mpr (O.oldE s)
  have e1 : (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ O.emb =
      ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ (O.emb * O.embᴴ)) *
        ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ O.emb) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, O.E_emb]
  have e2 : (O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) =
      (O.emb ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)) *
        (O.emb ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, kE, e2]
  unfold oldMix
  simp only [Matrix.mul_assoc]

/-- **The half-passage at the opened word slides through the isometry of the code** onto the half-passage of the
code. -/
theorem slide_pass (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    O.passA a ha * (O.emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ O.emb) *
        Charged.keptSel period O.passV O.passW (Charged.chargeOf period a) ha := by
  have e1 : O.emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) =
      ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (O.emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, O.E_emb]
  have e2 : (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (O.emb * O.embᴴ) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ O.emb) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ O.emb)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, O.passRange a ha, e2, ← O.passEq a ha]
  simp only [Matrix.mul_assoc]

/-- **An outer code and the code through a letter of charge `±1`** (Section 15: the mixed half-braid with an old
code is the old naturality): the passage of the outer code through the code is a half-braid for their passages
through the letter. -/
theorem braid_letter (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (s : Bool) :
    ProbeHalfBraid (oldMix S O.code O.word O.emb s) ((chargedDCarrier period S.V S.W a).pass s)
      (Charged.keptSel period O.passV O.passW (Charged.chargeOf period a) ha) :=
  (((CodeFamily.Carrier.hom_tensor_iff_braid (oldCarrier S O.word) (chargedDCarrier period S.V S.W a)
    (O.passA a ha)).mp (O.oldPass a ha)) s).compress_second O.emb O.embIso (O.slide_old s) (O.slide_pass a ha)

/-- **An outer code and the code through a right carrier of a kept grade** (Lemma 15.17). -/
theorem braidV (m : Charged.KeptGrade period) (s : Bool) :
    ProbeHalfBraid (oldMix S O.code O.word O.emb s) ((S.V m.1).pass s) (O.passV m) := by
  have h := O.braid_letter (Charged.keptDLetter period true m) (Charged.isKeptD_keptDLetter period true m) s
  rw [chargedDCarrier_keptDLetter, Charged.keptSel_keptDLetter] at h
  simpa only [↓reduceIte] using h

/-- **An outer code and the code through a left carrier of a kept grade** (Lemma 15.17). -/
theorem braidW (m : Charged.KeptGrade period) (s : Bool) :
    ProbeHalfBraid (oldMix S O.code O.word O.emb s) ((S.W m.1).pass s) (O.passW m) := by
  have h := O.braid_letter (Charged.keptDLetter period false m) (Charged.isKeptD_keptDLetter period false m) s
  rw [chargedDCarrier_keptDLetter, Charged.keptSel_keptDLetter] at h
  simpa only [Bool.false_eq_true, ↓reduceIte] using h

end OpenedCode

end SymPlGH.Evaluation.Odd.Record
