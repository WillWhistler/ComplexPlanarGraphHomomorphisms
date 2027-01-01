module

public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Core.ComplexGramEquality

/-!
# The fine palette carrying the original marks (Lemma 15.16)

Lemma 15.16 (the fine palette of a support pair), Lemma 15.8, and
Lemma 15.16 (the density step at the neutral two-copy word, read in the fine palette).

The fine palette of `OddSupportPair.exists_supportFinePalette_seed` has the mask and the two flat fields on each
shore. Here it is enlarged by a label for every original mark, one for its conjugate power and one for the
constant table at every grade reducing to zero modulo the original order of the shore. With these labels the
banks of the fine and the original palette agree at every boundary, the currents reduced: an original operator
keeps its graph, ports and marks, each mark read as its label, and one constant mark at each vertex corrects
the current.

* `markWords`, `markGrades`, `markMirror`: on a shore with `n` marks of grades below `d`, for a root order `B`
  and a modulus `N` with `d ∣ N`, the words `[m]`, the word of `B − 1` copies of `m` and `N / d` empty words,
  with the grades `g_m`, `−g_m` and the multiples `j d` below `N`, and the mirror exchanging a mark with its
  power and the empty word of `j d` with that of `−j d`. The grades reduce to the sums of the grades of the
  words modulo `d` (`markGrades_same`, from `d ∣ B`), the mirror negates them modulo `N` (`markMirror_grade`),
  and the table of the mirrored word is the conjugate when every entry is zero or a `B`-th root of one
  (`markMirror_table`).
* `PlacedUnaryPalette.appendWords`: a placed palette followed by the product tables of words of original
  marks, each placed by its word at an isolated root (`leftWordPlaced`, `rightWordPlaced`). `markPalette`
  appends the words of `markWords`; `markLeftGrades`, `markLeftMirror`, `markLeftOld`, `markLeftLabel`,
  `markLeftConst` and the right ones give its grades below `N`, its mirror and the labels of the old labels,
  of the original marks and of the constants, with their tables and grades.
* `SupportFinePalette.MarkLabels`: every original mark is a label of a fine palette with the same table and
  grade, every grade reducing to zero modulo the original orders carries a label with the constant table one,
  and the core and the scalars of the original palette are read in the fine one.
* `OddSupportPair.exists_supportFinePalette_marks`: the fine palette of a support pair with the seed identities
  and the transfer of gadgets and placed operators of `OddSupportPair.exists_supportFinePalette_seed`, at the
  common modulus `N`, carrying the original marks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

section MarkWords

/-- The words of the marks of a shore with `n` marks, for a root order `B` and `c` constants: every mark
alone, then its `B − 1`-st power, then `c` empty words. -/
def markWords (n B c : ℕ) : Fin (n + (n + c)) → List (Fin n) :=
  Fin.addCases (fun m => [m]) (Fin.addCases (fun m => List.replicate (B - 1) m) fun _ => [])

/-- The grades of the words of `markWords` below a modulus `N`: the grade of a mark, the negative of the
grade for its power, and the multiple `j d` of the shore order `d` for the `j`-th empty word. -/
def markGrades {n : ℕ} (grade : Fin n → ℕ) (N d c : ℕ) : Fin (n + (n + c)) → ℕ :=
  Fin.addCases grade (Fin.addCases (fun m => (N - grade m) % N) fun j => j.val * d)

/-- The mirror of the words of `markWords`: a mark to its power and back, the `j`-th empty word to the
`(−j)`-th. -/
def markMirror (n c : ℕ) : Fin (n + (n + c)) → Fin (n + (n + c)) :=
  Fin.addCases (fun m => Fin.natAdd n (Fin.castAdd c m))
    (Fin.addCases (fun m => Fin.castAdd (n + c) m) fun j => Fin.natAdd n (Fin.natAdd n (-j)))

variable {n : ℕ} (grade : Fin n → ℕ) {N d : ℕ}

/-- The mark grades are less than `N`. -/
theorem markGrades_lt (positive : 0 < N) (live : 0 < d) (divides : d ∣ N) (lt : ∀ m, grade m < d)
    (i : Fin (n + (n + N / d))) : markGrades grade N d (N / d) i < N := by
  have le : d ≤ N := Nat.le_of_dvd positive divides
  refine Fin.addCases (fun m => ?_) (fun i => Fin.addCases (fun m => ?_) (fun j => ?_) i) i
  · simp only [markGrades, Fin.addCases_left]
    exact (lt m).trans_le le
  · simp only [markGrades, Fin.addCases_right, Fin.addCases_left]
    exact Nat.mod_lt _ positive
  · simp only [markGrades, Fin.addCases_right]
    calc j.val * d < N / d * d := Nat.mul_lt_mul_of_pos_right j.isLt live
      _ = N := Nat.div_mul_cancel divides

/-- Modulo `d`, each mark grade is the sum of the grades of its mark word. -/
theorem markGrades_same (divides : d ∣ N) (B : ℕ) (one : 1 ≤ B) (dividesB : d ∣ B) (lt : ∀ m, grade m < d)
    (positive : 0 < N) (i : Fin (n + (n + N / d))) :
    (markGrades grade N d (N / d) i : ZMod d) = (((markWords n B (N / d) i).map grade).sum : ℕ) := by
  have le : d ≤ N := Nat.le_of_dvd positive divides
  have vanish : (N : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff N d).mpr divides
  have vanishB : (B : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff B d).mpr dividesB
  refine Fin.addCases (fun m => ?_) (fun i => Fin.addCases (fun m => ?_) (fun j => ?_) i) i
  · simp [markGrades, markWords]
  · simp only [markGrades, markWords, Fin.addCases_right, Fin.addCases_left, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ divides, ZMod.natCast_mod,
      Nat.cast_sub ((lt m).le.trans le), vanish, Nat.cast_mul, Nat.cast_sub one, vanishB]
    ring
  · simp only [markGrades, markWords, Fin.addCases_right, List.map_nil, List.sum_nil, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, Nat.cast_zero]

/-- The mark mirror negates the mark grade modulo `N`. -/
theorem markMirror_grade (positive : 0 < N) (divides : d ∣ N) (lt : ∀ m, grade m < d)
    (i : Fin (n + (n + N / d))) :
    (markGrades grade N d (N / d) (markMirror n (N / d) i) : ZMod N) =
      -(markGrades grade N d (N / d) i : ZMod N) := by
  have le : d ≤ N := Nat.le_of_dvd positive divides
  have whole : N / d * d = N := Nat.div_mul_cancel divides
  refine Fin.addCases (fun m => ?_) (fun i => Fin.addCases (fun m => ?_) (fun j => ?_) i) i
  · simp only [markMirror, markGrades, Fin.addCases_left, Fin.addCases_right]
    rw [ZMod.natCast_mod, Nat.cast_sub ((lt m).le.trans le), ZMod.natCast_self, zero_sub]
  · simp only [markMirror, markGrades, Fin.addCases_left, Fin.addCases_right]
    rw [ZMod.natCast_mod, Nat.cast_sub ((lt m).le.trans le), ZMod.natCast_self, zero_sub, neg_neg]
  · simp only [markMirror, markGrades, Fin.addCases_right]
    rw [Fin.val_neg']
    by_cases zero : j.val = 0
    · rw [zero, Nat.sub_zero, Nat.mod_self, zero_mul, Nat.cast_zero, neg_zero]
    · have small : N / d - j.val < N / d := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero zero)
      rw [Nat.mod_eq_of_lt small, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub j.isLt.le, sub_mul,
        ← Nat.cast_mul, whole, ZMod.natCast_self, zero_sub]

/-- The graded product table of the mirrored mark word is the conjugate of that of the mark word. -/
theorem markMirror_table {l : ℕ} {F : Type*} [Field F] (fields : List (Fin l → F)) (e : F →+* ℂ) {B c : ℕ}
    (two : 2 ≤ B) (roots : ∀ m a, fields.get m a = 0 ∨ fields.get m a ^ B = 1)
    (i : Fin (fields.length + (fields.length + c))) (a : Fin l) :
    e (gradedProductTable fields (markWords fields.length B c (markMirror fields.length c i)) a) =
      star (e (gradedProductTable fields (markWords fields.length B c i) a)) := by
  have conj (m : Fin fields.length) : e (fields.get m a) ^ (B - 1) = star (e (fields.get m a)) := by
    rcases roots m a with zero | root
    · rw [zero, map_zero, zero_pow (by omega), star_zero]
    · exact SymPlGH.complex_pow_pred_eq_star _ B (by omega) (by rw [← map_pow, root, map_one])
  refine Fin.addCases (fun m => ?_) (fun i => Fin.addCases (fun m => ?_) (fun j => ?_) i) i
  · simp only [markMirror, markWords, Fin.addCases_left, Fin.addCases_right, gradedProductTable_apply,
      List.map_replicate, List.prod_replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_pow]
    exact conj m
  · simp only [markMirror, markWords, Fin.addCases_left, Fin.addCases_right, gradedProductTable_apply,
      List.map_replicate, List.prod_replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_pow]
    rw [conj m, star_star]
  · simp only [markMirror, markWords, Fin.addCases_right, gradedProductTable_apply, List.map_nil,
      List.prod_nil, map_one, star_one]

end MarkWords

section Append

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A word of original left marks placed at an isolated root carrying the word, with the sum of the grades
of its marks and the product of their fields. -/
def leftWordPlaced (R : ResiduePalette P) (word : List (Fin P.leftFields.length)) :
    PlacedUnaryField R false (((word.map R.left_grade).sum : ℕ) : ZMod (R.shoreOrder false))
      (gradedProductTable P.leftFields word ∘ leftUnaryIndex) := by
  let F := PlacedUnaryField.ofWord R false word
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    rfl
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · exact congrArg _ (shoreWordValue_left word a)
    · cases typed

/-- A word of original right marks placed at an isolated root carrying the word, with the sum of the
grades of its marks and the product of their fields. -/
def rightWordPlaced (R : ResiduePalette P) (word : List (Fin P.rightFields.length)) :
    PlacedUnaryField R true (((word.map R.right_grade).sum : ℕ) : ZMod (R.shoreOrder true))
      (gradedProductTable P.rightFields word ∘ rightUnaryIndex) := by
  let F := PlacedUnaryField.ofWord R true word
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    rfl
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · exact congrArg _ (shoreWordValue_right word b)

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R) {kL kR : ℕ} (wordsL : Fin kL → List (Fin P.leftFields.length))
  (wordsR : Fin kR → List (Fin P.rightFields.length))

/-- The left tables of `A` followed by the tables of the words `wordsL`. -/
def appendLeftTable : Fin (A.leftFields.length + kL) → Fin l → P.field.K :=
  Fin.addCases A.leftFields.get fun i => gradedProductTable P.leftFields (wordsL i)

/-- The right tables of `A` followed by the tables of the words `wordsR`. -/
def appendRightTable : Fin (A.rightFields.length + kR) → Fin r → P.field.K :=
  Fin.addCases A.rightFields.get fun i => gradedProductTable P.rightFields (wordsR i)

/-- The left grades of `A` followed by the grades of the words `wordsL`. -/
def appendLeftGrade : Fin (A.leftFields.length + kL) → Fin R.leftOrder :=
  Fin.addCases A.left_grade fun i => gradeFin R.leftPositive (((wordsL i).map R.left_grade).sum : ℕ)

/-- The right grades of `A` followed by the grades of the words `wordsR`. -/
def appendRightGrade : Fin (A.rightFields.length + kR) → Fin R.rightOrder :=
  Fin.addCases A.right_grade fun i => gradeFin R.rightPositive (((wordsR i).map R.right_grade).sum : ℕ)

/-- The placements of the left labels of `A` followed by those of the words `wordsL`. -/
def appendLeftPlaced : ∀ j, PlacedUnaryField R false (A.appendLeftGrade wordsL j).val
    (A.appendLeftTable wordsL j ∘ leftUnaryIndex) :=
  Fin.addCases
    (motive := fun j => PlacedUnaryField R false (A.appendLeftGrade wordsL j).val
      (A.appendLeftTable wordsL j ∘ leftUnaryIndex))
    (fun i => PlacedUnaryField.recast (by simp [appendLeftGrade]) (by simp [appendLeftTable]) (A.leftPlacement i))
    (fun i => PlacedUnaryField.recast
        (by simp only [appendLeftGrade, Fin.addCases_right]; exact (gradeFin_cast _ _).symm)
      (by simp [appendLeftTable]) (leftWordPlaced R (wordsL i)))

/-- The placements of the right labels of `A` followed by those of the words `wordsR`. -/
def appendRightPlaced : ∀ j, PlacedUnaryField R true (A.appendRightGrade wordsR j).val
    (A.appendRightTable wordsR j ∘ rightUnaryIndex) :=
  Fin.addCases
    (motive := fun j => PlacedUnaryField R true (A.appendRightGrade wordsR j).val
      (A.appendRightTable wordsR j ∘ rightUnaryIndex))
    (fun i => PlacedUnaryField.recast (by simp [appendRightGrade]) (by simp [appendRightTable]) (A.rightPlacement i))
    (fun i => PlacedUnaryField.recast
        (by simp only [appendRightGrade, Fin.addCases_right]; exact (gradeFin_cast _ _).symm)
      (by simp [appendRightTable]) (rightWordPlaced R (wordsR i)))

/-- **The placed palette `A` followed by the products of words of original marks** on both shores, each
new label placed by its word at an isolated root. -/
abbrev appendWords : PlacedUnaryPalette R where
  leftFields := List.ofFn (A.appendLeftTable wordsL)
  rightFields := List.ofFn (A.appendRightTable wordsR)
  left_grade j := A.appendLeftGrade wordsL (Fin.cast List.length_ofFn j)
  right_grade j := A.appendRightGrade wordsR (Fin.cast List.length_ofFn j)
  leftPlacement j := PlacedUnaryField.recast rfl (by rw [List.get_ofFn])
    (A.appendLeftPlaced wordsL (Fin.cast List.length_ofFn j))
  rightPlacement j := PlacedUnaryField.recast rfl (by rw [List.get_ofFn])
    (A.appendRightPlaced wordsR (Fin.cast List.length_ofFn j))

/-- The left fields of the palette with appended words are the appended left table. -/
theorem appendWords_leftFields_get (j : Fin (A.appendWords wordsL wordsR).leftFields.length) :
    (A.appendWords wordsL wordsR).leftFields.get j = A.appendLeftTable wordsL (Fin.cast List.length_ofFn j) :=
  List.get_ofFn _ _

/-- The right fields of the palette with appended words are the appended right table. -/
theorem appendWords_rightFields_get (j : Fin (A.appendWords wordsL wordsR).rightFields.length) :
    (A.appendWords wordsL wordsR).rightFields.get j =
      A.appendRightTable wordsR (Fin.cast List.length_ofFn j) :=
  List.get_ofFn _ _

end PlacedUnaryPalette

end Append

section MarkPalette

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R) (B N : ℕ)

/-- **The placed palette `A` followed by the original marks** (Lemma 15.16): on each shore every
original mark, then its `B − 1`-st power, then `N / d` copies of the constant table one, `d` the order of
the shore. -/
abbrev markPalette : PlacedUnaryPalette R :=
  A.appendWords (markWords P.leftFields.length B (N / R.leftOrder))
    (markWords P.rightFields.length B (N / R.rightOrder))

/-- The left grades of `markPalette` below `N`, extending `g₀` on the labels of `A`. -/
def markLeftGrades (g₀ : Fin A.leftFields.length → ℕ) : Fin (A.markPalette B N).leftFields.length → ℕ :=
  fun j => Fin.addCases g₀ (markGrades R.left_grade N R.leftOrder (N / R.leftOrder)) (Fin.cast List.length_ofFn j)

/-- The right grades of `markPalette` below `N`, extending `g₀` on the labels of `A`. -/
def markRightGrades (g₀ : Fin A.rightFields.length → ℕ) : Fin (A.markPalette B N).rightFields.length → ℕ :=
  fun j => Fin.addCases g₀ (markGrades R.right_grade N R.rightOrder (N / R.rightOrder))
    (Fin.cast List.length_ofFn j)

/-- The mirror of the left labels of `markPalette`, extending `σ` on the labels of `A`. -/
def markLeftMirror (σ : Fin A.leftFields.length → Fin A.leftFields.length) :
    Fin (A.markPalette B N).leftFields.length → Fin (A.markPalette B N).leftFields.length :=
  fun j => Fin.cast List.length_ofFn.symm
    (Fin.addCases (fun i => Fin.castAdd _ (σ i))
      (fun i => Fin.natAdd _ (markMirror P.leftFields.length (N / R.leftOrder) i)) (Fin.cast List.length_ofFn j))

/-- The mirror of the right labels of `markPalette`, extending `σ` on the labels of `A`. -/
def markRightMirror (σ : Fin A.rightFields.length → Fin A.rightFields.length) :
    Fin (A.markPalette B N).rightFields.length → Fin (A.markPalette B N).rightFields.length :=
  fun j => Fin.cast List.length_ofFn.symm
    (Fin.addCases (fun i => Fin.castAdd _ (σ i))
      (fun i => Fin.natAdd _ (markMirror P.rightFields.length (N / R.rightOrder) i)) (Fin.cast List.length_ofFn j))

/-- The label of a left label of `A` in `markPalette`. -/
def markLeftOld (i : Fin A.leftFields.length) : Fin (A.markPalette B N).leftFields.length :=
  Fin.cast List.length_ofFn.symm (Fin.castAdd _ i)

/-- The label of a right label of `A` in `markPalette`. -/
def markRightOld (i : Fin A.rightFields.length) : Fin (A.markPalette B N).rightFields.length :=
  Fin.cast List.length_ofFn.symm (Fin.castAdd _ i)

/-- The label of an original left mark in `markPalette`. -/
def markLeftLabel (m : Fin P.leftFields.length) : Fin (A.markPalette B N).leftFields.length :=
  Fin.cast List.length_ofFn.symm (Fin.natAdd _ (Fin.castAdd _ m))

/-- The label of an original right mark in `markPalette`. -/
def markRightLabel (m : Fin P.rightFields.length) : Fin (A.markPalette B N).rightFields.length :=
  Fin.cast List.length_ofFn.symm (Fin.natAdd _ (Fin.castAdd _ m))

/-- The label of the left constant of grade `k`, a multiple of the left order, in `markPalette`. -/
def markLeftConst (positive : 0 < N) (divides : R.leftOrder ∣ N) (k : ZMod N) :
    Fin (A.markPalette B N).leftFields.length :=
  haveI : NeZero N := ⟨positive.ne'⟩
  Fin.cast List.length_ofFn.symm (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _
    ⟨k.val / R.leftOrder, (Nat.div_lt_iff_lt_mul R.leftPositive).mpr
      (by rw [Nat.div_mul_cancel divides]; exact ZMod.val_lt k)⟩)))

/-- The label of the right constant of grade `k`, a multiple of the right order, in `markPalette`. -/
def markRightConst (positive : 0 < N) (divides : R.rightOrder ∣ N) (k : ZMod N) :
    Fin (A.markPalette B N).rightFields.length :=
  haveI : NeZero N := ⟨positive.ne'⟩
  Fin.cast List.length_ofFn.symm (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _
    ⟨k.val / R.rightOrder, (Nat.div_lt_iff_lt_mul R.rightPositive).mpr
      (by rw [Nat.div_mul_cancel divides]; exact ZMod.val_lt k)⟩)))

variable {A B N}

/-- The left grades of the mark palette are less than `N`. -/
theorem markLeftGrades_lt {g₀ : Fin A.leftFields.length → ℕ} (lt₀ : ∀ j, g₀ j < N) (positive : 0 < N)
    (divides : R.leftOrder ∣ N) (j : Fin (A.markPalette B N).leftFields.length) :
    A.markLeftGrades B N g₀ j < N := by
  unfold markLeftGrades
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left]; exact lt₀ i
  · rw [Fin.addCases_right]
    exact markGrades_lt _ positive R.leftPositive divides R.leftGrade_lt i

/-- The right grades of the mark palette are less than `N`. -/
theorem markRightGrades_lt {g₀ : Fin A.rightFields.length → ℕ} (lt₀ : ∀ j, g₀ j < N) (positive : 0 < N)
    (divides : R.rightOrder ∣ N) (j : Fin (A.markPalette B N).rightFields.length) :
    A.markRightGrades B N g₀ j < N := by
  unfold markRightGrades
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left]; exact lt₀ i
  · rw [Fin.addCases_right]
    exact markGrades_lt _ positive R.rightPositive divides R.rightGrade_lt i

/-- Modulo the left order, the left grades of the mark palette are its residue grades. -/
theorem markLeftGrades_same {g₀ : Fin A.leftFields.length → ℕ}
    (same₀ : ∀ j, (g₀ j : ZMod R.leftOrder) = (A.left_grade j).val) (positive : 0 < N) (divides : R.leftOrder ∣ N)
    (one : 1 ≤ B) (dividesB : R.leftOrder ∣ B) (j : Fin (A.markPalette B N).leftFields.length) :
    (A.markLeftGrades B N g₀ j : ZMod R.leftOrder) = (A.markPalette B N).residuePalette.left_grade j := by
  change _ = (((A.appendLeftGrade _ (Fin.cast List.length_ofFn j)).val : ℕ) : ZMod R.leftOrder)
  unfold markLeftGrades appendLeftGrade
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left, Fin.addCases_left]; exact same₀ i
  · rw [Fin.addCases_right, Fin.addCases_right, gradeFin_cast]
    exact markGrades_same _ divides B one dividesB R.leftGrade_lt positive i

/-- Modulo the right order, the right grades of the mark palette are its residue grades. -/
theorem markRightGrades_same {g₀ : Fin A.rightFields.length → ℕ}
    (same₀ : ∀ j, (g₀ j : ZMod R.rightOrder) = (A.right_grade j).val) (positive : 0 < N)
    (divides : R.rightOrder ∣ N) (one : 1 ≤ B) (dividesB : R.rightOrder ∣ B)
    (j : Fin (A.markPalette B N).rightFields.length) :
    (A.markRightGrades B N g₀ j : ZMod R.rightOrder) = (A.markPalette B N).residuePalette.right_grade j := by
  change _ = (((A.appendRightGrade _ (Fin.cast List.length_ofFn j)).val : ℕ) : ZMod R.rightOrder)
  unfold markRightGrades appendRightGrade
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left, Fin.addCases_left]; exact same₀ i
  · rw [Fin.addCases_right, Fin.addCases_right, gradeFin_cast]
    exact markGrades_same _ divides B one dividesB R.rightGrade_lt positive i

/-- The left mirror of the mark palette negates the left grade modulo `N`. -/
theorem markLeftMirror_grade {g₀ : Fin A.leftFields.length → ℕ} {σ : Fin A.leftFields.length → Fin A.leftFields.length}
    (grade₀ : ∀ j, (g₀ (σ j) : ZMod N) = -(g₀ j : ZMod N)) (positive : 0 < N) (divides : R.leftOrder ∣ N)
    (j : Fin (A.markPalette B N).leftFields.length) :
    (A.markLeftGrades B N g₀ (A.markLeftMirror B N σ j) : ZMod N) = -(A.markLeftGrades B N g₀ j : ZMod N) := by
  unfold markLeftGrades markLeftMirror
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; exact grade₀ i
  · rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
    exact markMirror_grade _ positive divides R.leftGrade_lt i

/-- The right mirror of the mark palette negates the right grade modulo `N`. -/
theorem markRightMirror_grade {g₀ : Fin A.rightFields.length → ℕ}
    {σ : Fin A.rightFields.length → Fin A.rightFields.length}
    (grade₀ : ∀ j, (g₀ (σ j) : ZMod N) = -(g₀ j : ZMod N)) (positive : 0 < N) (divides : R.rightOrder ∣ N)
    (j : Fin (A.markPalette B N).rightFields.length) :
    (A.markRightGrades B N g₀ (A.markRightMirror B N σ j) : ZMod N) = -(A.markRightGrades B N g₀ j : ZMod N) := by
  unfold markRightGrades markRightMirror
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (Fin.cast List.length_ofFn j)
  · rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; exact grade₀ i
  · rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
    exact markMirror_grade _ positive divides R.rightGrade_lt i

/-- The left field at the mirrored index is the conjugate of the left field. -/
theorem markLeftMirror_table {σ : Fin A.leftFields.length → Fin A.leftFields.length}
    (table₀ : ∀ j a, P.field.complexEmbedding (A.leftFields.get (σ j) a) =
      star (P.field.complexEmbedding (A.leftFields.get j a)))
    (two : 2 ≤ B) (roots : ∀ m a, P.leftFields.get m a = 0 ∨ P.leftFields.get m a ^ B = 1)
    (j : Fin (A.markPalette B N).leftFields.length) (a : Fin l) :
    P.field.complexEmbedding ((A.markPalette B N).leftFields.get (A.markLeftMirror B N σ j) a) =
      star (P.field.complexEmbedding ((A.markPalette B N).leftFields.get j a)) := by
  rw [appendWords_leftFields_get, appendWords_leftFields_get]
  have hj : Fin.cast List.length_ofFn (A.markLeftMirror B N σ j) =
      Fin.addCases (fun i => Fin.castAdd _ (σ i))
        (fun i => Fin.natAdd _ (markMirror P.leftFields.length (N / R.leftOrder) i)) (Fin.cast List.length_ofFn j) :=
    rfl
  rw [hj]
  generalize Fin.cast List.length_ofFn j = i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.addCases_left, appendLeftTable]; exact table₀ i a
  · simp only [Fin.addCases_right, appendLeftTable]
    exact markMirror_table P.leftFields P.field.complexEmbedding two roots i a

/-- The right field at the mirrored index is the conjugate of the right field. -/
theorem markRightMirror_table {σ : Fin A.rightFields.length → Fin A.rightFields.length}
    (table₀ : ∀ j b, P.field.complexEmbedding (A.rightFields.get (σ j) b) =
      star (P.field.complexEmbedding (A.rightFields.get j b)))
    (two : 2 ≤ B) (roots : ∀ m b, P.rightFields.get m b = 0 ∨ P.rightFields.get m b ^ B = 1)
    (j : Fin (A.markPalette B N).rightFields.length) (b : Fin r) :
    P.field.complexEmbedding ((A.markPalette B N).rightFields.get (A.markRightMirror B N σ j) b) =
      star (P.field.complexEmbedding ((A.markPalette B N).rightFields.get j b)) := by
  rw [appendWords_rightFields_get, appendWords_rightFields_get]
  have hj : Fin.cast List.length_ofFn (A.markRightMirror B N σ j) =
      Fin.addCases (fun i => Fin.castAdd _ (σ i))
        (fun i => Fin.natAdd _ (markMirror P.rightFields.length (N / R.rightOrder) i))
        (Fin.cast List.length_ofFn j) :=
    rfl
  rw [hj]
  generalize Fin.cast List.length_ofFn j = i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.addCases_left, appendRightTable]; exact table₀ i b
  · simp only [Fin.addCases_right, appendRightTable]
    exact markMirror_table P.rightFields P.field.complexEmbedding two roots i b

/-- The mark palette keeps the old left fields. -/
theorem markLeftOld_get (i : Fin A.leftFields.length) :
    (A.markPalette B N).leftFields.get (A.markLeftOld B N i) = A.leftFields.get i := by
  rw [appendWords_leftFields_get]
  simp only [markLeftOld, appendLeftTable, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]

/-- The mark palette keeps the old right fields. -/
theorem markRightOld_get (i : Fin A.rightFields.length) :
    (A.markPalette B N).rightFields.get (A.markRightOld B N i) = A.rightFields.get i := by
  rw [appendWords_rightFields_get]
  simp only [markRightOld, appendRightTable, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]

/-- The mark palette keeps the grades of the old left fields. -/
theorem markLeftOld_grade (g₀ : Fin A.leftFields.length → ℕ) (i : Fin A.leftFields.length) :
    A.markLeftGrades B N g₀ (A.markLeftOld B N i) = g₀ i := by
  simp only [markLeftGrades, markLeftOld, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]

/-- The mark palette keeps the grades of the old right fields. -/
theorem markRightOld_grade (g₀ : Fin A.rightFields.length → ℕ) (i : Fin A.rightFields.length) :
    A.markRightGrades B N g₀ (A.markRightOld B N i) = g₀ i := by
  simp only [markRightGrades, markRightOld, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]

/-- The left label fields of the mark palette are the left fields of the original palette. -/
theorem markLeftLabel_get (m : Fin P.leftFields.length) (a : Fin l) :
    (A.markPalette B N).leftFields.get (A.markLeftLabel B N m) a = P.leftFields.get m a := by
  rw [appendWords_leftFields_get]
  simp [markLeftLabel, appendLeftTable, markWords, gradedProductTable_apply]

/-- The right label fields of the mark palette are the right fields of the original palette. -/
theorem markRightLabel_get (m : Fin P.rightFields.length) (b : Fin r) :
    (A.markPalette B N).rightFields.get (A.markRightLabel B N m) b = P.rightFields.get m b := by
  rw [appendWords_rightFields_get]
  simp [markRightLabel, appendRightTable, markWords, gradedProductTable_apply]

/-- The grades of the left label fields are the original left grades. -/
theorem markLeftLabel_grade (g₀ : Fin A.leftFields.length → ℕ) (m : Fin P.leftFields.length) :
    A.markLeftGrades B N g₀ (A.markLeftLabel B N m) = R.left_grade m := by
  simp [markLeftGrades, markLeftLabel, markGrades]

/-- The grades of the right label fields are the original right grades. -/
theorem markRightLabel_grade (g₀ : Fin A.rightFields.length → ℕ) (m : Fin P.rightFields.length) :
    A.markRightGrades B N g₀ (A.markRightLabel B N m) = R.right_grade m := by
  simp [markRightGrades, markRightLabel, markGrades]

/-- The left constant fields of the mark palette are identically one. -/
theorem markLeftConst_get (positive : 0 < N) (divides : R.leftOrder ∣ N) (k : ZMod N) (a : Fin l) :
    (A.markPalette B N).leftFields.get (A.markLeftConst B N positive divides k) a = 1 := by
  rw [appendWords_leftFields_get]
  simp only [markLeftConst, appendLeftTable, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, markWords,
    gradedProductTable_apply, List.map_nil, List.prod_nil]

/-- The right constant fields of the mark palette are identically one. -/
theorem markRightConst_get (positive : 0 < N) (divides : R.rightOrder ∣ N) (k : ZMod N) (b : Fin r) :
    (A.markPalette B N).rightFields.get (A.markRightConst B N positive divides k) b = 1 := by
  rw [appendWords_rightFields_get]
  simp only [markRightConst, appendRightTable, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, markWords,
    gradedProductTable_apply, List.map_nil, List.prod_nil]

/-- The left constant field at a kernel current `k` has grade `k`. -/
theorem markLeftConst_grade (g₀ : Fin A.leftFields.length → ℕ) (positive : 0 < N) (divides : R.leftOrder ∣ N)
    (k : ZMod N) (kernel : ZMod.castHom divides (ZMod R.leftOrder) k = 0) :
    (A.markLeftGrades B N g₀ (A.markLeftConst B N positive divides k) : ZMod N) = k := by
  have : NeZero N := ⟨positive.ne'⟩
  have dvd : R.leftOrder ∣ k.val := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at kernel
    exact kernel
  simp only [markLeftGrades, markLeftConst, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, markGrades]
  rw [Nat.div_mul_cancel dvd, ZMod.natCast_zmod_val]

/-- The right constant field at a kernel current `k` has grade `k`. -/
theorem markRightConst_grade (g₀ : Fin A.rightFields.length → ℕ) (positive : 0 < N) (divides : R.rightOrder ∣ N)
    (k : ZMod N) (kernel : ZMod.castHom divides (ZMod R.rightOrder) k = 0) :
    (A.markRightGrades B N g₀ (A.markRightConst B N positive divides k) : ZMod N) = k := by
  have : NeZero N := ⟨positive.ne'⟩
  have dvd : R.rightOrder ∣ k.val := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at kernel
    exact kernel
  simp only [markRightGrades, markRightConst, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right, markGrades]
  rw [Nat.div_mul_cancel dvd, ZMod.natCast_zmod_val]

end PlacedUnaryPalette

end MarkPalette

/-- **The original marks and the constants as labels of a fine palette** (Lemma 15.16): every original
mark of the palette `R` is a label of `X` with the same table and the same grade, every grade of `X` reducing
to zero modulo the orders of `R` carries a label with the constant table one, and the core and the scalars of
`R` are read in `X`. -/
structure SupportFinePalette.MarkLabels {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) {P : Presentation q q} (R : ResiduePalette P)
    (hl : R.leftOrder ∣ X.palette.leftOrder) (hr : R.rightOrder ∣ X.palette.rightOrder) where
  leftMark : Fin P.leftFields.length → Fin X.presentation.leftFields.length
  rightMark : Fin P.rightFields.length → Fin X.presentation.rightFields.length
  leftMark_read : ∀ m a, X.presentation.field.complexEmbedding (X.presentation.leftFields.get (leftMark m) a) =
    P.field.complexEmbedding (P.leftFields.get m a)
  rightMark_read : ∀ m b, X.presentation.field.complexEmbedding (X.presentation.rightFields.get (rightMark m) b) =
    P.field.complexEmbedding (P.rightFields.get m b)
  leftMark_grade : ∀ m, X.palette.left_grade (leftMark m) = R.left_grade m
  rightMark_grade : ∀ m, X.palette.right_grade (rightMark m) = R.right_grade m
  leftConst : ZMod X.palette.leftOrder → Fin X.presentation.leftFields.length
  rightConst : ZMod X.palette.rightOrder → Fin X.presentation.rightFields.length
  leftConst_read : ∀ k a, X.presentation.field.complexEmbedding (X.presentation.leftFields.get (leftConst k) a) = 1
  rightConst_read : ∀ k b, X.presentation.field.complexEmbedding (X.presentation.rightFields.get (rightConst k) b) = 1
  leftConst_grade : ∀ k, ZMod.castHom hl (ZMod R.leftOrder) k = 0 →
    (X.palette.left_grade (leftConst k) : ZMod X.palette.leftOrder) = k
  rightConst_grade : ∀ k, ZMod.castHom hr (ZMod R.rightOrder) k = 0 →
    (X.palette.right_grade (rightConst k) : ZMod X.palette.rightOrder) = k
  block : ∀ a b, X.presentation.field.complexEmbedding (X.presentation.block a b) =
    P.field.complexEmbedding (P.block a b)
  scalar : ∀ s : P.field.K, ∃ s' : X.presentation.field.K,
    X.presentation.field.complexEmbedding s' = P.field.complexEmbedding s

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **(Section 15): the fine palette of a support pair carrying the original marks**
(Lemma 15.16). Under the hypotheses of `OddSupportPair.exists_supportFinePalette_seed`, for a root order `B` of
the entries of the original fields, divisible by both orders of `R`, the support pair has a fine palette with
the seed identities, all of whose gadgets and placed operators are original ones up to a nonzero scalar, the
port currents reduced, and which carries every original mark and the constants of every grade reducing to
zero (`SupportFinePalette.MarkLabels`): besides the mask and the two flat fields it has every original mark
at its grade, its `B − 1`-st power at the negative grade, and the constant table one at every multiple of
the order of each shore. -/
theorem OddSupportPair.exists_supportFinePalette_marks (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n)
    (B : ℕ) (two : 2 ≤ B) (leftDividesB : R.leftOrder ∣ B) (rightDividesB : R.rightOrder ∣ B)
    (leftRoots : ∀ m a, P.leftFields.get m a = 0 ∨ P.leftFields.get m a ^ B = 1)
    (rightRoots : ∀ m b, P.rightFields.get m b = 0 ∨ P.rightFields.get m b ^ B = 1) :
    ∃ X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      (∃ w₀ : Fin q → ℂ, w₀ ≠ 0 ∧ (∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
        (∀ b, (core P *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
        (∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)) ∧
        ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) = κL * (core P *ᵥ w₀) j) ∧
      (∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            P.field.complexEmbedding (s * G₀.tensor pins)) ∧
      (∀ s : X.presentation.field.K, ∃ s' : P.field.K,
        X.presentation.field.complexEmbedding s = P.field.complexEmbedding s') ∧
      ∃ (hl : R.leftOrder ∣ X.palette.leftOrder) (hr : R.rightOrder ∣ X.palette.rightOrder),
      (∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → X.palette.PortCurrent)
        (p' : Fin b → X.palette.PortCurrent) (G : MarkedRectangularOperator X.palette u v p p'),
        ∃ (G₀ : MarkedRectangularOperator R u v
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p i).1, ZMod.castHom hr (ZMod R.rightOrder) (p i).2))
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p' i).1,
              ZMod.castHom hr (ZMod R.rightOrder) (p' i).2)))
          (s : P.field.K), s ≠ 0 ∧ ∀ y x,
          X.presentation.field.complexEmbedding (G.table y x) = P.field.complexEmbedding (s * G₀.table y x)) ∧
      Nonempty (X.MarkLabels R hl hr) := by
  let e := P.field.complexEmbedding
  obtain ⟨F⟩ := pair.nonempty_flatPalette hadamard finite
  let A3 := F.palette
  let FP := A3.markPalette B N
  let Q := FP.presentation
  have one : 1 ≤ B := by omega
  let gLn := A3.markLeftGrades B N (threeGrades N)
  let gRn := A3.markRightGrades B N (threeGrades N)
  have ltL : ∀ j, gLn j < N := A3.markLeftGrades_lt (threeGrades_lt positive) positive leftDivides
  have ltR : ∀ j, gRn j < N := A3.markRightGrades_lt (threeGrades_lt positive) positive rightDivides
  have sameL : ∀ j, (gLn j : ZMod FP.residuePalette.leftOrder) = FP.residuePalette.left_grade j :=
    A3.markLeftGrades_same (F.palette_leftSame leftDivides positive) positive leftDivides one leftDividesB
  have sameR : ∀ j, (gRn j : ZMod FP.residuePalette.rightOrder) = FP.residuePalette.right_grade j :=
    A3.markRightGrades_same (F.palette_rightSame rightDivides positive) positive rightDivides one rightDividesB
  let G := FP.residuePalette.regraded N positive gLn gRn ltL ltR
  have finiteG : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays G word).Finite := by
    intro n word
    exact (FP.finite_rays_of_original (finite n word)).subset
      (ResidueBoundaryGadget.rays_regraded_subset FP.residuePalette N positive leftDivides rightDivides
        gLn gRn ltL ltR sameL sameR word)
  let M : MarkedMirrorPlacement G :=
    { period := N
      positive := positive
      leftDivides := dvd_refl N
      rightDivides := dvd_refl N
      leftLabel := A3.markLeftMirror B N threeSwap
      rightLabel := A3.markRightMirror B N threeSwap
      left_grade := A3.markLeftMirror_grade (threeSwap_grade positive) positive leftDivides
      right_grade := A3.markRightMirror_grade (threeSwap_grade positive) positive rightDivides }
  have pred : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt positive), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have oldR (i : Fin 3) : gRn (A3.markRightOld B N i) = threeGrades N i := A3.markRightOld_grade _ i
  have oldL (i : Fin 3) : gLn (A3.markLeftOld B N i) = threeGrades N i := A3.markLeftOld_grade _ i
  have gradeR0 : ((gRn (A3.markRightOld B N (0 : Fin 3)) : ℕ) : ZMod N) = 0 := by
    rw [oldR]; exact Nat.cast_zero
  have gradeR1 : ((gRn (A3.markRightOld B N (1 : Fin 3)) : ℕ) : ZMod N) = -1 := by
    rw [oldR]; exact pred
  have gradeL0 : ((gLn (A3.markLeftOld B N (0 : Fin 3)) : ℕ) : ZMod N) = 0 := by
    rw [oldL]; exact Nat.cast_zero
  have gradeL1 : ((gLn (A3.markLeftOld B N (1 : Fin 3)) : ℕ) : ZMod N) = -1 := by
    rw [oldL]; exact pred
  let gMaskR : PlacedUnaryField G true 0 (pair.right.rightMaskTable ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast gradeR0
      (by funext x; exact congrFun (A3.markRightOld_get (B := B) (N := N) (0 : Fin 3)) (rightUnaryIndex x))
      (rightLabelPlacement G (A3.markRightOld B N (0 : Fin 3)))
  let gFieldR : PlacedUnaryField G true (-1) (F.flatR ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast gradeR1
      (by funext x; exact congrFun (A3.markRightOld_get (B := B) (N := N) (1 : Fin 3)) (rightUnaryIndex x))
      (rightLabelPlacement G (A3.markRightOld B N (1 : Fin 3)))
  let gMaskL : PlacedUnaryField G false 0 (pair.leftMaskTable ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast gradeL0
      (by funext x; exact congrFun (A3.markLeftOld_get (B := B) (N := N) (0 : Fin 3)) (leftUnaryIndex x))
      (leftLabelPlacement G (A3.markLeftOld B N (0 : Fin 3)))
  let gFieldL : PlacedUnaryField G false (-1) (F.flatL ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast gradeL1
      (by funext x; exact congrFun (A3.markLeftOld_get (B := B) (N := N) (1 : Fin 3)) (leftUnaryIndex x))
      (leftLabelPlacement G (A3.markLeftOld B N (1 : Fin 3)))
  have edge (a b : Fin q) : Q.field.complexEmbedding (Q.block a b ^ (M.period - 1)) =
      star (Q.field.complexEmbedding (Q.block a b)) :=
    complexEmbedding_pow_pred Q positive torsion a b
  have left (m : Fin Q.leftFields.length) (a : Fin q) :
      Q.field.complexEmbedding (Q.leftFields.get (M.leftLabel m) a) =
        star (Q.field.complexEmbedding (Q.leftFields.get m a)) :=
    A3.markLeftMirror_table F.palette_leftConj two leftRoots m a
  have right (m : Fin Q.rightFields.length) (b : Fin q) :
      Q.field.complexEmbedding (Q.rightFields.get (M.rightLabel m) b) =
        star (Q.field.complexEmbedding (Q.rightFields.get m b)) :=
    A3.markRightMirror_table F.palette_rightConj two rightRoots m b
  obtain ⟨hL, readL⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  obtain ⟨hR, readR⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  let X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport :=
    ⟨Q, G, rfl, hadamard, rfl, fun a b => torsion a b, M, fun a b => torsion a b, edge, left, right,
      conj, keep, finiteG, pair.right.rightSupport_nonempty, pair.left.swapShores.rightSupport_nonempty,
      hL, hR, readL, readR, pair.right.rightMaskTable, gMaskR, pair.right.rightMaskTable_read e, F.flatR,
      gFieldR, F.offR, F.unitR, pair.leftMaskTable, gMaskL, pair.leftMaskTable_read, F.flatL, gFieldL, F.offL,
      F.unitL⟩
  have legal : ∀ n (word : Fin n → Bool) (G' : ResidueBoundaryGadget X.palette word),
      ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
        X.presentation.field.complexEmbedding (G'.tensor pins) = e (s * G₀.tensor pins) := by
    intro n word G'
    let G₁ := ResidueBoundaryGadget.ofRegraded FP.residuePalette N positive leftDivides rightDivides
      gLn gRn ltL ltR sameL sameR G'
    let t := PlacedUnaryPalette.OpenInput.totalScale FP G₁
    have live : t ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero FP G₁
    refine ⟨PlacedUnaryPalette.OpenInput.assemble FP G₁, t⁻¹, inv_ne_zero live, fun pins => ?_⟩
    rw [PlacedUnaryPalette.OpenInput.assemble_tensor, inv_mul_cancel_left₀ live]
    rfl
  have labels : X.MarkLabels R leftDivides rightDivides :=
    { leftMark := A3.markLeftLabel B N
      rightMark := A3.markRightLabel B N
      leftMark_read := fun m a => congrArg e (A3.markLeftLabel_get m a)
      rightMark_read := fun m b => congrArg e (A3.markRightLabel_get m b)
      leftMark_grade := fun m => A3.markLeftLabel_grade _ m
      rightMark_grade := fun m => A3.markRightLabel_grade _ m
      leftConst := A3.markLeftConst B N positive leftDivides
      rightConst := A3.markRightConst B N positive rightDivides
      leftConst_read := fun k a => (congrArg e (A3.markLeftConst_get positive leftDivides k a)).trans (map_one e)
      rightConst_read := fun k b =>
        (congrArg e (A3.markRightConst_get positive rightDivides k b)).trans (map_one e)
      leftConst_grade := fun k hk => A3.markLeftConst_grade _ positive leftDivides k hk
      rightConst_grade := fun k hk => A3.markRightConst_grade _ positive rightDivides k hk
      block := fun _ _ => rfl
      scalar := fun s => ⟨s, rfl⟩ }
  refine ⟨X, ⟨F.source, F.source_ne, F.source_right, F.source_left, F.seedR, F.seedL⟩, legal,
    fun s => ⟨s, rfl⟩, leftDivides, rightDivides, fun u v p p' G' => ?_, ⟨labels⟩⟩
  let G₁ := MarkedRectangularOperator.ofRegraded FP.residuePalette N positive leftDivides rightDivides
    gLn gRn ltL ltR sameL sameR G'
  let t := PlacedUnaryPalette.OpenInput.totalScale FP G₁.gadget
  have live : t ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero FP G₁.gadget
  refine ⟨FP.assembleOperator G₁, t⁻¹, inv_ne_zero live, fun y x => ?_⟩
  have tab : (FP.assembleOperator G₁).table y x = t * (show P.field.K from G'.table y x) := by
    have h := congrFun (congrFun (FP.assembleOperator_table G₁) y) x
    exact h.trans rfl
  change Q.field.complexEmbedding (G'.table y x) = e (t⁻¹ * (FP.assembleOperator G₁).table y x)
  rw [tab, inv_mul_cancel_left₀ live]
  rfl

end SymPlGH.Evaluation.Odd
