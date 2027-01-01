module

public import SymPlGH.Even.Direct.WordPassages
public import SymPlGH.Even.Direct.Table.TableIsland
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.TransparentFilledSourceCube

/-!
# The range test of an island as a matrix identity

Lemma 14.22 (accept the candidate `M` when `Π_M G = G`, `G:= F_ψ F_ψ^*`,
equivalently when the individual range of `ψ` lies in `M`), Lemma 14.22. The reader of an island
state `ψ` on its contour word `Y` is the matrix of its slices `(x, z) ↦ h^Y_(x z) ψ` (`IslandGram.reader`); the chart
of the current of a vacuum, read at `[t, z, x]`, is a matrix on the strand colours (`IslandGram.readChart`). The
individual range of `ψ` lies in the current exactly when the chart projection `B^* B` fixes the reader
(`IslandGram.range_iff`), or any nonzero multiple of its Gram matrix (`IslandGram.range_iff_ray`, for a
star-compatible embedding into `ℂ`). Read in `ℂ`, the passage of a strand through an old word is the successive
passage of its letters (`IslandGram.wordPassC`), whose blocks form a magic array (`IslandGram.wordPassC_blocks`), and
the reader of `ψ` is the filled reader map of this passage (`IslandGram.reader_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.IslandGram

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix ComplexOrder

variable {K : Type} [Field K] [StarRing K]

/-- A projection fixes a matrix exactly when it fixes its Gram matrix, in a field with a star-compatible embedding
into `ℂ`. -/
theorem fixes_gram_iff (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (P : Matrix m m K) (A : Matrix m n K) :
    P * (A * Aᴴ) = A * Aᴴ ↔ P * A = A := by
  have h (B : Matrix m m K) : B * (A * Aᴴ) = 0 ↔ B * A = 0 := by
    have inj {p : Type} (U V : Matrix m p K) : U.map ι = V.map ι ↔ U = V :=
      (Matrix.map_injective ι.injective).eq_iff
    rw [← inj (B * (A * Aᴴ)) 0, ← inj (B * A) 0, Matrix.map_zero _ (map_zero ι),
      Matrix.map_zero _ (map_zero ι), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map ι hι]
    exact Matrix.mul_self_mul_conjTranspose_eq_zero _ _
  simpa only [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using h (P - 1)

variable (T : ReplayTable K) (X : T.FoldedExtraction) (s : Bool) (chart : ℕ → ℕ)
  (ω : ℕ) (Y : Word) (ψ : List ℕ → K)

/-- The reader of an island state: at the strand colours `(x, z)` and an assignment `y` of the contour word, the slice
`(h^Y_(x z) ψ)(y)`. -/
def reader : Matrix (Fin T.q × Fin T.q) (WordAssign T.old.dim Y) K :=
  fun x y => sumOver T.old.dim Y fun u =>
    wordBlock T.q (T.pass s) Y x.1 x.2 (WordAssign.toList Y y) u * ψ u

/-- The chart of the current of a vacuum read as a matrix on the strand colours: at `t` and `(x, z)` the entry at
`[t, z, x]`. -/
def readChart : Matrix (Fin (T.old.dim (X.vacLetter ω))) (Fin T.q × Fin T.q) K :=
  fun t x => T.old.coupon (chart ω) [] (chartWord T X s ω) [t.val, x.2.val, x.1.val] []

/-- **The range test** (Lemma 14.22): the individual range of `ψ` lies in the current of the vacuum `ω` exactly when the
chart projection fixes the reader. -/
theorem range_iff :
    IslandRangeConj T X s chart ω Y ψ ↔
      let B := readChart T X s chart ω
      Bᴴ * B * reader T s Y ψ = reader T s Y ψ := by
  let rec valid {dim : ℕ → ℕ} : ∀ (W : Word) (t : WordAssign dim W),
      Valid dim W (WordAssign.toList W t)
    | [], _ => List.Forall₂.nil
    | _ :: W, t => List.Forall₂.cons t.1.isLt (valid W t.2)
  dsimp only
  rw [Matrix.mul_assoc, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, readChart, reader]
  constructor
  · intro h x t
    exact h _ (valid _ t) _ _ x.1.isLt x.2.isLt
  · intro h y hy x z hx hz
    obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid hy
    exact h (⟨x, hx⟩, ⟨z, hz⟩) t

/-- A state vanishing at every assignment passes the range test at every vacuum. -/
theorem rangeConj_of_zero (h : ∀ y, Valid T.old.dim Y y → ψ y = 0) : IslandRangeConj T X s chart ω Y ψ := by
  have hz : ∀ (x z : ℕ) (y : List ℕ),
      sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x z y y' * ψ y') = 0 := by
    intro x z y
    rw [sumOver_eq_sum_wordAssign]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [h _ (range_iff.valid Y u), mul_zero]
  intro y _ x z _ _
  simp [hz]

/-- **The range test on a ray of the Gram matrix** (Lemma 14.22): any nonzero multiple of the Gram matrix of the reader
may replace the reader. -/
theorem range_iff_ray (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (G : Matrix (Fin T.q × Fin T.q) (Fin T.q × Fin T.q) K)
    (ray : ∃ c : K, c ≠ 0 ∧ G = c • (reader T s Y ψ * (reader T s Y ψ)ᴴ)) :
    IslandRangeConj T X s chart ω Y ψ ↔
      let B := readChart T X s chart ω
      Bᴴ * B * G = G := by
  obtain ⟨c, hc, rfl⟩ := ray
  dsimp only
  rw [range_iff, Matrix.mul_smul, (smul_right_injective _ hc).eq_iff, fixes_gram_iff ι hι]

section Complex

variable (ι : K →+* ℂ)

/-- The passage of a strand through a letter, read in `ℂ` as a matrix on the coordinates of the letter and the colours
of the strand. -/
def letterPassC (x : Letter) : Matrix (Fin (T.old.dim x.1) × Fin T.q) (Fin T.q × Fin (T.old.dim x.1)) ℂ :=
  fun p r => ι (T.pass s x p.2.val r.1.val p.1.val r.2.val)

variable {T ι} in
/-- **The blocks of the passage through an old letter form a magic array** (Theorem 14.1), read in `ℂ`. -/
theorem letterPassC_blocks (hι : ∀ a, ι (star a) = star (ι a)) {x : Letter} (hx : x.1 ∈ T.oldLetters) :
    CheckerboardBlockProjections (letterPassC T s ι x) := by
  have mg := T.magic s
  refine ⟨fun a z => ?_, fun a z z' => ?_, fun z a c => ?_, fun a => ?_, fun z => ?_⟩
  · ext y w
    simp only [passageBlock, letterPassC, Matrix.conjTranspose_apply]
    rw [← hι, mg.selfAdjoint x hx]
  · ext y w
    simp only [passageBlock, letterPassC, Matrix.mul_apply, ← map_mul]
    rw [← map_sum, mg.rowOrthogonal x hx a.val z.val z'.val a.isLt z.isLt z'.isLt y.val w.val y.isLt w.isLt]
    by_cases h : z = z'
    · subst h; simp [passageBlock, letterPassC]
    · have h' : z.val ≠ z'.val := fun e => h (Fin.ext e)
      simp [h, h']
  · ext y w
    simp only [passageBlock, letterPassC, Matrix.mul_apply, ← map_mul]
    rw [← map_sum]
    by_cases h : a = c
    · subst h
      rw [mg.idempotent x hx a.val z.val a.isLt z.isLt y.val w.val y.isLt w.isLt]
      simp [passageBlock, letterPassC]
    · have h' : a.val ≠ c.val := fun e => h (Fin.ext e)
      rw [mg.orthogonal x hx a.val c.val z.val a.isLt c.isLt z.isLt h' y.val w.val y.isLt w.isLt]
      simp [h]
  · ext y w
    simp only [Matrix.sum_apply, passageBlock, letterPassC, Matrix.one_apply]
    rw [← map_sum, mg.row x hx a.val a.isLt y.val w.val y.isLt w.isLt]
    by_cases h : y = w
    · subst h; simp
    · have h' : y.val ≠ w.val := fun e => h (Fin.ext e)
      simp [h, h']
  · ext y w
    simp only [Matrix.sum_apply, passageBlock, letterPassC, Matrix.one_apply]
    rw [← map_sum, mg.column x hx z.val z.isLt y.val w.val y.isLt w.isLt]
    by_cases h : y = w
    · subst h; simp
    · have h' : y.val ≠ w.val := fun e => h (Fin.ext e)
      simp [h, h']

/-- The passage of a strand through a word, read in `ℂ`: the successive passage of its letters. -/
def wordPassC (Y : Word) : Matrix (WordAssign T.old.dim Y × Fin T.q) (Fin T.q × WordAssign T.old.dim Y) ℂ :=
  letterWordPassage (letterPassC T s ι) Y

/-- The empty letter passage has checkerboard block projections. -/
theorem emptyLetterPassage_blocks (n : ℕ) : CheckerboardBlockProjections (emptyLetterPassage n) := by
  refine ⟨fun a z => ?_, fun a z z' => ?_, fun z a c => ?_, fun a => ?_, fun z => ?_⟩
  · ext y w; cases y; cases w; by_cases h : a = z <;> simp [passageBlock, emptyLetterPassage, h]
  · ext y w; cases y; cases w
    by_cases h : z = z' <;> by_cases h1 : a = z <;> by_cases h2 : a = z' <;>
      simp_all [passageBlock, emptyLetterPassage, Matrix.mul_apply]
  · ext y w; cases y; cases w
    by_cases h : a = c <;> by_cases h1 : a = z <;> by_cases h2 : c = z <;>
      simp_all [passageBlock, emptyLetterPassage, Matrix.mul_apply]
  · ext y w; cases y; cases w; simp [passageBlock, emptyLetterPassage, Matrix.sum_apply]
  · ext y w; cases y; cases w; simp [passageBlock, emptyLetterPassage, Matrix.sum_apply]

variable {T ι} in
/-- **The blocks of the passage through an old word form a magic array** (Theorem 14.1), read in `ℂ`. -/
theorem wordPassC_blocks (hι : ∀ a, ι (star a) = star (ι a)) :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ T.oldLetters) → CheckerboardBlockProjections (wordPassC T s ι Y)
  | [], _ => emptyLetterPassage_blocks T.q
  | x :: W, h => (letterPassC_blocks s hι (h x List.mem_cons_self)).successiveCarrier
      (wordPassC_blocks hι W fun a ha => h a (List.mem_cons_of_mem x ha))

/-- The word block of the natural blocks of `H` is their word block on valid assignments. -/
theorem wordBlock_natBlock :
    ∀ (Y : Word) (j i : ℕ), i < T.q → ∀ (y' y : List ℕ), Valid T.old.dim Y y' → Valid T.old.dim Y y →
      wordBlock T.q (fun x => natBlock (letterPassC T s ι x)) Y j i y' y = ι (wordBlock T.q (T.pass s) Y j i y' y)
  | [], j, i, _, [], [], _, _ => by
      simp only [wordBlock]
      split_ifs <;> simp
  | x :: w, j, i, hi, a' :: y', a :: y, .cons ha' vy', .cons ha vy => by
      simp only [wordBlock, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [natBlock_lt _ k.isLt hi ha' ha, wordBlock_natBlock w j k.val k.isLt y' y vy' vy]
      rfl

/-- **The reader is the filled reader map of the passage** (Lemma 14.20), read in `ℂ`. -/
theorem reader_map (Y : Word) (ψ : List ℕ → K) :
    (reader T s Y ψ).map ι =
      filledReaderMap (wordPassC T s ι Y) (fun t => ι (ψ (WordAssign.toList Y t))) := by
  let rec valid {dim : ℕ → ℕ} : ∀ (W : Word) (t : WordAssign dim W),
      Valid dim W (WordAssign.toList W t)
    | [], _ => List.Forall₂.nil
    | _ :: W, t => List.Forall₂.cons t.1.isLt (valid W t.2)
  ext ⟨a, b⟩ t
  simp only [Matrix.map_apply, reader, filledReaderMap, Matrix.of_apply, filledReaderKraus, Matrix.mulVec,
    dotProduct, wordPassC, passageBlock_letterWordPassage, sumOver_eq_sum_wordAssign, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [wordBlock_natBlock T s ι Y a.val b.val b.isLt _ _ (valid Y t) (valid Y u)]

end Complex

end SymPlGH.Record.Direct.IslandGram
