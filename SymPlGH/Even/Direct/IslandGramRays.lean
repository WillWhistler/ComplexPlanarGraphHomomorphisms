module

public import SymPlGH.Even.Direct.IslandRangeTest
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.Leaf.LeafLaw

/-!
# The Gram messages of an island state by letters

Lemma 14.22.

The strip coefficients of a concatenation are the products of those of its parts, the colours between the parts summed
(`ReplayTable.stripCoeff_append`), so the Gram matrix of a state wrapped by a strip on `U V` is the Gram matrix wrapped
by `V`, then by `U` (`ReplayTable.stripGram_append`); the empty strip leaves it unchanged (`ReplayTable.stripGram_nil`).
The wrap by a word is the wrap by its letters, the last first (`ReplayTable.stripGram_eq_foldr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators Matrix

section Sums

variable {K : Type} [Field K]

/-- A sum of products of two double sums over words is the fourfold sum of the summed products. -/
theorem sumOver_quad_sep {ι : Type} [Fintype ι] (dim : ℕ → ℕ) (U V U' V' : Word)
    (A B : ι → List ℕ → List ℕ → K) :
    ∑ i : ι, sumOver dim U (fun p₁ => sumOver dim U' (fun d₁ => A i p₁ d₁)) *
        sumOver dim V (fun p₂ => sumOver dim V' (fun d₂ => B i p₂ d₂)) =
      sumOver dim U (fun p₁ => sumOver dim V (fun p₂ => sumOver dim V' (fun d₂ => sumOver dim U' (fun d₁ =>
        ∑ i : ι, A i p₁ d₁ * B i p₂ d₂)))) := by
  simp only [sumOver_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sumOver_sep2]
  refine sumOver_congr dim U fun p₁ _ => sumOver_congr dim V fun p₂ _ => ?_
  rw [← sumOver_sep2, sumOver_comm]

end Sums

section Strips

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The integrand of the strip coefficients of a concatenation at split coordinates: the passages through `U V` and its
dual split at the colours between the parts. -/
theorem ReplayTable.stripTerm_append (s : Bool) (U V : Word) {b₁ b₂ c₂ c₁ p₁ p₂ d₂ d₁ : List ℕ}
    (lb₁ : b₁.length = U.length) (lp₁ : p₁.length = U.length) (lc₂ : c₂.length = (WordNode.dualWord V).length)
    (ld₂ : d₂.length = (WordNode.dualWord V).length) (ld₁ : d₁.length = U.length)
    (r r₀ : Fin T.q × Fin T.q × Fin T.q) :
    wordBlock T.q (T.pass s) (U ++ V) r₀.2.2.val r.2.2.val (b₁ ++ b₂) (p₁ ++ p₂) *
        wordBlock T.q (T.pass s) (WordNode.dualWord V ++ WordNode.dualWord U) r.2.1.val r₀.2.1.val (c₂ ++ c₁)
          (d₂ ++ d₁) *
          wordBlock T.q (T.pass s) (U ++ V) r₀.1.val r.1.val (p₁ ++ p₂) (d₂ ++ d₁).reverse =
      ∑ r₁ : Fin T.q × Fin T.q × Fin T.q,
        (wordBlock T.q (T.pass s) U r₁.2.2.val r.2.2.val b₁ p₁ *
          wordBlock T.q (T.pass s) (WordNode.dualWord U) r.2.1.val r₁.2.1.val c₁ d₁ *
            wordBlock T.q (T.pass s) U r₁.1.val r.1.val p₁ d₁.reverse) *
        (wordBlock T.q (T.pass s) V r₀.2.2.val r₁.2.2.val b₂ p₂ *
          wordBlock T.q (T.pass s) (WordNode.dualWord V) r₁.2.1.val r₀.2.1.val c₂ d₂ *
            wordBlock T.q (T.pass s) V r₀.1.val r₁.1.val p₂ d₂.reverse) := by
  have ld₁' : d₁.reverse.length = U.length := by rw [List.length_reverse, ld₁]
  rw [List.reverse_append,
    wordBlock_append T.q (T.pass s) V r₀.2.2.val b₂ p₂ U r.2.2.val b₁ p₁ r.2.2.isLt lb₁ lp₁,
    wordBlock_append T.q (T.pass s) (WordNode.dualWord U) r.2.1.val c₁ d₁ (WordNode.dualWord V) r₀.2.1.val c₂ d₂
      r₀.2.1.isLt lc₂ ld₂,
    wordBlock_append T.q (T.pass s) V r₀.1.val p₂ d₂.reverse U r.1.val p₁ d₁.reverse r.1.isLt lp₁ ld₁',
    Finset.sum_mul_sum, Finset.sum_mul_sum, sum_triple_rev]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  ring

/-- **The strip coefficients of a concatenation are the products of those of its parts** (Lemma 14.22): the outer
coordinates of `U V` are those of `U` then `V`, those of its dual those of `V^v` then `U^v`, and the colours between the
two parts are summed. -/
theorem ReplayTable.stripCoeff_append (s : Bool) (U V : Word) {b₁ b₂ c₂ c₁ : List ℕ}
    (vb₁ : Valid T.old.dim U b₁) (vc₂ : Valid T.old.dim (WordNode.dualWord V) c₂)
    (r r₀ : Fin T.q × Fin T.q × Fin T.q) :
    T.stripCoeff s (U ++ V) (b₁ ++ b₂) (c₂ ++ c₁) r r₀ =
      ∑ r₁ : Fin T.q × Fin T.q × Fin T.q, T.stripCoeff s U b₁ c₁ r r₁ * T.stripCoeff s V b₂ c₂ r₁ r₀ := by
  unfold ReplayTable.stripCoeff
  rw [sumOver_quad_sep, WordNode.dualWord_append, sumOver_append_words]
  refine sumOver_congr _ U fun p₁ vp₁ => sumOver_congr _ V fun p₂ _ => ?_
  rw [sumOver_append_words]
  refine sumOver_congr _ _ fun d₂ vd₂ => sumOver_congr _ _ fun d₁ vd₁ => ?_
  exact T.stripTerm_append s U V (valid_length vb₁) (valid_length vp₁) (valid_length vc₂) (valid_length vd₂)
    ((valid_length vd₁).trans (length_dualWord U)) r r₀

/-- The strip coefficients of the empty strip are the identity. -/
theorem ReplayTable.stripCoeff_nil (s : Bool) (r r₀ : Fin T.q × Fin T.q × Fin T.q) :
    T.stripCoeff s [] [] [] r r₀ = if r₀ = r then 1 else 0 := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨a₀, b₀, c₀⟩ := r₀
  simp only [ReplayTable.stripCoeff, sumOver, WordNode.dualWord, List.reverse_nil, List.map_nil, wordBlock,
    Prod.mk.injEq, Fin.val_inj]
  split_ifs <;> simp_all

/-- **The matrix of the strip coefficients** at a pair of outer coordinates `b` of `Y` and `c` of `Y^v` (Lemma 14.22,
`C_(b c)`). -/
def ReplayTable.stripMat (s : Bool) (Y : Word) (b c : List ℕ) :
    Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K :=
  fun r r₀ => T.stripCoeff s Y b c r r₀

omit [StarRing K] in
/-- An entry of a sum of matrices over the assignments of a word is the sum of the entries. -/
theorem sumOver_matrix_entry {ι κ : Type} (dim : ℕ → ℕ) (w : Word) (f : List ℕ → Matrix ι κ K) (i : ι) (j : κ) :
    sumOver dim w f i j = sumOver dim w (fun l => f l i j) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [sumOver, Matrix.sum_apply, ih]

/-- **The Gram matrix of a wrapped state as a sum of matrix products** (Lemma 14.22): `Σ_(b, c) C_(b c) G C_(b c)^*`. -/
theorem ReplayTable.stripGram_eq_sum (s : Bool) (Y : Word)
    (G : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K) :
    T.stripGram s Y G = sumOver T.old.dim Y (fun b => sumOver T.old.dim (WordNode.dualWord Y) (fun c =>
      T.stripMat s Y b c * G * (T.stripMat s Y b c)ᴴ)) := by
  funext r r'
  simp only [sumOver_matrix_entry]
  unfold ReplayTable.stripGram
  refine sumOver_congr _ Y fun b _ => sumOver_congr _ _ fun c _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ReplayTable.stripMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun r₀' _ => by ring

/-- The matrices of the strip coefficients of a concatenation are the products of those of its parts. -/
theorem ReplayTable.stripMat_append (s : Bool) (U V : Word) {b₁ b₂ c₂ c₁ : List ℕ}
    (vb₁ : Valid T.old.dim U b₁) (vc₂ : Valid T.old.dim (WordNode.dualWord V) c₂) :
    T.stripMat s (U ++ V) (b₁ ++ b₂) (c₂ ++ c₁) = T.stripMat s U b₁ c₁ * T.stripMat s V b₂ c₂ := by
  funext r r₀
  rw [Matrix.mul_apply]
  exact T.stripCoeff_append s U V vb₁ vc₂ r r₀

/-- **The empty strip leaves a Gram matrix unchanged.** -/
theorem ReplayTable.stripGram_nil (s : Bool)
    (G : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K) : T.stripGram s [] G = G := by
  have hm : T.stripMat s [] [] [] = 1 := by
    funext r r₀
    rw [Matrix.one_apply]
    simp only [ReplayTable.stripMat, T.stripCoeff_nil, eq_comm]
  have hd : WordNode.dualWord ([] : Word) = [] := rfl
  rw [T.stripGram_eq_sum, hd]
  simp only [sumOver, hm, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Three sums over words with the last brought to the front. -/
theorem sumOver_swap3 {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (A B C : Word)
    (g : List ℕ → List ℕ → List ℕ → M) :
    sumOver dim A (fun a => sumOver dim B (fun b => sumOver dim C (fun c => g a b c))) =
      sumOver dim C (fun c => sumOver dim A (fun a => sumOver dim B (fun b => g a b c))) := by
  rw [show (fun a => sumOver dim B (fun b => sumOver dim C (fun c => g a b c))) =
      (fun a => sumOver dim C (fun c => sumOver dim B (fun b => g a b c))) from
    funext fun a => sumOver_comm_gen dim B C (g a)]
  exact sumOver_comm_gen dim A C _

/-- **A strip on `U V` wraps by `V`, then by `U`** (Lemma 14.22). -/
theorem ReplayTable.stripGram_append (s : Bool) (U V : Word)
    (G : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K) :
    T.stripGram s (U ++ V) G = T.stripGram s U (T.stripGram s V G) := by
  rw [T.stripGram_eq_sum s (U ++ V), T.stripGram_eq_sum s U, T.stripGram_eq_sum s V, WordNode.dualWord_append,
    sumOver_append_words]
  refine sumOver_congr_gen _ U fun b₁ vb₁ => ?_
  simp only [sumOver_append_words]
  calc sumOver T.old.dim V (fun b₂ => sumOver T.old.dim (WordNode.dualWord V) (fun c₂ =>
          sumOver T.old.dim (WordNode.dualWord U) (fun c₁ =>
            T.stripMat s (U ++ V) (b₁ ++ b₂) (c₂ ++ c₁) * G * (T.stripMat s (U ++ V) (b₁ ++ b₂) (c₂ ++ c₁))ᴴ)))
        = sumOver T.old.dim V (fun b₂ => sumOver T.old.dim (WordNode.dualWord V) (fun c₂ =>
          sumOver T.old.dim (WordNode.dualWord U) (fun c₁ =>
            T.stripMat s U b₁ c₁ * (T.stripMat s V b₂ c₂ * G * (T.stripMat s V b₂ c₂)ᴴ) *
              (T.stripMat s U b₁ c₁)ᴴ))) :=
          sumOver_congr_gen _ V fun b₂ _ => sumOver_congr_gen _ _ fun c₂ vc₂ => sumOver_congr_gen _ _ fun c₁ _ => by
            rw [T.stripMat_append s U V vb₁ vc₂, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = sumOver T.old.dim (WordNode.dualWord U) (fun c₁ => sumOver T.old.dim V (fun b₂ =>
          sumOver T.old.dim (WordNode.dualWord V) (fun c₂ =>
            T.stripMat s U b₁ c₁ * (T.stripMat s V b₂ c₂ * G * (T.stripMat s V b₂ c₂)ᴴ) *
              (T.stripMat s U b₁ c₁)ᴴ))) := sumOver_swap3 _ _ _ _ _
      _ = _ := sumOver_congr_gen _ _ fun c₁ _ => by
          let φ : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K →+
              Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K :=
            (AddMonoidHom.mulRight (T.stripMat s U b₁ c₁)ᴴ).comp (AddMonoidHom.mulLeft (T.stripMat s U b₁ c₁))
          exact ((sumOver_mapAddHom _ φ V _).trans (sumOver_congr_gen _ V fun b₂ _ => sumOver_mapAddHom _ φ _ _)).symm

end Strips

/-! ## Rays -/

section Rays

variable {K : Type} [Field K] [DecidableEq K]

/-- **The ray of a matrix** (Lemma 14.22): `none` for zero,
otherwise the matrix divided by its first nonzero entry in a fixed enumeration of the coordinates. -/
def rayOf {ι : Type} [Fintype ι] (G : Matrix ι ι K) : Option (Matrix ι ι K) :=
  match (Finset.univ : Finset (ι × ι)).toList.find? (fun p => decide (G p.1 p.2 ≠ 0)) with
  | some p => some ((G p.1 p.2)⁻¹ • G)
  | none => none

/-- The representative of a ray: zero for the symbol of zero. -/
def rayRep {ι : Type} : Option (Matrix ι ι K) → Matrix ι ι K
  | some G => G
  | none => 0

/-- **A ray keeps no scale**: a nonzero multiple has the same ray. -/
theorem rayOf_smul {ι : Type} [Fintype ι] {c : K} (hc : c ≠ 0) (G : Matrix ι ι K) : rayOf (c • G) = rayOf G := by
  have hpred : (fun p : ι × ι => decide ((c • G) p.1 p.2 ≠ 0)) = (fun p => decide (G p.1 p.2 ≠ 0)) := by
    funext p
    simp [Matrix.smul_apply, hc]
  unfold rayOf
  rw [hpred]
  split
  · rename_i p hp
    have hne : G p.1 p.2 ≠ 0 := by simpa using List.find?_some hp
    congr 1
    rw [Matrix.smul_apply, smul_eq_mul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  · rfl

/-- **The representative of the ray of a matrix is a nonzero multiple of it.** -/
theorem rayRep_rayOf {ι : Type} [Fintype ι] (G : Matrix ι ι K) : ∃ c : K, c ≠ 0 ∧ rayRep (rayOf G) = c • G := by
  unfold rayOf
  split
  · rename_i p hp
    have hne : G p.1 p.2 ≠ 0 := by simpa using List.find?_some hp
    exact ⟨(G p.1 p.2)⁻¹, inv_ne_zero hne, rfl⟩
  · rename_i hp
    refine ⟨1, one_ne_zero, ?_⟩
    have h0 : G = 0 := by
      funext i j
      have := List.find?_eq_none.mp hp (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _))
      simpa using this
    rw [h0, smul_zero]
    rfl

/-- The ray of zero is the symbol of zero. -/
theorem rayOf_zero {ι : Type} [Fintype ι] : rayOf (0 : Matrix ι ι K) = none := by
  unfold rayOf
  split
  · rename_i p hp
    have hne := List.find?_some hp
    simp at hne
  · rfl

/-- **The ray of a homogeneous step is a function of the ray of its argument.** -/
theorem rayOf_map_rayOf {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι ι K → Matrix κ κ K)
    (hf : ∀ (c : K) (G : Matrix ι ι K), f (c • G) = c • f G) (G : Matrix ι ι K) :
    rayOf (f (rayRep (rayOf G))) = rayOf (f G) := by
  obtain ⟨c, hc, h⟩ := rayRep_rayOf G
  rw [h, hf, rayOf_smul hc]

/-- The ray of a step homogeneous in two arguments is a function of their rays. -/
theorem rayOf_map₂_rayOf {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι ι K → Matrix ι ι K → Matrix κ κ K)
    (hf : ∀ (c₁ c₂ : K) (G₁ G₂ : Matrix ι ι K), f (c₁ • G₁) (c₂ • G₂) = (c₁ * c₂) • f G₁ G₂)
    (G₁ G₂ : Matrix ι ι K) : rayOf (f (rayRep (rayOf G₁)) (rayRep (rayOf G₂))) = rayOf (f G₁ G₂) := by
  obtain ⟨c₁, hc₁, h₁⟩ := rayRep_rayOf G₁
  obtain ⟨c₂, hc₂, h₂⟩ := rayRep_rayOf G₂
  rw [h₁, h₂, hf, rayOf_smul (mul_ne_zero hc₁ hc₂)]

end Rays


/-! ## The messages of the tree by rays -/

section Homogeneous

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The message coordinates `(i, z, x)`: parent colour, output colour, input colour. -/
abbrev GramMsg (q : ℕ) (K : Type) := Matrix (Fin q × Fin q × Fin q) (Fin q × Fin q × Fin q) K

/-- The root coordinates `(z, x)`. -/
abbrev GramRoot (q : ℕ) (K : Type) := Matrix (Fin q × Fin q) (Fin q × Fin q) K

/-- **The counit of the root** (Lemma 14.22). -/
def gramCounit {q : ℕ} (G : GramMsg q K) : GramRoot q K :=
  fun r r' => ∑ i : Fin q, ∑ i' : Fin q, G (i, r.1, r.2) (i', r'.1, r'.2)

omit [StarRing K] in
/-- The Gram copy is bilinear in scalars. -/
theorem gramCopy_smul {q : ℕ} (c₁ c₂ : K) (G₁ G₂ : GramMsg q K) :
    gramCopy (c₁ • G₁) (c₂ • G₂) = (c₁ * c₂) • gramCopy G₁ G₂ := by
  funext r r'
  simp only [gramCopy, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

omit [StarRing K] in
/-- The Gram counit commutes with scalars. -/
theorem gramCounit_smul {q : ℕ} (c : K) (G : GramMsg q K) : gramCounit (c • G) = c • gramCounit G := by
  funext r r'
  simp only [gramCounit, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The strip Gram commutes with scalars. -/
theorem ReplayTable.stripGram_smul (s : Bool) (Y : Word) (c : K) (G : GramMsg T.q K) :
    T.stripGram s Y (c • G) = c • T.stripGram s Y G := by
  funext r r'
  simp only [ReplayTable.stripGram, Matrix.smul_apply, smul_eq_mul]
  rw [← sumOver_mul_left]
  refine sumOver_congr _ Y fun b _ => ?_
  rw [← sumOver_mul_left]
  refine sumOver_congr _ _ fun d _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun r₀' _ => by ring

end Homogeneous

section Transitions

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K)

/-- **The ray of a COPY product** (Lemma 14.22). -/
def copyRay {q : ℕ} (ρ₁ ρ₂ : Option (GramMsg q K)) : Option (GramMsg q K) := rayOf (gramCopy (rayRep ρ₁) (rayRep ρ₂))

/-- **The ray of a wrap by one letter** (Lemma 14.22). -/
def ReplayTable.wrapRay (s : Bool) (a : Letter) (ρ : Option (GramMsg T.q K)) : Option (GramMsg T.q K) :=
  rayOf (T.stripGram s [a] (rayRep ρ))

/-- **The ray of a wrap by a word**: the wraps by its letters, the last first. -/
def ReplayTable.wrapWordRay (s : Bool) (Y : Word) (ρ : Option (GramMsg T.q K)) : Option (GramMsg T.q K) :=
  Y.foldr (fun a ρ' => T.wrapRay s a ρ') ρ

/-- **The ray of the counit.** -/
def counitRay {q : ℕ} (ρ : Option (GramMsg q K)) : Option (GramRoot q K) := rayOf (gramCounit (rayRep ρ))

omit [StarRing K] in
/-- The ray of a Gram copy is the copy ray of the rays. -/
theorem rayOf_gramCopy {q : ℕ} (G₁ G₂ : GramMsg q K) : rayOf (gramCopy G₁ G₂) = copyRay (rayOf G₁) (rayOf G₂) :=
  (rayOf_map₂_rayOf gramCopy gramCopy_smul G₁ G₂).symm

omit [StarRing K] in
/-- The ray of a Gram counit is the counit ray. -/
theorem rayOf_gramCounit {q : ℕ} (G : GramMsg q K) : rayOf (gramCounit G) = counitRay (rayOf G) :=
  (rayOf_map_rayOf gramCounit gramCounit_smul G).symm

/-- The ray of a one-letter strip Gram is the wrap ray of the letter. -/
theorem ReplayTable.rayOf_stripGram_letter (s : Bool) (a : Letter) (G : GramMsg T.q K) :
    rayOf (T.stripGram s [a] G) = T.wrapRay s a (rayOf G) :=
  (rayOf_map_rayOf (T.stripGram s [a]) (T.stripGram_smul s [a]) G).symm

/-- **The ray of a wrap by a word is computed by its letters** (Lemma 14.22). -/
theorem ReplayTable.rayOf_stripGram (s : Bool) :
    ∀ (Y : Word) (G : GramMsg T.q K), rayOf (T.stripGram s Y G) = T.wrapWordRay s Y (rayOf G)
  | [], G => by rw [T.stripGram_nil]; rfl
  | a :: Y, G => by
      rw [show a :: Y = [a] ++ Y from rfl, T.stripGram_append, T.rayOf_stripGram_letter, rayOf_stripGram s Y G]
      rfl

/-- **The wrap by a concatenation is the wrap by the second part, then by the first.** -/
theorem ReplayTable.wrapWordRay_append (s : Bool) (U V : Word) (ρ : Option (GramMsg T.q K)) :
    T.wrapWordRay s (U ++ V) ρ = T.wrapWordRay s U (T.wrapWordRay s V ρ) := by
  unfold ReplayTable.wrapWordRay
  rw [List.foldr_append]

/-- The ray of the message of a decoder on its input word. -/
def ReplayTable.leafRay (s : Bool) (word : ℕ → Word) (dec input : ℕ) : Option (GramMsg T.q K) :=
  rayOf (T.chainGram s word dec input [])

/-- **The ray of the message of a chain of strips** (Lemma 14.22): the leaf ray wrapped by the strips from the decoder
outwards. -/
def ReplayTable.chainRay (s : Bool) (word : ℕ → Word) (dec input : ℕ) :
    List StripLink → Option (GramMsg T.q K)
  | [] => T.leafRay s word dec input
  | l :: rest => T.wrapWordRay s (TreeAddrs.stripPart word l) (ReplayTable.chainRay s word dec input rest)

/-- **The ray of the message of the grafts** (Lemma 14.22): the COPY products of the chains in contour order. -/
def ReplayTable.graftsRay (s : Bool) (word : ℕ → Word) : List GraftedDecoder → Option (GramMsg T.q K)
  | [] => rayOf (T.graftsGram s word [])
  | g :: gs => copyRay (T.chainRay s word g.decoder g.input g.links) (ReplayTable.graftsRay s word gs)

/-- The ray of a chain Gram is the chain ray. -/
theorem ReplayTable.rayOf_chainGram (s : Bool) (word : ℕ → Word) (dec input : ℕ) :
    ∀ links : List StripLink, rayOf (T.chainGram s word dec input links) = T.chainRay s word dec input links
  | [] => rfl
  | l :: rest => by
      rw [ReplayTable.chainGram, T.rayOf_stripGram, rayOf_chainGram s word dec input rest]
      rfl

/-- The ray of a graft Gram is the graft ray. -/
theorem ReplayTable.rayOf_graftsGram (s : Bool) (word : ℕ → Word) :
    ∀ gs : List GraftedDecoder, rayOf (T.graftsGram s word gs) = T.graftsRay s word gs
  | [] => rfl
  | g :: gs => by
      rw [ReplayTable.graftsGram, rayOf_gramCopy, T.rayOf_chainGram, rayOf_graftsGram s word gs]
      rfl

/-- **The ray of the Gram matrix of the tree, computed on the tree by rays** (Lemma 14.22). -/
theorem RootTree.rayOf_gram (t : RootTree) (word : ℕ → Word) :
    rayOf (t.gram T word) = counitRay (T.graftsRay t.shore word t.grafts) := by
  rw [← T.rayOf_graftsGram, ← rayOf_gramCounit]
  rfl

/-- **The range test on a ray**: the chart projection fixes the representative. -/
def rangeRay {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (B : Matrix ι κ K) (ρ : Option (Matrix κ κ K)) : Bool :=
  decide (Bᴴ * B * rayRep ρ = rayRep ρ)

/-- **The range test of a vacuum is a test on the ray of the Gram matrix of the tree** (Lemma 14.22). -/
theorem RootTree.rangeTest_eq_ray {X : T.FoldedExtraction} (t : RootTree) (I : T.IslandCompletion X t.shore)
    (word : ℕ → Word) (ω : ℕ) :
    t.rangeTest I word ω = rangeRay (IslandGram.readChart T X t.shore I.chart ω) (rayOf (t.gram T word)) := by
  obtain ⟨c, hc, h⟩ := rayRep_rayOf (t.gram T word)
  unfold RootTree.rangeTest rangeRay
  rw [h, Matrix.mul_smul]
  exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => smul_right_injective _ hc e⟩

end Transitions


/-! ## The leaf messages -/

section Leaves

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The old letters in both orientations. -/
def ReplayTable.oldAlphabet : List Letter := T.oldLetters.flatMap fun l => [(l, false), (l, true)]

/-- A letter with an old name is in the old alphabet. -/
theorem ReplayTable.mem_oldAlphabet {a : Letter} (ha : a.1 ∈ T.oldLetters) : a ∈ T.oldAlphabet := by
  obtain ⟨l, b⟩ := a
  refine List.mem_flatMap.mpr ⟨l, ha, ?_⟩
  cases b <;> simp

/-- **The message of a decoder read on a word** (Lemma 14.22). -/
def ReplayTable.decoderGram (s : Bool) (dec : ℕ) (Z : Word) : GramMsg T.q K :=
  gramOn T.old.dim Z (T.gramArray s Z (fun u i => T.old.coupon dec [] (Z ++ [(T.L.strand s, false)]) (u ++ [i]) []))

/-- **A decoder that vanishes on a word has the zero message there.** -/
theorem ReplayTable.decoderGram_eq_zero {s : Bool} {dec : ℕ} {Z : Word}
    (h : ∀ o, T.old.coupon dec [] (Z ++ [(T.L.strand s, false)]) o [] = 0) : T.decoderGram s dec Z = 0 := by
  funext r r'
  simp only [ReplayTable.decoderGram, gramOn, ReplayTable.gramArray, h, mul_zero, sumOver_zero_gen, zero_mul,
    Matrix.zero_apply]

end Leaves

section LeafRays

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K)

/-- The ray of the message of a decoder read on a word. -/
def ReplayTable.decoderRay (s : Bool) (dec : ℕ) (Z : Word) : Option (GramMsg T.q K) := rayOf (T.decoderGram s dec Z)

/-- **A decoder that vanishes on a word has the symbol of zero there.** -/
theorem ReplayTable.decoderRay_eq_none {s : Bool} {dec : ℕ} {Z : Word}
    (h : ∀ o, T.old.coupon dec [] (Z ++ [(T.L.strand s, false)]) o [] = 0) : T.decoderRay s dec Z = none := by
  rw [ReplayTable.decoderRay, T.decoderGram_eq_zero h, rayOf_zero]

end LeafRays


/-! ## The ray table -/

section Table

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K)

/-- **A family of messages for the ray table** of the shore `s` (Lemma 14.22): it contains the
messages of the decoders of the shore on the old words, the empty product and zero, it is closed under the COPY product
and under the wraps by the old letters in both orientations, and it has finitely many rays. -/
structure ReplayTable.RayFamily (s : Bool) (Act : Set (GramMsg T.q K)) : Prop where
  leaf : ∀ dec ∈ T.decoders s, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ T.oldLetters) → T.decoderGram s dec Z ∈ Act
  empty : (fun r r' => (if r.2.1 = r.2.2 then 1 else 0) * (if r'.2.1 = r'.2.2 then 1 else 0) :
    GramMsg T.q K) ∈ Act
  zero : (0 : GramMsg T.q K) ∈ Act
  copy : ∀ G₁ ∈ Act, ∀ G₂ ∈ Act, gramCopy G₁ G₂ ∈ Act
  wrap : ∀ a : Letter, a.1 ∈ T.oldLetters → ∀ G ∈ Act, T.stripGram s [a] G ∈ Act
  finite : (rayOf '' Act).Finite

variable {T} {s : Bool} {Act : Set (GramMsg T.q K)}

/-- **The ray table**: the rays of the family, an explicit finite set. -/
def ReplayTable.RayFamily.table (F : T.RayFamily s Act) : Finset (Option (GramMsg T.q K)) := F.finite.toFinset

/-- The ray table as a list without repetitions, for indexing. -/
def ReplayTable.RayFamily.list (F : T.RayFamily s Act) : List (Option (GramMsg T.q K)) := F.table.toList

/-- A ray is in the list of a ray family exactly when it is in its table. -/
theorem ReplayTable.RayFamily.mem_list (F : T.RayFamily s Act) {ρ : Option (GramMsg T.q K)} :
    ρ ∈ F.list ↔ ρ ∈ F.table := Finset.mem_toList

/-- A ray is in the table exactly when it is the ray of some Gram in the action. -/
theorem ReplayTable.RayFamily.mem_table (F : T.RayFamily s Act) {ρ : Option (GramMsg T.q K)} :
    ρ ∈ F.table ↔ ∃ G ∈ Act, rayOf G = ρ := by
  unfold ReplayTable.RayFamily.table
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The ray of a decoder of the shore on an old word is in the table. -/
theorem ReplayTable.RayFamily.leaf_mem (F : T.RayFamily s Act) {dec : ℕ} (hdec : dec ∈ T.decoders s) {Z : Word}
    (hZ : ∀ a ∈ Z, a.1 ∈ T.oldLetters) : T.decoderRay s dec Z ∈ F.table :=
  F.mem_table.mpr ⟨_, F.leaf dec hdec Z hZ, rfl⟩

/-- The ray of the empty product is in the table. -/
theorem ReplayTable.RayFamily.empty_mem (F : T.RayFamily s Act) (word : ℕ → Word) :
    T.graftsRay s word [] ∈ F.table :=
  F.mem_table.mpr ⟨_, F.empty, rfl⟩

/-- The symbol of zero is in the table. -/
theorem ReplayTable.RayFamily.zero_mem (F : T.RayFamily s Act) : (none : Option (GramMsg T.q K)) ∈ F.table :=
  F.mem_table.mpr ⟨0, F.zero, rayOf_zero⟩

/-- **The table is closed under the COPY product of rays.** -/
theorem ReplayTable.RayFamily.copy_mem (F : T.RayFamily s Act) {ρ₁ ρ₂ : Option (GramMsg T.q K)}
    (h₁ : ρ₁ ∈ F.table) (h₂ : ρ₂ ∈ F.table) : copyRay ρ₁ ρ₂ ∈ F.table := by
  obtain ⟨G₁, hG₁, rfl⟩ := F.mem_table.mp h₁
  obtain ⟨G₂, hG₂, rfl⟩ := F.mem_table.mp h₂
  exact F.mem_table.mpr ⟨_, F.copy G₁ hG₁ G₂ hG₂, rayOf_gramCopy G₁ G₂⟩

/-- **The table is closed under the wrap by an old letter.** -/
theorem ReplayTable.RayFamily.wrap_mem (F : T.RayFamily s Act) {a : Letter} (ha : a.1 ∈ T.oldLetters)
    {ρ : Option (GramMsg T.q K)} (hρ : ρ ∈ F.table) : T.wrapRay s a ρ ∈ F.table := by
  obtain ⟨G, hG, rfl⟩ := F.mem_table.mp hρ
  exact F.mem_table.mpr ⟨_, F.wrap a ha G hG, T.rayOf_stripGram_letter s a G⟩

/-- **The table is closed under the wrap by an old word**, so the wrap at a word node is a function on the table. -/
theorem ReplayTable.RayFamily.wrapWord_mem (F : T.RayFamily s Act) :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ∀ {ρ : Option (GramMsg T.q K)}, ρ ∈ F.table →
      T.wrapWordRay s Y ρ ∈ F.table
  | [], _, _, hρ => hρ
  | a :: Y, hY, _, hρ => F.wrap_mem (hY a List.mem_cons_self)
      (ReplayTable.RayFamily.wrapWord_mem F Y (fun b hb => hY b (List.mem_cons_of_mem _ hb)) hρ)

/-- **The ray of a chain of strips on old words ending at a decoder of the shore is in the table.** -/
theorem ReplayTable.RayFamily.chainRay_mem (F : T.RayFamily s Act) (word : ℕ → Word) {dec input : ℕ}
    (hdec : dec ∈ T.decoders s) (hin : ∀ a ∈ word input, a.1 ∈ T.oldLetters) :
    ∀ links : List StripLink, (∀ l ∈ links, ∀ a ∈ TreeAddrs.stripPart word l, a.1 ∈ T.oldLetters) →
      T.chainRay s word dec input links ∈ F.table
  | [], _ => F.leaf_mem hdec hin
  | l :: rest, h => F.wrapWord_mem _ (h l List.mem_cons_self)
      (ReplayTable.RayFamily.chainRay_mem F word hdec hin rest fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

/-- **The ray of the grafts of a tree on old words is in the table**: every message computed on the tree by rays is a
symbol of the table. -/
theorem ReplayTable.RayFamily.graftsRay_mem (F : T.RayFamily s Act) (word : ℕ → Word) :
    ∀ gs : List GraftedDecoder, (∀ g ∈ gs, g.decoder ∈ T.decoders s ∧ (∀ a ∈ word g.input, a.1 ∈ T.oldLetters) ∧
      ∀ l ∈ g.links, ∀ a ∈ TreeAddrs.stripPart word l, a.1 ∈ T.oldLetters) → T.graftsRay s word gs ∈ F.table
  | [], _ => F.empty_mem word
  | g :: gs, h => F.copy_mem
      (F.chainRay_mem word (h g List.mem_cons_self).1 (h g List.mem_cons_self).2.1 g.links (h g List.mem_cons_self).2.2)
      (ReplayTable.RayFamily.graftsRay_mem F word gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

end Table

end SymPlGH.Record.Direct
