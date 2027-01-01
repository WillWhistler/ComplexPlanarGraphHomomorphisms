module

public import SymPlGH.Decision.Even.FlatMat
public import SymPlGH.Decision.Even.UnitTest
public import SymPlGH.Decision.Even.EndState

@[expose] public section

attribute [local simp] Function.swap

/-!
# Decompositions read from the word spaces

Section 42 (unitary decompositions of every old letter `X` and every pair of
names), with the encodings `E_X` of general words by normal words. In a flat
reading with the reference `ℂ` (identity flat projections) and no symmetric letters (every
symmetric word reads as a one-dimensional space), the encoding of a general word `X` is a
decomposition of its assignments into names (`encDecomp`): the names are the remainders with `R₀`
for the unit, the columns are the readings of the adjoints of the encoding blocks, the rows the
readings of the blocks, and `∑ col · row = 1` is the isometry of the encoding.

The decompositions of the name products are those of the words `R_i R_j` (`wordNames`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open scoped Kronecker

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} (r : FlatCat d)

/-- A name read as a general word: `R₀` is the empty word, `R_l` the one-letter word. -/
def wordOf : Option κ → Word (Λ ⊕ κ)
  | none => .empty
  | some l => .letter (.inr l)

/-- The realization of the word of an optional remainder is the remainder object. -/
theorem real_wordOf (k : Option κ) : real (gl R D) (wordOf (Λ := Λ) k) = rem R k := by
  cases k <;> rfl

/-- The colours of a name. -/
abbrev NameCol (R : κ → C) (D : Λ → C) (k : Option κ) : Type :=
  Fin (r.osz (real (gl R D) (wordOf (Λ := Λ) k)))

/-- The size hypotheses of the even branch: identity flat projections (reference `ℂ`) and
one-dimensional symmetric words. -/
structure EvenFlat (r : FlatCat d) (R : κ → C) (D : Λ → C) : Prop where
  fP : ∀ l, r.fP l = fid (szL r.dim l)
  sym : ∀ V : Word Λ, r.osz (real D V) = 1

/-- Under the even flat reading, the size of the normal word at `k` and `V` is the size of the word
    of `k`. -/
theorem osz_normal (h : EvenFlat r R D) (k : Option κ) (V : Word Λ) :
    r.osz (normal R D k V) = r.osz (real (gl R D) (wordOf (Λ := Λ) k)) := by
  rw [osz_tensor, h.sym V, mul_one, real_wordOf]

/-- Under the even flat reading, the matrix of an identity is the identity matrix. -/
theorem matOf_id (h : EvenFlat r R D) (X : C) : matOf r (𝟙 X) = 1 := by
  ext i j
  simp only [matOf, fm, r.read_id, h.fP, fid, Matrix.one_apply, Fin.ext_iff, i.isLt, and_true]

/-- The matrix of a list sum of maps is the sum of the matrices. -/
theorem matOf_list_sum {X Y : C} {ι : Type*} (l : List ι) (f : ι → (X ⟶ Y)) :
    matOf r (l.map f).sum = (l.map fun i => matOf r (f i)).sum := by
  induction l with
  | nil => exact matOf_zero r
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ext i j
    simp [matOf, fm, map_add]

/-- The column of an encoding block: the reading of its adjoint, with the colours of its name. -/
def blockCol (h : EvenFlat r R D) {A : C} (p : Block R D A) :
    Matrix (Fin (r.osz A)) (NameCol r R D p.1) ℂ :=
  Matrix.reindex (Equiv.refl _) (finCongr (osz_normal r h p.1 p.2.1)) (matOf r (d.adjoint p.2.2))

/-- The row of an encoding block: its reading, with the colours of its name. -/
def blockRow (h : EvenFlat r R D) {A : C} (p : Block R D A) :
    Matrix (NameCol r R D p.1) (Fin (r.osz A)) ℂ :=
  Matrix.reindex (finCongr (osz_normal r h p.1 p.2.1)) (Equiv.refl _) (matOf r p.2.2)

/-- The column times the row of a block is the matrix of the block map times its adjoint. -/
theorem blockCol_mul_blockRow (h : EvenFlat r R D) {A : C} (p : Block R D A) :
    blockCol r h p * blockRow r h p = matOf r (p.2.2 ≫ d.adjoint p.2.2) := by
  rw [matOf_comp, blockCol, blockRow, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]
  rfl

/-- **The decomposition of a list of blocks forming an isometry** (`∑ p p* = 1`). -/
def listDecomp (h : EvenFlat r R D) {A : C} (bl : List (Block R D A))
    (iso : IsIsometryList d bl) :
    Decomposition (K := ℂ) (NameCol r R D) (Fin (r.osz A)) where
  β := Fin bl.length
  name b := (bl.get b).1
  col b := blockCol r h (bl.get b)
  row b := blockRow r h (bl.get b)
  resolve := by
    have e := congrArg (matOf r) iso
    rw [matOf_id r h, matOf_list_sum] at e
    rw [← e, ← List.sum_ofFn]
    simp only [blockCol_mul_blockRow]
    congr 1
    exact List.ofFn_getElem_eq_map bl (fun p => matOf r (p.2.2 ≫ d.adjoint p.2.2))

/-- A decomposition with its rows reindexed by an equivalence. -/
def Decomposition.reindexRows {ι : Type*} {Hc : ι → Type*} [∀ i, Fintype (Hc i)] {Y Y' : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (e : Y' ≃ Y)
    (Δ : Decomposition (K := ℂ) Hc Y) : Decomposition (K := ℂ) Hc Y' where
  β := Δ.β
  name := Δ.name
  col b := Matrix.of fun y h => Δ.col b (e y) h
  row b := Matrix.of fun h y => Δ.row b h (e y)
  resolve := by
    ext y z
    have := congrFun (congrFun Δ.resolve (e y)) (e z)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at this ⊢
    rw [this]; simp only [e.injective.eq_iff]

/-- The colours of a pair of names as the assignments of the word `R_i R_j`. -/
def pairEquiv (i j : Option κ) :
    NameCol r R D i × NameCol r R D j ≃
      Fin (r.osz (real (gl R D) (.tensor (wordOf (Λ := Λ) i) (wordOf j)))) :=
  finProdFinEquiv.trans (finCongr (osz_tensor r _ _).symm)

/-- **The names of the word spaces** (Section 42): `R₀` is the unit, one-dimensional, and the
decomposition of `R_i R_j` is its encoding. -/
def wordNames (h : EvenFlat r R D) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (hP : P.Unitary d) (hE : E.Isometric d) : NameData (K := ℂ) (NameCol r R D) where
  zero := none
  unique := by
    have e : r.osz (real (gl R D) (wordOf (Λ := Λ) (none : Option κ))) = 1 := h.sym .empty
    exact (finCongr e).unique
  dec i j := Decomposition.reindexRows (pairEquiv r i j)
    (listDecomp r h _ (encodings_isometry hP hE (.tensor (wordOf i) (wordOf j))))

/-- The unit colour of the empty word. -/
def emptyCol (h : EvenFlat r R D) : Fin (r.osz (real (gl R D) (.empty : Word (Λ ⊕ κ)))) :=
  ⟨0, by have e : r.osz (real (gl R D) (.empty : Word (Λ ⊕ κ))) = 1 := h.sym .empty
         omega⟩

/-- A map from two intervals to the unit as a matrix on their assignments. -/
def pairForm (h : EvenFlat r R D) {Y₁ Y₂ : Word (Λ ⊕ κ)}
    (g : real (gl R D) (.tensor Y₁ Y₂) ⟶ real (gl R D) .empty) :
    Matrix (Fin (r.osz (real (gl R D) Y₁))) (Fin (r.osz (real (gl R D) Y₂))) ℂ :=
  Matrix.of fun y y' => matOf r g (emptyCol r h)
    (Fin.cast (osz_tensor r _ _).symm (finProdFinEquiv (y, y')))

/-- **The block test at the unit for two intervals, read as matrices** (Theorem 42.1). In the word
spaces of the even branch (no remainder map from a name `≠ R₀` to `R₀`), for a generated region
map `g : Y₁ Y₂ → 1` and decompositions of the two intervals whose columns are readings of generated
maps, every decomposed block of `g` vanishes on the summands of nonzero name of the decomposition
of the name product. This is the region hypothesis of `EndReading.twoTrees`. -/
theorem pair_blockTest (h : EvenFlat r R D) (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
    (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (hP : P.Unitary d)
    (hE : E.Isometric d) {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
    {Y₁ Y₂ : Word (Λ ⊕ κ)}
    (Δ₁ : Decomposition (K := ℂ) (NameCol r R D) (Fin (r.osz (real (gl R D) Y₁))))
    (Δ₂ : Decomposition (K := ℂ) (NameCol r R D) (Fin (r.osz (real (gl R D) Y₂))))
    (hc₁ : ∀ b, ∃ c : real (gl R D) (wordOf (Δ₁.name b)) ⟶ real (gl R D) Y₁,
      Generated d G c ∧ matOf r c = Δ₁.col b)
    (hc₂ : ∀ c, ∃ f : real (gl R D) (wordOf (Δ₂.name c)) ⟶ real (gl R D) Y₂,
      Generated d G f ∧ matOf r f = Δ₂.col c)
    {g : real (gl R D) (.tensor Y₁ Y₂) ⟶ real (gl R D) .empty} (hg : Generated d G g) :
    ∀ b c, ∀ e, ((wordNames r h P E hP hE).dec (Δ₁.name b) (Δ₂.name c)).name e ≠
        (wordNames r h P E hP hE).zero → ∀ x,
      ∑ p, ((Δ₁.col b)ᵀ * pairForm r h g * Δ₂.col c) p.1 p.2 *
        ((wordNames r h P E hP hE).dec _ _).col e p x = 0 := by
  intro b c e hne x
  obtain ⟨c₁, gc₁, mc₁⟩ := hc₁ b
  obtain ⟨c₂, gc₂, mc₂⟩ := hc₂ c
  set W := Word.tensor (wordOf (Λ := Λ) (Δ₁.name b)) (wordOf (Δ₂.name c)) with hW
  set blk := (encodings P E W).get e with hblk
  have hmem : blk ∈ encodings P E W := List.get_mem _ _
  have hne' : blk.1 ≠ none := hne
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne'
  have hbk : IsEmpty (bs.idx blk.1 none) := by rw [hk]; exact hb k
  have zero := generated_pair_block_zero 𝒮 bs P E hP hE hfam hg gc₁ gc₂ hmem hne' hbk
  have M := congrArg (matOf r) zero
  rw [matOf_comp, matOf_comp, matOf_tensor r h.fP, matOf_zero] at M
  have entry := congrFun (congrFun M (emptyCol r h)) (Fin.cast (osz_normal r h blk.1 blk.2.1).symm x)
  rw [Matrix.zero_apply] at entry
  rw [← entry]
  -- the two index changes
  let e₁ : Fin (r.osz (real (gl R D) Y₁)) × Fin (r.osz (real (gl R D) Y₂)) ≃
      Fin (r.osz (real (gl R D) (.tensor Y₁ Y₂))) :=
    finProdFinEquiv.trans (finCongr (osz_tensor r _ _).symm)
  simp only [Matrix.mul_apply]
  rw [← (pairEquiv r (Λ := Λ) (R := R) (D := D) (Δ₁.name b) (Δ₂.name c)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e₁.sum_comp]
  have hcol : ((wordNames r h P E hP hE).dec (Δ₁.name b) (Δ₂.name c)).col e p x =
      matOf r (d.adjoint blk.2.2) (pairEquiv r (Δ₁.name b) (Δ₂.name c) p)
        (Fin.cast (osz_normal r h blk.1 blk.2.1).symm x) := rfl
  rw [hcol, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, ← mc₁, ← mc₂, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₁ _ => ?_
  simp only [pairForm, Matrix.of_apply, e₁, pairEquiv, Equiv.trans_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply, kroneckerMap_apply]
  ring

/-- **The names of the encodings are names**: when every block target of the decompositions `e`
satisfies `nm`, so does every nonzero name of the encoding of every general word. -/
theorem enc_name {nm : κ → Prop} (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (htg : ∀ i l, ∀ x ∈ E.blocks i l, ∀ k, x.1 = some k → nm k) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), (∀ k, i = some k → nm k) →
      ∀ p ∈ enc P E Y i U, ∀ k, p.1 = some k → nm k
  | .empty, i, U, hi, p, hp, k, hk => by
    simp only [enc, List.mem_singleton] at hp; subst hp; exact hi k hk
  | .letter (.inl a), i, U, hi, p, hp, k, hk => by
    simp only [enc, List.mem_singleton] at hp; subst hp; exact hi k hk
  | .letter (.inr l), i, U, _, p, hp, k, hk => by
    simp only [enc, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact htg i l x hx k hk
  | .tensor Y₁ Y₂, i, U, hi, p, hp, k, hk => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨p₁, hp₁, q, hq, rfl⟩ := hp
    exact enc_name P E htg Y₂ p₁.1 p₁.2.1 (enc_name P E htg Y₁ i U hi p₁ hp₁) q hq k hk

/-- If every block of a decomposition has its tags named, so does every encoding of a general word. -/
theorem encodings_name {nm : κ → Prop} (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (htg : ∀ i l, ∀ x ∈ E.blocks i l, ∀ k, x.1 = some k → nm k) (X : Word (Λ ⊕ κ)) :
    ∀ p ∈ encodings P E X, ∀ k, p.1 = some k → nm k := by
  intro p hp k hk
  simp only [encodings, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact enc_name P E htg X none .empty (fun _ h => absurd h (by simp)) q hq k hk

/-- A map from one interval to the unit as a row on its assignments. -/
def singleForm (h : EvenFlat r R D) {Y : Word (Λ ⊕ κ)}
    (g : real (gl R D) Y ⟶ real (gl R D) .empty) : Matrix Unit (Fin (r.osz (real (gl R D) Y))) ℂ :=
  Matrix.of fun _ y => matOf r g (emptyCol r h) y

/-- **The block test at the unit for one interval, read as matrices** (Theorem 42.1: a map from one
interval to the unit uses only name zero). If the encoding of every name `R_k` (a remainder with `nm k`)
has no block of name `R₀`, then a generated map `g : Y → 1` vanishes on every column of nonzero name that
is the reading of a generated map, for a decomposition of `Y` into names. Old letters are remainders as
well and may have a block of name `R₀`; the hypothesis is only asked at names. This is the region
hypothesis of `EndReading.oneTree`. -/
theorem single_blockTest (h : EvenFlat r R D) (𝒮 : SymmetricSpaces D d)
    (bs : RemainderMaps κ Λ R D) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (hP : P.Unitary d) (hE : E.Isometric d)
    {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
    {nm : κ → Prop}
    (hE0 : ∀ k : κ, nm k → ∀ p ∈ encodings P E (wordOf (Λ := Λ) (some k)), p.1 ≠ none)
    {Y : Word (Λ ⊕ κ)} (Δ : Decomposition (K := ℂ) (NameCol r R D) (Fin (r.osz (real (gl R D) Y))))
    (hΔ : ∀ b k, Δ.name b = some k → nm k)
    (hc : ∀ b, ∃ c : real (gl R D) (wordOf (Δ.name b)) ⟶ real (gl R D) Y,
      Generated d G c ∧ matOf r c = Δ.col b)
    {g : real (gl R D) Y ⟶ real (gl R D) .empty} (hg : Generated d G g) :
    ∀ b, Δ.name b ≠ (wordNames r h P E hP hE).zero → singleForm r h g * Δ.col b = 0 := by
  intro b hne
  obtain ⟨c, gc, mc⟩ := hc b
  have hzero : c ≫ g = 0 := by
    have iso := encodings_isometry hP hE (wordOf (Λ := Λ) (Δ.name b))
    simp only [IsIsometryList] at iso
    rw [← Category.id_comp (c ≫ g), ← iso, list_sum_comp]
    refine List.sum_eq_zero fun f hf => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have hne' : p.1 ≠ none := by
      obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.mp hne
      have key : ∀ (k' : Option κ) (p : Block R D (real (gl R D) (wordOf (Λ := Λ) k'))),
          p ∈ encodings P E (wordOf k') → k' = some k₀ → p.1 ≠ none := by
        rintro _ p hp rfl; exact hE0 k₀ (hΔ b k₀ hk₀) p hp
      exact key _ p hp hk₀
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hne'
    have hb' : IsEmpty (bs.idx p.1 none) := by rw [hk']; exact hb k'
    rw [Category.assoc, generated_single_block_zero 𝒮 bs P E hP hE hfam hg gc hp hne' hb',
      Limits.comp_zero]
  have M := congrArg (matOf r) hzero
  rw [matOf_comp, matOf_zero, mc] at M
  ext u x
  have := congrFun (congrFun M (emptyCol r h)) x
  simpa [singleForm, Matrix.mul_apply] using this

end SymPlGH.Decision.Even
