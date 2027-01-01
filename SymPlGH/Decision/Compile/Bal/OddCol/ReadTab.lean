module

public import SymPlGH.Decision.Compile.Bal.OddCol.ExtRead
public import SymPlGH.Decision.Compile.Bal.Graded.OuterAct
public import SymPlGH.Decision.Compile.Bal.Graded.BrComplete

/-!
# Reading the grading part at a completion with outer letters

Sections 43 and 44 and Theorem 44.4, completeness direction. At a completion of a skeleton
whose shape with the outer letters of a grading part is read in balanced data (`BalFacts`), the balanced word category
is a model of the completion carrying the letter table of the grading part:

* the action slots of the letters of the shape and of the outer letters have their sizes, so the letter table holds in
  the model (`BalFacts.tab_facts`), and with the unit columns at the basis slots the token forms of the table push what
  the model reads (`BalFacts.model_tab`);
* the slots after the padding of a completion: a slot holding the reading of a map is read by its form
  (`reads_padSlot`), scalar slots hold their scalars (`scalarsAt_pad`), basis slots are the unit columns
  (`basisCols_pad`);
* two forms reading one map give an identity that holds (`idOK_teq`);
* a program of at most `n` operations, fixed before the shape, reads the image of a map under a word functor at every
  shape whose listed generators of the whole category read the listed generators, its scalars in the slots after any
  base (`ProgW`, `ProgRd`), and witnesses a membership read by the same map (`witness_of_progRd`);
* the words of the shape in the balanced data with the outer letters: their letter lists are their flat codes
  (`ol_extΦ`), and the listed generators of a completion read the generators of the skeleton (`genRead_completion`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v u' v'

local notation "ucol" => SymPlGH.Decision.Even.unitCol

/-! ### The letter table at a completion with outer letters -/

section Table

variable {Db : BalData} {S : Shape} {A : ℕ → FM} {g : GPart}

/-- The action slots of the letters of the shape have their sizes. -/
theorem actSizes_of_balFacts (h : BalFacts Db (S.withOuter g.outer) A) : ActSizes S := by
  intro c hc i hi
  have hc' : c ≤ (S.withOuter g.outer).dims.length := by
    rw [Shape.withOuter_dims, List.length_append]; omega
  have h1 := h.actSz c hc' i hi
  rw [Shape.withOuter_actLIdx S g.outer hc, Shape.withOuter_actRIdx S g.outer hc,
    Shape.withOuter_cdim S g.outer hc] at h1
  exact h1

/-- The action slots of the outer letters have their sizes. -/
theorem outerSizes_of_balFacts (h : BalFacts Db (S.withOuter g.outer) A) :
    ∀ m < g.outer.length, OuterSizes S g m := by
  intro m hm i hi
  have hc' : S.dims.length + 1 + m ≤ (S.withOuter g.outer).dims.length := by
    rw [Shape.withOuter_dims, List.length_append, List.length_map]; omega
  have h1 := h.actSz _ hc' i hi
  rw [Shape.withOuter_actLIdx_outer S g.outer hm, Shape.withOuter_actRIdx_outer S g.outer hm,
    Shape.withOuter_cdim_outer S g.outer hm] at h1
  exact h1

namespace BalFacts

variable (h : BalFacts Db (S.withOuter g.outer) A) (hns : S.nsym ≤ S.dims.length)
include h hns

/-- **The balanced word category as a model of a completion**, its outer codes reading the outer letters. -/
def outerModel : Model S A := h.model.ofWithOuter hns

/-- **The letter table of the grading part holds in the balanced word category.** -/
theorem tab_facts : TabFacts (h.outerModel hns) g :=
  tabFacts_of (actSizes_of_balFacts h) (Model.ofWithOuter_outer h.model hns) (outerSizes_of_balFacts h)

/-- **The token forms of the letter table push the readings of the balanced word category** when the basis slots
are the unit columns. -/
theorem model_tab (hb : BasisCols S A g) :
    ModelTab Db.flatCat (S.mat A) S.rows S.cols (ltabOf S g) (nO S g) :=
  modelTab_of_model (h.outerModel hns) (h.tab_facts hns) h.kpos hb

end BalFacts

end Table

/-! ### The slots after the padding of a completion -/

section Pad

/-- **The slot of a map** of the balanced word category: the sizes of its letter lists and its reading. -/
def mapSlot (Db : BalData) {X Y : BalObj Db.A} (φ : X ⟶ Y) : DSlot :=
  (szL Db.dimU (wflatU Y.word), szL Db.dimU (wflatU X.word), none, Db.flatCat.read φ)

/-- The slot of a map between balanced objects is boxed at its listed dimensions. -/
theorem boxed_mapSlot (Db : BalData) {X Y : BalObj Db.A} (φ : X ⟶ Y) :
    Boxed (mapSlot Db φ).1 (mapSlot Db φ).2.1 (mapSlot Db φ).2.2.2 :=
  Db.flatCat.boxed φ

/-- **A scalar slot**: a `1 × 1` matrix. -/
def scalarSlot (c : ℂ) : DSlot := (1, 1, none, single c)

/-- A `1 × 1` matrix of a scalar is boxed to size `1 × 1`. -/
theorem boxed_single (c : ℂ) : Boxed 1 1 (single c) := by
  intro i j hij
  simp only [single]
  split_ifs with h
  · exact absurd ⟨by omega, by omega⟩ hij
  · rfl

/-- The slot of a scalar is boxed at its listed dimensions. -/
theorem boxed_scalarSlot (c : ℂ) : Boxed (scalarSlot c).1 (scalarSlot c).2.1 (scalarSlot c).2.2.2 :=
  boxed_single c

/-- Every basis slot is boxed to its stated size. -/
theorem boxed_basis (k i : ℕ) : Boxed (DSlot.basis k i).1 (DSlot.basis k i).2.1 (DSlot.basis k i).2.2.2 :=
  Shape.boxed_ucol k i

variable (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} (gtl : List DSlot) {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok))
include hN

/-- The padded slot at `N₀ + j` of the extended shape has the row count of the `j`-th slot of the
    tail. -/
theorem padSlot_rows {j : ℕ} (hj : j < gtl.length) :
    (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.rows (N₀ + j) = (gtl.getD j DSlot.empty).1 := by
  rw [List.getD_eq_getElem _ _ hj]
  exact Shape.rows_extend_padSlots s₀ ex gtl hN hj

/-- The padded slot at `N₀ + j` of the extended shape has the column count of the `j`-th slot of
    the tail. -/
theorem padSlot_cols {j : ℕ} (hj : j < gtl.length) :
    (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.cols (N₀ + j) =
      (gtl.getD j DSlot.empty).2.1 := by
  rw [List.getD_eq_getElem _ _ hj]
  exact Shape.cols_extend_padSlots s₀ ex gtl hN hj

/-- The padded slot at `N₀ + j` of the extended shape holds the matrix of the `j`-th slot of the
    tail. -/
theorem padSlot_mat {j : ℕ} (hj : j < gtl.length)
    (hb : Boxed (gtl.getD j DSlot.empty).1 (gtl.getD j DSlot.empty).2.1 (gtl.getD j DSlot.empty).2.2.2) :
    (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.mat
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre gtl)) (N₀ + j) = (gtl.getD j DSlot.empty).2.2.2 := by
  rw [List.getD_eq_getElem _ _ hj] at hb ⊢
  exact Shape.mat_extend_padSlots s₀ ex A₀ gtl hN hj hb

/-- **A slot holding the reading of a map is read by its form.** -/
theorem reads_padSlot {Db : BalData} {X Y : BalObj Db.A} (φ : X ⟶ Y) {j : ℕ} (hj : j < gtl.length)
    (hs : gtl.getD j DSlot.empty = mapSlot Db φ) :
    Reads Db.flatCat ((s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.mat
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre gtl)))
      (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.rows
      (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.cols
      (LTab.tslot (wflatU X.word) (wflatU Y.word) (N₀ + j)) φ := by
  have hb := boxed_mapSlot Db φ
  rw [← hs] at hb
  refine Reads.tslot ?_ ?_ ?_
  · rw [padSlot_rows s₀ gtl hN ex hj, hs]; rfl
  · rw [padSlot_cols s₀ gtl hN ex hj, hs]; rfl
  · rw [padSlot_mat s₀ A₀ gtl hN ex hj hb, hs]; rfl

/-- **Scalar slots after a base hold their scalars.** -/
theorem scalarsAt_pad {cs : List ℂ} {j₀ : ℕ}
    (hs : ∀ i < cs.length, j₀ + i < gtl.length ∧ gtl.getD (j₀ + i) DSlot.empty = scalarSlot (cs.getD i 0)) :
    ScalarsAt (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre gtl)) (N₀ + j₀) cs := by
  intro i hi
  obtain ⟨hj, he⟩ := hs i hi
  have hb := boxed_scalarSlot (cs.getD i 0)
  rw [← he] at hb
  rw [Nat.add_assoc, padSlot_rows s₀ gtl hN ex hj, padSlot_cols s₀ gtl hN ex hj, padSlot_mat s₀ A₀ gtl hN ex hj hb,
    he]
  exact ⟨rfl, rfl, rfl⟩

/-- **Basis slots after the padding are the unit columns.** -/
theorem basisCols_pad {g : GPart}
    (hb : ∀ i < s₀.kdim, ∃ j < gtl.length, g.basis.getD i 0 = N₀ + j ∧ gtl.getD j DSlot.empty = DSlot.basis s₀.kdim i) :
    BasisCols (s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre gtl)) g := by
  intro i hi
  have hi' : i < s₀.kdim := hi
  obtain ⟨j, hj, hidx, he⟩ := hb i hi'
  have hbx := boxed_basis s₀.kdim i
  rw [← he] at hbx
  rw [hidx, padSlot_rows s₀ gtl hN ex hj, padSlot_cols s₀ gtl hN ex hj, padSlot_mat s₀ A₀ gtl hN ex hj hbx, he]
  refine ⟨rfl, rfl, ?_⟩
  funext a b
  simp only [DSlot.basis, SymPlGH.Decision.Even.unitCol, unitColM]
  by_cases hab : a = i ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp [hi']
  · simp only [hab, ite_false]
    split_ifs with h
    · exact absurd ⟨h.1, h.2.2⟩ hab
    · rfl

end Pad

/-! ### Identities and witnesses -/

section Ids

/-- **Two forms reading one map give an identity that holds.** -/
theorem idOK_teq {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {d : MonoidalDagger C} {r : FlatCat d} {S : Shape} {A : ℕ → FM} {tf tg : TM} {X Y : C} {φ ψ : X ⟶ Y}
    (hf : Reads r (S.mat A) S.rows S.cols tf φ) (hg : Reads r (S.mat A) S.rows S.cols tg ψ) (h : φ = ψ) :
    S.IdOK A (teq tf tg) := by
  subst h
  exact ⟨_, _, _, _, mres_of_pushes hf.2.2, mres_of_pushes hg.2.2, rfl⟩

/-- **The identity `x + x = x` of a form reading the zero map holds.** -/
theorem idOK_zeroId {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {d : MonoidalDagger C} {r : FlatCat d} {S : Shape} {A : ℕ → FM} {t : TM} {X Y : C}
    (ht : Reads r (S.mat A) S.rows S.cols t (0 : X ⟶ Y)) : S.IdOK A (zeroId t) := by
  have hp := pushes_add ht.2.2 ht.2.2
  refine ⟨_, _, _, _, mres_of_pushes hp, mres_of_pushes ht.2.2, ?_⟩
  rw [fbox_of_boxed (boxed_fbox _ _ _), map_zero, add_zero]

end Ids

/-! ### Programs from generating expressions in listed generators -/

section Prog

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K'] {dK' : MonoidalDagger K'}
  {W : Λ ⊕ κ → K'} (Φ : WordFunctor d dK' (gl R D) W) (r : FlatCat dK')
  (Gs : List (Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- **The listed generators** as a family of generators. -/
def listedGens : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y) :=
  fun X Y => {f | ∃ i, ∃ hi : i < Gs.length, Gs[i] = ⟨X, Y, f⟩}

/-- **The listed generators of the whole category of a shape read the listed generators** under a word functor: the
generator number `i` of the shape is listed, and its form reads the image of the listed generator number `i`. -/
def GenRead (S : Shape) (A : ℕ → FM) : Prop :=
  ∀ i (hi : i < Gs.length), i < S.catGens.length ∧
    Reads r (S.mat A) S.rows S.cols (LTab.tslot (S.catGens.getD i default).1 (S.catGens.getD i default).2.1
      (S.catGens.getD i default).2.2) (Φ.map Gs[i].2.2)

/-- **The facts of a shape for the programs**: the token forms of a letter table push the readings, the letter lists
of the words are lists of letters of the shape, read by objects of the table, and the listed generators of the whole
category read the listed generators. -/
structure ProgEnv (S : Shape) (A : ℕ → FM) (V : LTab) (N : ℕ) : Prop where
  hV : ModelTab r (S.mat A) S.rows S.cols V N
  good : ∀ X : Word (Λ ⊕ κ), goodL S.dims.length (r.ol (real W X)) = true
  goodOb : ∀ X : Word (Λ ⊕ κ), GoodOb r N (real W X)
  gen : GenRead Φ r Gs S A

/-- **A program reads a map**: from every stack it pushes one form reading the map. -/
def ProgRd (S : Shape) (A : ℕ → FM) (V : LTab) (ops : List GOp) {X Y : K'} (φ : X ⟶ Y) : Prop :=
  ∀ st, ∃ t, ops.foldl (gStep S V) (some st) = some (t :: st) ∧ Reads r (S.mat A) S.rows S.cols t φ

/-- **A program of at most `n` operations, fixed before the shape**: scalars, and for every base a program reading
the image of the map at every shape with the facts for the programs whose slots after the base hold the scalars. -/
def ProgW (n : ℕ) {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) : Prop :=
  ∃ cs : List ℂ, cs.length ≤ n ∧ ∀ base : ℕ, ∃ ops : List GOp, ops.length ≤ n ∧
    ∀ (S : Shape) (A : ℕ → FM) (V : LTab) (N : ℕ), ProgEnv Φ r Gs S A V N → ScalarsAt S A base cs →
      ProgRd r S A V ops (Φ.map f)

variable {Φ r Gs}

/-- The program bound `ProgW` is monotone in its length bound. -/
theorem ProgW.mono {m n : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : ProgW Φ r Gs m f) (hmn : m ≤ n) : ProgW Φ r Gs n f := by
  obtain ⟨cs, hl, h₁⟩ := h
  refine ⟨cs, by omega, fun base => ?_⟩
  obtain ⟨ops, ho, p⟩ := h₁ base
  exact ⟨ops, by omega, p⟩

/-- Scalars placed at `base` as a concatenation give the first part placed at `base`. -/
theorem scalarsAt_left {S : Shape} {A : ℕ → FM} {base : ℕ} {cs₁ cs₂ : List ℂ}
    (h : ScalarsAt S A base (cs₁ ++ cs₂)) : ScalarsAt S A base cs₁ := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getD_append _ _ _ _ hi] at this

/-- Scalars placed at `base` as a concatenation give the second part placed after the first. -/
theorem scalarsAt_right {S : Shape} {A : ℕ → FM} {base : ℕ} {cs₁ cs₂ : List ℂ}
    (h : ScalarsAt S A base (cs₁ ++ cs₂)) : ScalarsAt S A (base + cs₁.length) cs₂ := fun i hi => by
  have := h (cs₁.length + i) (by simp; omega)
  rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at this

/-- **A program reading a map witnesses a membership read by the same map**: the program leaves one form, with the
letter lists of the membership, whose identity with the membership holds. -/
theorem witness_of_progRd {S : Shape} {A : ℕ → FM} {V : LTab} {ops : List GOp} {X Y : K'} {φ : X ⟶ Y}
    (hp : ProgRd r S A V ops φ) {m : List ℕ × List ℕ × List MTok} (hm : Reads r (S.mat A) S.rows S.cols m φ) :
    ∃ t, ops.foldl (gStep S V) (some []) = some [t] ∧ t.1 = m.1 ∧ t.2.1 = m.2.1 ∧ S.IdOK A (t.2.2, m.2.2) := by
  obtain ⟨t, ht, hr⟩ := hp []
  exact ⟨t, ht, hr.1.trans hm.1.symm, hr.2.1.trans hm.2.1.symm, idOK_teq hr hm rfl⟩

end Prog

/-! ### The words of the shape in the balanced data with the outer letters -/

section Ext

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} (hz : 𝟙 z = 0) (O : List (BimCat F))

/-- **The letter list of a word of the shape is its list of flat codes.** -/
theorem ol_extΦ (X : Word (Bool ⊕ κ)) :
    (extData G R D hz O).flatCat.ol (real (balW (extA G R D z O) (bimE G R D z)) X) = gcodes (bimE G R D z) X := by
  show wflatU (real (balW (extA G R D z O) (bimE G R D z)) X).word = _
  rw [word_real_balW, wflatU_wmap_lcode]

/-- The code list of every word in the corner letters is nonempty. -/
theorem gcodes_ne (X : Word (Bool ⊕ κ)) : gcodes (bimE G R D z) X ≠ [] := by
  simp [gcodes, leaves_ne]

/-- The code list of every word is good for every bound at least the number of letters. -/
theorem goodL_gcodes {n : ℕ} (hn : (bimDims G R D z).length ≤ n) (X : Word (Bool ⊕ κ)) :
    goodL n (gcodes (bimE G R D z) X) = true := by
  simp only [goodL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨gcodes_ne X, fun c hc => (gcodes_le_bimDims G R D X c hc).trans hn⟩

/-- Every realized word of the extended data is good. -/
theorem goodOb_extΦ {N : ℕ} (hN : (bimDims G R D z).length ≤ N) (X : Word (Bool ⊕ κ)) :
    GoodOb (extData G R D hz O).flatCat N (real (balW (extA G R D z O) (bimE G R D z)) X) := by
  rw [GoodOb, ol_extΦ hz O]
  exact ⟨gcodes_ne X, fun c hc => (gcodes_le_bimDims G R D X c hc).trans hN⟩

/-- The size of the code list of a word in the extended data is its size in the shape. -/
theorem szL_extData_gcodes {s : Shape} (hdims : s.dims = bimDims G R D z) (hk : s.kdim = F.k)
    (X : Word (Bool ⊕ κ)) :
    szL (extData G R D hz O).dimU (gcodes (bimE G R D z) X) = s.csz (gcodes (bimE G R D z) X) := by
  rw [csz_eq_bimSz G R D hz hdims hk]
  unfold bimSz szL
  congr 1
  refine List.map_congr_left fun c hc => ?_
  exact extBal_dimU hz O (gcodes_le_bimDims G R D X c hc)

variable {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The listed generators of a completion read the generators of the skeleton** in the balanced data with the outer
letters. -/
theorem genRead_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot)
    (ex : List (List MTok × List MTok)) :
    GenRead (extΦ G R D z O) (extData G R D hz O).flatCat Gs (s₀.extend tl ex).fillUniv (s₀.extendA A₀ tl) := by
  intro i hi
  have hlen : s₀.catGens.length = Gs.length := by
    simpa using congrArg List.length hF.cat
  have hi' : i < s₀.catGens.length := by rw [hlen]; exact hi
  have hcodes : ((s₀.catGens.getD i default).1, (s₀.catGens.getD i default).2.1) =
      (gcodes (bimE G R D z) Gs[i].1, gcodes (bimE G R D z) Gs[i].2.1) := by
    have h1 := congrArg (fun l => l[i]?) hF.cat
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq] at h1
    rw [List.getD_eq_getElem _ _ hi']
    exact h1
  obtain ⟨hlt, hr, hc, hm⟩ := hF.catRead i hi
  have hd : (s₀.catGens.getD i ([], [], 0)) = s₀.catGens.getD i default := rfl
  rw [hd] at hlt hr hc hm
  have e1 : (s₀.catGens.getD i default).1 =
      (extData G R D hz O).flatCat.ol (real (balW (extA G R D z O) (bimE G R D z)) Gs[i].1) := by
    rw [ol_extΦ hz O]; exact congrArg Prod.fst hcodes
  have e2 : (s₀.catGens.getD i default).2.1 =
      (extData G R D hz O).flatCat.ol (real (balW (extA G R D z O) (bimE G R D z)) Gs[i].2.1) := by
    rw [ol_extΦ hz O]; exact congrArg Prod.snd hcodes
  refine ⟨hi', ?_⟩
  show Reads _ _ _ _ (LTab.tslot (s₀.catGens.getD i default).1 (s₀.catGens.getD i default).2.1
    (s₀.catGens.getD i default).2.2) _
  rw [e1, e2]
  refine Reads.tslot ?_ ?_ ?_
  · show (s₀.extend tl ex).rows _ = _
    rw [Shape.rows_extend_lt s₀ tl ex hlt, hr, ol_extΦ hz O]
    exact (szL_extData_gcodes hz O hF.dims hF.kdim _).symm
  · show (s₀.extend tl ex).cols _ = _
    rw [Shape.cols_extend_lt s₀ tl ex hlt, hc, ol_extΦ hz O]
    exact (szL_extData_gcodes hz O hF.dims hF.kdim _).symm
  · show (s₀.extend tl ex).mat (s₀.extendA A₀ tl) _ = _
    rw [Shape.mat_extend_lt s₀ tl ex A₀ hlt, hm]
    exact bimRead_eq_extRead O hz Gs[i].2.2

end Ext

/-! ### The identity word functor and the letters of the shape in the balanced data -/

section IdWF

variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  (dK : MonoidalDagger K') {L : Type} (V : L → K')

/-- **The identity word functor** on the words of a letter family. -/
def wfId : WordFunctor dK dK V V where
  map := LinearMap.id
  injective h := h
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  map_tensor _ _ := rfl
  map_associator _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

/-- The identity word functor acts as the identity on maps. -/
@[simp] theorem wfId_map {X Y : Word L} (f : real V X ⟶ real V Y) : (wfId dK V).map f = f := rfl

end IdWF

section ExtLetters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) (O : List (BimCat F))

/-- The remainders of the shape as letters of the balanced data with outer letters. -/
abbrev extR (k : κ) : BalObj (extA G R D z O) := balW (extA G R D z O) (bimE G R D z) (.inr k)

/-- The symmetric letters of the shape as letters of the balanced data with outer letters. -/
abbrev extD (b : Bool) : BalObj (extA G R D z O) := balW (extA G R D z O) (bimE G R D z) (.inl b)

/-- **A word of the shape has one object in the balanced data**, read through its letters or through the shape. -/
theorem real_extGl : ∀ X : Word (Bool ⊕ κ),
    real (gl (extR G R D z O) (extD G R D z O)) X = real (balW (extA G R D z O) (bimE G R D z)) X
  | .empty => rfl
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => by
    show real _ X ⊗ real _ Y = real _ X ⊗ real _ Y
    rw [real_extGl X, real_extGl Y]

/-- A map between realized words of the shape, carried to the letters of the shape in the balanced data. -/
def extCast {X Y : Word (Bool ⊕ κ)}
    (f : real (balW (extA G R D z O) (bimE G R D z)) X ⟶ real (balW (extA G R D z O) (bimE G R D z)) Y) :
    real (gl (extR G R D z O) (extD G R D z O)) X ⟶ real (gl (extR G R D z O) (extD G R D z O)) Y :=
  eqToHom (real_extGl G R D z O X) ≫ f ≫ eqToHom (real_extGl G R D z O Y).symm

/-- **The listed generators carried into the balanced data with outer letters.** -/
def extGens (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) :
    List (Σ X Y : Word (Bool ⊕ κ), real (gl (extR G R D z O) (extD G R D z O)) X ⟶
      real (gl (extR G R D z O) (extD G R D z O)) Y) :=
  Gs.map fun e => ⟨e.1, e.2.1, extCast G R D z O ((extΦ G R D z O).map e.2.2)⟩

/-- Extending the generators keeps their number. -/
theorem length_extGens (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) :
    (extGens G R D z O Gs).length = Gs.length := List.length_map _

variable {G R D z} (hz : 𝟙 z = 0)

/-- A form reading a map reads it carried along equal objects. -/
theorem Reads.cast {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    {d' : MonoidalDagger C'} {r : FlatCat d'} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {t : TM} {X Y X' Y' : C'}
    (hX : X' = X) (hY : Y' = Y) {f : X ⟶ Y} (h : Reads r mat rows cols t f) :
    Reads r mat rows cols t (eqToHom hX ≫ f ≫ eqToHom hY.symm) := by
  subst hX hY
  simpa using h

/-- The letter list of a realized word in the extended data is the code list of the word. -/
theorem ol_extGl (X : Word (Bool ⊕ κ)) :
    (extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O)) X) = gcodes (bimE G R D z) X := by
  rw [real_extGl G R D z O X, ol_extΦ hz O]

/-- Every realized word over the extended letters is good. -/
theorem goodOb_extGl {N : ℕ} (hN : (bimDims G R D z).length ≤ N) (X : Word (Bool ⊕ κ)) :
    GoodOb (extData G R D hz O).flatCat N (real (gl (extR G R D z O) (extD G R D z O)) X) := by
  rw [real_extGl G R D z O X]
  exact goodOb_extΦ hz O hN X

variable {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The listed generators of a completion read the carried generators** under the identity word functor of the
balanced data. -/
theorem genRead_ext (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot)
    (ex : List (List MTok × List MTok)) :
    GenRead (wfId (BalObj.monoidalDagger (extA G R D z O)) (gl (extR G R D z O) (extD G R D z O)))
      (extData G R D hz O).flatCat (extGens G R D z O Gs) (s₀.extend tl ex).fillUniv (s₀.extendA A₀ tl) := by
  intro i hi
  have hi' : i < Gs.length := by rwa [length_extGens] at hi
  obtain ⟨hlt, hrd⟩ := genRead_completion hz O hF tl ex i hi'
  refine ⟨hlt, ?_⟩
  have e : (extGens G R D z O Gs)[i] = ⟨Gs[i].1, Gs[i].2.1, extCast G R D z O ((extΦ G R D z O).map Gs[i].2.2)⟩ :=
    List.getElem_map _
  rw [e, wfId_map]
  exact Reads.cast (real_extGl G R D z O _) (real_extGl G R D z O _) hrd

/-- **The facts for the programs at a completion**, under the identity word functor of the balanced data, given the
letter table facts. -/
theorem progEnv_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (tl : List DSlot)
    (ex : List (List MTok × List MTok)) {V : LTab} {N : ℕ}
    (hV : ModelTab (extData G R D hz O).flatCat ((s₀.extend tl ex).fillUniv.mat (s₀.extendA A₀ tl))
      (s₀.extend tl ex).fillUniv.rows (s₀.extend tl ex).fillUniv.cols V N)
    (hN : (bimDims G R D z).length ≤ N) :
    ProgEnv (wfId (BalObj.monoidalDagger (extA G R D z O)) (gl (extR G R D z O) (extD G R D z O)))
      (extData G R D hz O).flatCat (extGens G R D z O Gs) (s₀.extend tl ex).fillUniv (s₀.extendA A₀ tl) V N where
  hV := hV
  good X := by
    rw [ol_extGl O hz X]
    exact goodL_gcodes (le_of_eq (by rw [show (s₀.extend tl ex).fillUniv.dims = s₀.dims from rfl, hF.dims])) X
  goodOb X := goodOb_extGl O hz hN X
  gen := genRead_ext O hz hF tl ex

end ExtLetters

end SymPlGH.Decision.Compile.Bal.OddCol
