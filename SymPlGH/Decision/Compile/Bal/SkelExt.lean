module

public import SymPlGH.Decision.Compile.Bal.CornerRdCalc
public import SymPlGH.Decision.Compile.Bal.BalShapeData
public import SymPlGH.Decision.Compile.Bal.RowsRd
public import SymPlGH.Decision.Compile.Bal.PosSearch

/-!
# Extensions of a skeleton read in the realization

Theorem 45.2 with Section 43, completeness direction. A branch completes a
skeleton `s₀` with the facts `SkelFacts` by appended slots `tl` and further identities (`Shape.extend`). Every
branch shows that the completed shape has its literal entries, satisfies its further identities and is read in
the realization; this file gives the common steps.

* **Slots.** The slots of an extension are those of the skeleton followed by the appended ones
  (`Shape.rows_extend_tail`, `Shape.mat_extend_tail`). Padding the appended slots with empty slots
  (`padSlots`) puts the later slots at a fixed index `N + j` (`Shape.mats_extend_padSlots`), the same at every
  skeleton, since every skeleton has at most `bnd prm.skel` slots (`SkelFacts.length_mats_le`).
* **Literal entries.** The literal entries of an extension are those of its declared slots and of its appended
  slots (`DSlot.LitsAt`, `Shape.lits_extend`, `SkelFacts.lits_extend`).
* **The realization as a model.** A shape whose letters and action slots are those of the bimodule realization
  (`RealShape`; every extension of a skeleton, `SkelFacts.real_shape`) passes the action checks
  (`RealShape.actionChecks`, so the model read from its action slots, `Shape.slotModel`, is available) and has
  the balanced word category of the realization as a full model (`RealShape.model`), in which the image of a
  map of the realized category reads as its bimodule reading (`RealShape.read_map`) between the code lists of
  its words (`RealShape.ol_real`).
* **Readings.** Token lists read sums, negatives and balanced tensor products of the maps they read
  (`RowsRd.rd_add`, `RowsRd.rd_sumTerms`, `RowsRd.rd_neg`, `RowsRd.rd_tensor`); a slot holding the reading of a
  realized map reads its image (`RealShape.rd_slot`), in particular the slots of the generators of the whole
  category (`SkelFacts.rd_cat`) and appended slots (`RealShape.rd_tail`); a token list reading the image of a
  realized map reads it in the realization (`RealShape.tokRd_of_rd`, `RealShape.rd_of_tokRd`).
* **Identities.** An identity whose two sides read the same map holds (`RowsRd.holds_of_rd`,
  `RowsTok.holds_of_ev`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Bounded RowsTok

universe u v

/-! ### Values and identities -/

namespace RowsTok

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- If `a` evaluates to a matrix, `a` followed by a negation token evaluates to its boxed negative. -/
theorem ev_neg {a : List MTok} {r c : ℕ} {A : FM} (ha : Ev mat rows cols a (r, c, A)) (x y : ℕ) :
    Ev mat rows cols (a ++ [(6, x, y)]) (r, c, fbox r c (-A)) := by
  intro st
  rw [List.foldl_append, ha]
  simp [mstep, fOps]

end RowsTok

namespace RowsRd

variable {s : Shape} {A : ℕ → FM} {M : Model s A}

/-- **The balanced tensor product of two readings reads the tensor product of the maps**: the Kronecker product
cut down by the flat projection of the target codes (the tokens `Cols.starTok`). -/
theorem rd_tensor (hk : 0 < s.kdim) {X Y X' Y' : M.C} {f : X ⟶ Y} {g : X' ⟶ Y'} {Tf Tg : List MTok}
    (hf : RdEv M Tf f) (hg : RdEv M Tg g) (hne : M.r.ol Y ++ M.r.ol Y' ≠ [])
    (hok : ActOK (s := s) (M.r.ol Y ++ M.r.ol Y')) :
    RdEv M (tFP s (M.r.ol Y ++ M.r.ol Y') ++ (Tf ++ Tg ++ [(3, 0, 0)]) ++ [(2, 0, 0)]) (f ⊗ₘ g) := by
  have E := ev_mul (tFP_ev M hk _ hne hok)
    (ev_sizes (ev_kron hf hg 0 0) (szL_append _ _).symm
      (by simp only [FlatCat.osz]; exact (szL_append _ _).symm)) 0 0
  refine ev_congr E ?_
  simp only [FlatCat.osz, M.r.ol_tensor]
  rw [M.r.read_tensor]
  rfl

end RowsRd

/-! ### The slots of an extension -/

namespace Shape

variable (s : Shape) (tl : List DSlot) (extra : List (List MTok × List MTok))

/-- Extending a shape by slots appends them to the matrices. -/
theorem length_mats_extend : (s.extend tl extra).mats.length = s.mats.length + tl.length := by
  simp

/-- The appended slot `j` gives the rows of matrix `mats.length + j`. -/
theorem rows_extend_tail {j : ℕ} (hj : j < tl.length) :
    (s.extend tl extra).rows (s.mats.length + j) = tl[j].1 := by
  rw [rows, mats_extend_tail s tl extra hj]; rfl

/-- The appended slot `j` gives the columns of matrix `mats.length + j`. -/
theorem cols_extend_tail {j : ℕ} (hj : j < tl.length) :
    (s.extend tl extra).cols (s.mats.length + j) = tl[j].2.1 := by
  rw [cols, mats_extend_tail s tl extra hj]; rfl

/-- The appended slot `j` gives the literal of matrix `mats.length + j`. -/
theorem litOf_extend_tail {j : ℕ} (hj : j < tl.length) :
    (s.extend tl extra).litOf (s.mats.length + j) = tl[j].2.2.1 := by
  rw [litOf, mats_extend_tail s tl extra hj]; rfl

/-- Past the appended slots there is no literal. -/
theorem litOf_extend_ge {k : ℕ} (hk : s.mats.length + tl.length ≤ k) : (s.extend tl extra).litOf k = none := by
  rw [litOf, List.getD_eq_default _ _ (by rw [length_mats_extend]; exact hk)]

end Shape

/-! ### Literal entries -/

/-- **The literal entries of a slot hold at the environment of `L`**: where the slot has literal entries, its
matrix has their values. -/
def DSlot.LitsAt (L : List ℝ) (h : DSlot) : Prop :=
  ∀ lit, h.2.2.1 = some lit → ∀ i < h.1, ∀ j < h.2.1,
    NumC.Good (envOf L) (Shape.lnum lit i j) ∧ h.2.2.2 i j = NumC.val (envOf L) (Shape.lnum lit i j)

/-- **The literal entries of an extension** are those of its declared slots, listed first, and of its appended
slots. -/
theorem Shape.lits_extend {s : Shape} {A : ℕ → FM} {hs : List DSlot}
    (head : ∀ n (hn : n < hs.length), s.mats.getD n (0, 0, none) = hs[n].entry ∧ A n = hs[n].2.2.2)
    (lits : ∀ k, hs.length ≤ k → s.litOf k = none) {L : List ℝ} (hhs : ∀ h ∈ hs, h.LitsAt L)
    {tl : List DSlot} (htl : ∀ h ∈ tl, h.LitsAt L) (extra : List (List MTok × List MTok)) :
    (s.extend tl extra).fillUniv.Lits L (s.extendA A tl) := by
  intro k lit hk i hi j hj
  change (s.extend tl extra).litOf k = some lit at hk
  change i < (s.extend tl extra).rows k at hi
  change j < (s.extend tl extra).cols k at hj
  by_cases hks : k < s.mats.length
  · rw [Shape.litOf_extend_lt s tl extra hks] at hk
    rw [Shape.rows_extend_lt s tl extra hks] at hi
    rw [Shape.cols_extend_lt s tl extra hks] at hj
    rw [Shape.extendA_lt s tl A hks]
    by_cases hkh : k < hs.length
    · obtain ⟨he, hA⟩ := head k hkh
      have hl : hs[k].2.2.1 = some lit := by
        rw [Shape.litOf, he] at hk; exact hk
      have hr : s.rows k = hs[k].1 := by rw [Shape.rows, he]; rfl
      have hc : s.cols k = hs[k].2.1 := by rw [Shape.cols, he]; rfl
      rw [hA]
      exact hhs _ (List.getElem_mem hkh) lit hl i (hr ▸ hi) j (hc ▸ hj)
    · rw [lits k (by omega)] at hk; cases hk
  · by_cases hkt : k < s.mats.length + tl.length
    · obtain ⟨m, rfl⟩ : ∃ m, k = s.mats.length + m := ⟨k - s.mats.length, by omega⟩
      have hm : m < tl.length := by omega
      rw [Shape.litOf_extend_tail s tl extra hm] at hk
      rw [Shape.rows_extend_tail s tl extra hm] at hi
      rw [Shape.cols_extend_tail s tl extra hm] at hj
      rw [Shape.extendA_tail s tl A hm]
      exact htl _ (List.getElem_mem hm) lit hk i hi j hj
    · rw [Shape.litOf_extend_ge s tl extra (by omega)] at hk; cases hk

/-! ### Padding -/

/-- The empty slot. -/
def DSlot.empty : DSlot := (0, 0, none, 0)

/-- The empty slot is boxed at its listed dimensions. -/
theorem DSlot.boxed_empty : Boxed DSlot.empty.1 DSlot.empty.2.1 DSlot.empty.2.2.2 := fun _ _ _ => rfl

/-- The empty slot has literal entries. -/
theorem DSlot.litsAt_empty (L : List ℝ) : DSlot.empty.LitsAt L := fun _ h => by cases h

/-- **The slots `pre`, empty slots up to the index `N` of an extension of a shape with `n` slots, then the slots
`post`**: when `n + |pre| ≤ N`, the slot `post[j]` is the slot `N + j` of the extension. -/
def padSlots (n N : ℕ) (pre post : List DSlot) : List DSlot :=
  pre ++ List.replicate (N - n - pre.length) DSlot.empty ++ post

/-- Padding `pre` with empty slots up to `N - n` gives a list of length `N - n`. -/
theorem length_pre_padSlots {n N : ℕ} {pre : List DSlot} (h : n + pre.length ≤ N) :
    (pre ++ List.replicate (N - n - pre.length) DSlot.empty).length = N - n := by
  simp only [List.length_append, List.length_replicate]; omega

/-- The padded slot list has the tail at offset `N - n`. -/
theorem getElem?_padSlots_post {n N : ℕ} {pre : List DSlot} (post : List DSlot) (h : n + pre.length ≤ N)
    (j : ℕ) : (padSlots n N pre post)[N - n + j]? = post[j]? := by
  rw [padSlots, List.getElem?_append_right (by rw [length_pre_padSlots h]; omega), length_pre_padSlots h,
    Nat.add_sub_cancel_left]

namespace Shape

variable (s : Shape) (extra : List (List MTok × List MTok))

/-- **The slot `N + j` of a padded extension** is the post slot `j`. -/
theorem mats_extend_padSlots {N : ℕ} {pre : List DSlot} (post : List DSlot) (h : s.mats.length + pre.length ≤ N)
    {j : ℕ} (hj : j < post.length) :
    (s.extend (padSlots s.mats.length N pre post) extra).mats.getD (N + j) (0, 0, none) = post[j].entry := by
  rw [mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_map,
    show N + j - s.mats.length = N - s.mats.length + j by omega, getElem?_padSlots_post post h,
    List.getElem?_eq_getElem hj]
  rfl

/-- The matrix at `N + j` of the padded extension is that of tail slot `j`. -/
theorem extendA_padSlots (A : ℕ → FM) {N : ℕ} {pre : List DSlot} (post : List DSlot)
    (h : s.mats.length + pre.length ≤ N) {j : ℕ} (hj : j < post.length) :
    s.extendA A (padSlots s.mats.length N pre post) (N + j) = post[j].2.2.2 := by
  simp only [extendA, show ¬ N + j < s.mats.length by omega, ite_false, List.getD_eq_getElem?_getD,
    show N + j - s.mats.length = N - s.mats.length + j by omega, getElem?_padSlots_post post h,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- After padding, the slot at position `N + j` of the extended shape has the row count of the
    `j`-th post slot. -/
theorem rows_extend_padSlots {N : ℕ} {pre : List DSlot} (post : List DSlot) (h : s.mats.length + pre.length ≤ N)
    {j : ℕ} (hj : j < post.length) :
    (s.extend (padSlots s.mats.length N pre post) extra).rows (N + j) = post[j].1 := by
  rw [rows, mats_extend_padSlots s extra post h hj]; rfl

/-- After padding, the slot at position `N + j` of the extended shape has the column count of the
    `j`-th post slot. -/
theorem cols_extend_padSlots {N : ℕ} {pre : List DSlot} (post : List DSlot) (h : s.mats.length + pre.length ≤ N)
    {j : ℕ} (hj : j < post.length) :
    (s.extend (padSlots s.mats.length N pre post) extra).cols (N + j) = post[j].2.1 := by
  rw [cols, mats_extend_padSlots s extra post h hj]; rfl

/-- After padding, the slot at position `N + j` of the extended shape holds the matrix of the
    `j`-th post slot. -/
theorem mat_extend_padSlots (A : ℕ → FM) {N : ℕ} {pre : List DSlot} (post : List DSlot)
    (h : s.mats.length + pre.length ≤ N) {j : ℕ} (hj : j < post.length)
    (hb : Boxed post[j].1 post[j].2.1 post[j].2.2.2) :
    (s.extend (padSlots s.mats.length N pre post) extra).mat (s.extendA A (padSlots s.mats.length N pre post))
      (N + j) = post[j].2.2.2 := by
  rw [mat, rows_extend_padSlots s extra post h hj, cols_extend_padSlots s extra post h hj,
    extendA_padSlots s A post h hj, fbox_of_boxed hb]

end Shape

/-! ### The realization as a model -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The flat codes of a realized word are codes of letters.** -/
theorem gcodes_le_bimDims (X : Word (Bool ⊕ κ)) : ∀ c ∈ gcodes (bimE G R D z) X, c ≤ (bimDims G R D z).length := by
  intro c hc
  simp only [gcodes, List.mem_map] at hc
  obtain ⟨o, -, rfl⟩ := hc
  rcases o with _ | l
  · exact Nat.zero_le _
  · rcases l with b | l
    · have := Bool.toNat_lt b
      simp only [Option.elim, lcode, bimDims, List.length_map, List.length_range]
      omega
    · have := (bimE G R D z l).isLt
      simp only [Option.elim, lcode]
      omega

/-- **A shape read in a bimodule realization** at the matrices `A`: its letter sizes and the dimension of its
reference are those of the realization, and its action slots hold the flat actions of the basis of the reference
on the reference and on the letters. -/
structure RealShape (S : Shape) (A : ℕ → FM) : Prop where
  dims : S.dims = bimDims G R D z
  kdim : S.kdim = F.k
  actL : ∀ c ≤ S.dims.length, ∀ i < F.k, S.mat A (S.actLIdx c i) = (bimBal G R D hz).fL [c] i
  actR : ∀ c ≤ S.dims.length, ∀ i < F.k, S.mat A (S.actRIdx c i) = (bimBal G R D hz).fR [c] i

namespace RealShape

variable {G R D hz} {S : Shape} {A : ℕ → FM} (h : RealShape G R D hz S A)
include h

/-- The letter dimensions of the shape are those of the balanced bimodule data. -/
theorem cdim_eq (c : ℕ) : S.cdim c = (bimBal G R D hz).dimU c := by
  rcases c with _ | g
  · simp [Shape.cdim, h.kdim, BalData.dimU, bimBal, balData]
  · simp [Shape.cdim, Shape.dim, h.dims, BalData.dimU, bimBal, balData]

/-- The size of a code list in the shape is its size in the balanced bimodule data. -/
theorem csz_eq (l : List ℕ) : S.csz l = bimSz G R D hz l := csz_eq_bimSz G R D hz h.dims h.kdim l

/-- The listed letter dimensions of the balanced bimodule data are those of the shape. -/
theorem dim_eq (g : ℕ) : (bimBal G R D hz).dim g = S.dim g := by
  show (bimDims G R D z).getD g 0 = S.dims.getD g 0
  rw [h.dims]

/-- The left action of the balanced bimodule data on letter `c` is the boxed matrix of its left
    action slot. -/
theorem fL_eq (c : ℕ) {i : ℕ} (hi : i < S.kdim) :
    (bimBal G R D hz).fL [c] i = fbox (S.cdim c) (S.cdim c) (S.mat A (S.actLIdx c i)) := by
  have hb := boxed_fL (bimDims G R D z) (bimA G R D z) (bim_hcard G hz) c i
  rw [h.cdim_eq]
  by_cases hc : c ≤ S.dims.length
  · rw [h.actL c hc i (by rw [← h.kdim]; exact hi), fbox_of_boxed hb]
  · have h0 : (bimBal G R D hz).dimU c = 0 :=
      dimU_of_le (bimDims G R D z) (bimA G R D z) (bim_hcard G hz) (by rw [h.dims] at hc; omega)
    rw [h0] at hb ⊢
    exact fbox_zero_of_boxed hb _

/-- The right action of the balanced bimodule data on letter `c` is the boxed matrix of its right
    action slot. -/
theorem fR_eq (c : ℕ) {i : ℕ} (hi : i < S.kdim) :
    (bimBal G R D hz).fR [c] i = fbox (S.cdim c) (S.cdim c) (S.mat A (S.actRIdx c i)) := by
  have hb := boxed_fR (bimDims G R D z) (bimA G R D z) (bim_hcard G hz) c i
  rw [h.cdim_eq]
  by_cases hc : c ≤ S.dims.length
  · rw [h.actR c hc i (by rw [← h.kdim]; exact hi), fbox_of_boxed hb]
  · have h0 : (bimBal G R D hz).dimU c = 0 :=
      dimU_of_le (bimDims G R D z) (bimA G R D z) (bim_hcard G hz) (by rw [h.dims] at hc; omega)
    rw [h0] at hb ⊢
    exact fbox_zero_of_boxed hb _

/-- **The balanced word category of the realization as a model of the shape.** -/
def model : Model S A :=
  (bimBal G R D hz).model h.kdim.symm h.dim_eq (fun c _ hi => h.fL_eq c hi) (fun c _ hi => h.fR_eq c hi)

/-- **The model is full**: the sizes and the actions of every code are those of the shape. -/
theorem model_full : h.model.Full :=
  (bimBal G R D hz).model_full h.kdim.symm h.dim_eq (fun c _ hi => h.fL_eq c hi) (fun c _ hi => h.fR_eq c hi)

/-- **The shape passes the action checks**, so the model read from its action slots (`Shape.slotModel`) is
available too. -/
theorem actionChecks : S.ActionChecks A :=
  Shape.actionChecks_of_balData (bimBal G R D hz) h.kdim.symm h.dim_eq (fun c _ hi => h.fL_eq c hi)
    (fun c _ hi => h.fR_eq c hi)

/-- **The image of a realized map reads as its bimodule reading.** -/
theorem read_map {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    h.model.r.read ((bimΦ G R D z).map f) = bimRead G hz f := rfl

/-- **The letter list of a realized word is its list of flat codes.** -/
theorem ol_real (X : Word (Bool ⊕ κ)) :
    h.model.r.ol (real (balW (bimA G R D z) (bimE G R D z)) X) = gcodes (bimE G R D z) X :=
  ol_bim G R D hz X

/-- The size of a realized word in the balanced model is the size of its code list in the shape. -/
theorem osz_real (X : Word (Bool ⊕ κ)) :
    h.model.r.osz (real (balW (bimA G R D z) (bimE G R D z)) X) = S.csz (gcodes (bimE G R D z) X) :=
  (sz_bim G R D hz X).trans (h.csz_eq _).symm

/-- **The flat codes of a realized word have actions of their sizes** when the letters do. -/
theorem actOK (hA : ∀ c ≤ S.dims.length, RowsEnc.ActSz S c) (X : Word (Bool ⊕ κ)) :
    RowsRd.ActOK (s := S) (gcodes (bimE G R D z) X) := fun c hc => by
  have hle : c ≤ S.dims.length := by rw [h.dims]; exact gcodes_le_bimDims G R D X c hc
  exact ⟨hA c hle, le_trans hle (le_max_left _ _)⟩

/-- **A slot holding the reading of a realized map reads its image.** -/
theorem rd_slot {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) {k : ℕ}
    (hr : S.rows k = S.csz (gcodes (bimE G R D z) Y)) (hc : S.cols k = S.csz (gcodes (bimE G R D z) X))
    (hm : S.mat A k = bimRead G hz f) : RowsRd.RdEv h.model [(0, k, 0)] ((bimΦ G R D z).map f) :=
  RowsRd.rd_slot (hr.trans (h.osz_real Y).symm) (hc.trans (h.osz_real X).symm) ((h.read_map f).trans hm.symm)

end RealShape

/-! ### Every extension of a skeleton is read in the realization -/

namespace SkelFacts

variable {G R D hz} {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀)
include hF

/-- **Every extension of the skeleton is read in the realization.** -/
theorem real_shape (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    RealShape G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) where
  dims := hF.dims
  kdim := hF.kdim
  actL c hc i hi := (Shape.mat_extend_lt s₀ tl extra A₀ (hF.actL c hc i hi).1).trans (hF.actL c hc i hi).2
  actR c hc i hi := (Shape.mat_extend_lt s₀ tl extra A₀ (hF.actR c hc i hi).1).trans (hF.actR c hc i hi).2

/-- The actions of every letter of an extension have the sizes of the letter. -/
theorem actSz_extend (tl : List DSlot) (extra : List (List MTok × List MTok)) {c : ℕ}
    (hc : c ≤ s₀.dims.length) : RowsEnc.ActSz (s₀.extend tl extra).fillUniv c := by
  intro i hi
  have hi' : i < F.k := by rw [← hF.kdim]; exact hi
  obtain ⟨hL, -⟩ := hF.actL c hc i hi'
  obtain ⟨hR, -⟩ := hF.actR c hc i hi'
  obtain ⟨h1, h2, h3, h4⟩ := hF.actSz c hc i hi
  exact ⟨(Shape.rows_extend_lt s₀ tl extra hL).trans h1, (Shape.cols_extend_lt s₀ tl extra hL).trans h2,
    (Shape.rows_extend_lt s₀ tl extra hR).trans h3, (Shape.cols_extend_lt s₀ tl extra hR).trans h4⟩

/-- The flat codes of a realized word have actions of their sizes in every extension. -/
theorem actOK (tl : List DSlot) (extra : List (List MTok × List MTok)) (X : Word (Bool ⊕ κ)) :
    RowsRd.ActOK (s := (s₀.extend tl extra).fillUniv) (gcodes (bimE G R D z) X) :=
  (hF.real_shape tl extra).actOK (fun _ hc => hF.actSz_extend tl extra hc) X

/-- **The literal entries of an extension** are those of the declared slots and of the appended slots. -/
theorem lits_extend {L : List ℝ} (hhs : ∀ h ∈ hs, h.LitsAt L) {tl : List DSlot} (htl : ∀ h ∈ tl, h.LitsAt L)
    (extra : List (List MTok × List MTok)) : (s₀.extend tl extra).fillUniv.Lits L (s₀.extendA A₀ tl) :=
  Shape.lits_extend hF.head hF.lits hhs htl extra

end SkelFacts

end Corner

end SymPlGH.Decision.Compile.Bal
