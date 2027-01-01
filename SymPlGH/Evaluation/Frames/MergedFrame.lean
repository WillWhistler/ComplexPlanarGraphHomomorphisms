module

public import SymPlGH.Evaluation.Frames.ResolvedFrame
public import SymPlGH.Evaluation.Frames.MergeLaws
public import SymPlGH.Evaluation.Frames.BlockBraid
public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Evaluation.Odd.Chains.KronCol

/-!
# Merged frames: the full frame, its regular part, and the merges of the code lines into its slots

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; its regular part is `K = OA`; the pattern projections are in the span; slot products,
units, adjoints and permutations on the full frame are actual; the multiplication by a pattern indicator is a
central orthogonal projection even in the original algebra; opened points: on `F(D_s)` the merges
`β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of `K`, turning every code crossing into
exchange of copies, and moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through
`Y` and merging it into that same slot there) and Lemma 13.27 (the slot permutations act by `α_g`,
`α_g γ_i = γ_(g_s(i))`, and in code coordinates `d_i(β_j^* ⊗ I_E)` multiplies by `[u_s(j) = v_s(i)]`, so on
`K` it is `Σ_(g : g_s(i) = j) π_g^* π_g`).

A **merged frame** (`MergedFrame σ slots k`) is the data the member frame of a record datum reads from a frame of
codes:

* the full frame on coordinates `T` with its slotwise product and unit, the coordinates `ι` of the regular part `K`,
  central for the product on either factor, and the resolved frame `Fr` (the product, unit and slot action of `K`)
  as the compressions of the full product, unit and slot exchanges;
* the slots `Q`, numbered by the sorts (`slotEquiv`), and the code lines `P` with their sorts, the structure
  constants of the codes on the lines (product, unit, adjoint) and the crossing of two lines;
* the images `γ_j(e_c)` of the line coordinates at the slots, in `K` (`image`) and in the full frame (`slotState`);
  the merges `z c j` (right multiplications by the images, `mergeRight`) are line merges with the laws of the codes
  (`FrobLaws`), vanish between sorts, are braided by the crossings of the lines (which keep the sorts of the lines),
  and are moved by the slot action;
* the star of the codes on the lines is the transposed cup (`adj_cup`, Lemma 13.19: `a^* = (I ⊗ a^*)(m^* η)`);
* the passage of a line through the frame (`linePass`) carrying the merged images (`image_pass`).

Rule 3 of Lemma 13.27 (the code cup between a right merge into the slot `j` of a first frame and a left merge into the
slot `i` of a second frame is the sum of the projections `π_gᴴ π_g` over the slot permutations moving `i` to `j`)
follows from these laws: `MergedFrame.pairTest` (`Frames.MergedFramePairTest`).

The derived data are named definitions: the merges `mergeRight`, `mergeLeft`, the action on the places `placeMove`,
the cup of the codes `codeCup`, the compressed frame vectors `frameColOf` and the states `frameStateCol`.
`MergedFrame.Letters` adds the passages of the frame through the letters of a record datum, and
`MergedFrame.ReadAt` joins the merges at a read sort to the points of `SortPoints`. Nothing asks the codes or `K` to
be commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

section Derived

variable {k : ℕ} {P Q T : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype T] [DecidableEq T]

/-- **The merge of a line into a slot from the right** (Lemma 13.19, `β_j = m(I ⊗ γ_j)`): the right multiplication by
the image `γ j c` of the line coordinate `c` at the slot `j`. -/
def mergeRight (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (γ : P → Q → Matrix (Fin k) Unit ℂ) (c : P) (j : Q) :
    Matrix (Fin k) (Fin k) ℂ :=
  m * insertRightUnit (γ c j)

/-- **The merge of a line into a slot from the left**: the left multiplication by the image of the line coordinate. -/
def mergeLeft (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (γ : P → Q → Matrix (Fin k) Unit ℂ) (c : P) (j : Q) :
    Matrix (Fin k) (Fin k) ℂ :=
  m * insertLeftUnit (γ c j)

/-- **The cup of the codes on the lines** (`m^* η`, Lemma 13.19): `Σ_x conj(m_(x,(c,c'))) η_x`; for COPY codes
`[c = c']`. -/
def codeCup (lineMul : Matrix P (P × P) ℂ) (lineUnit : P → ℂ) (c c' : P) : ℂ :=
  ∑ x, star (lineMul x (c, c')) * lineUnit x

/-- **The compressed frame vector** `ιᴴ e_t` of a coordinate of the full frame. -/
def frameColOf (ι : Matrix T (Fin k) ℂ) (t : T) : Matrix (Fin k) Unit ℂ :=
  Matrix.of fun r _ => star (ι t r)

/-- A state of the full frame as a column. -/
def frameStateCol (f : T → ℂ) : Matrix T Unit ℂ :=
  Matrix.of fun t _ => f t

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ}

/-- **The slot permutations act on the places** (Lemma 13.27): the place numbered `(s, i)` goes to the place numbered
`(s, g_s(i))`. -/
def placeMove (e : Q ≃ Σ s, Fin (slots s)) : SlotPerm slots →* Equiv.Perm Q where
  toFun g := e.trans ((Equiv.sigmaCongrRight g).trans e.symm)
  map_one' := by ext j; simp
  map_mul' g h := by ext j; simp [Equiv.Perm.mul_apply]

/-- **The passage of a block of lines through the frame** (Lemma 13.19), the last line first: the lines `x` left of the
frame coordinate `t` carry `x'` right of `t'`. -/
def lineCable (linePass : P → T → P → T → ℂ) : (p : ℕ) → (Fin p → P) → T → (Fin p → P) → T → ℂ
  | 0, _, t', _, t => if t' = t then 1 else 0
  | p + 1, x', t', x, t => ∑ t'', linePass (x' (Fin.last p)) t'' (x (Fin.last p)) t *
      lineCable linePass p (Fin.init x') t' (Fin.init x) t''

end Derived

/-- **A merged frame** (Lemmas 13.19 and 13.27): the full frame on `T` with its product and unit, the coordinates `ι` of
its regular part (central for the product), the resolved frame `Fr` of the regular part as the compression, the slot
exchanges, the places `Q` numbered by the sorts, the code lines `P` with the structure constants of their codes and
their crossing, the images of the line coordinates at the slots in `K` and in the full frame, with the laws of the
merges and the star of the codes as the transposed cup, and the passage of a line through the frame. -/
structure MergedFrame (σ : Type) [Fintype σ] [DecidableEq σ] (slots : σ → ℕ) (k : ℕ) where
  /-- The coordinates of the full frame. -/
  T : Type
  [fintypeT : Fintype T]
  [decEqT : DecidableEq T]
  /-- The slotwise product of the full frame. -/
  frameMul : Matrix T (T × T) ℂ
  /-- The unit of the full frame. -/
  frameUnit : T → ℂ
  /-- The coordinates of the regular part. -/
  ι : Matrix T (Fin k) ℂ
  iso : ιᴴ * ι = 1
  /-- The regular projection is central for the product, on the left factor (Lemma 13.19). -/
  regular_left : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul
  /-- The regular projection is central for the product, on the right factor. -/
  regular_right : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul
  /-- The resolved frame of the regular part. -/
  Fr : ResolvedFrame (SlotPerm slots) k
  mul_eq : Fr.mul = ιᴴ * frameMul * (ι ⊗ₖ ι)
  unit_eq : Fr.unit = ιᴴ *ᵥ frameUnit
  /-- The slot exchanges of the full frame Lemma 13.27. -/
  slotExch : SlotPerm slots → Matrix T T ℂ
  exch_regular : ∀ g, slotExch g * (ι * ιᴴ) = ι * ιᴴ * slotExch g
  α_eq : ∀ g, Fr.α g = ιᴴ * slotExch g * ι
  /-- The places of the frame. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The numbering of the places by the sorts. -/
  slotEquiv : Q ≃ Σ s, Fin (slots s)
  /-- The coordinates of the code lines. -/
  P : Type
  [fintypeP : Fintype P]
  [decEqP : DecidableEq P]
  /-- The sort of a line coordinate. -/
  sortP : P → σ
  /-- The products of the codes on the lines. -/
  lineMul : Matrix P (P × P) ℂ
  /-- The units of the codes on the lines. -/
  lineUnit : P → ℂ
  /-- The adjoint structure of the codes on the lines. -/
  lineAdj : Matrix P P ℂ
  /-- The crossing of two lines. -/
  lineCross : Matrix (P × P) (P × P) ℂ
  /-- The image `γ_j(e_c)` of a line coordinate at a place, in the regular part. -/
  image : P → Q → Matrix (Fin k) Unit ℂ
  /-- The image of a line coordinate at a place, in the full frame. -/
  slotState : P → Q → T → ℂ
  image_eq : ∀ c j, image c j = ιᴴ * frameStateCol (slotState c j)
  /-- The images vanish at the places of another sort. -/
  zero : ∀ c j, sortP c ≠ (slotEquiv j).1 → slotState c j = 0
  /-- The merges into two places are orthogonal (the law of line merges). -/
  merges_orth : ∀ j j', ∑ c, mergeRight Fr.mul image c j * (mergeRight Fr.mul image c j')ᴴ =
    if j = j' then 1 else 0
  /-- The merges carry the laws of the codes Lemma 13.19. -/
  frobLaws : (LineMerges.mk (mergeRight Fr.mul image) merges_orth).FrobLaws lineMul lineUnit lineAdj
  /-- **The star of the codes on the lines is the transposed cup** (Lemma 13.19: `a^* = (I ⊗ a^*)(m^* η)`):
  `κ(c, c') = cup(c', c)`. -/
  adj_cup : ∀ c c', lineAdj c c' = codeCup lineMul lineUnit c' c
  /-- The merges turn the crossing of two lines into the exchange of the copies Lemma 13.19. -/
  braided : (LineMerges.mk (mergeRight Fr.mul image) merges_orth).Braided lineCross
  /-- The crossing keeps the sorts of the lines: the coordinate passing to the other line keeps its sort. -/
  cross_sort : ∀ a b a' b', lineCross (b', a') (a, b) ≠ 0 → sortP b' = sortP b ∧ sortP a' = sortP a
  /-- The slot action moves the images (Lemma 13.27: `α_g γ_j = γ_(g j)`). -/
  image_move : ∀ g c j, Fr.α g * image c j = image c (placeMove slotEquiv g j)
  /-- The passage of a line through the frame. -/
  linePass : P → T → P → T → ℂ
  /-- **A merged line passes the frame** (Lemma 13.19):
  `m(γ_j(c) ⊗ ι_t) = Σ linePass c' t' c t · m(ι_(t') ⊗ γ_j(c'))`. -/
  image_pass : ∀ c j t, Fr.mul * columnTensor (image c j) (frameColOf ι t) =
    ∑ c', ∑ t', linePass c' t' c t • (Fr.mul * columnTensor (frameColOf ι t') (image c' j))

attribute [instance] MergedFrame.fintypeT MergedFrame.decEqT MergedFrame.fintypeQ MergedFrame.decEqQ
  MergedFrame.fintypeP MergedFrame.decEqP

namespace MergedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- The sort of a place. -/
def sortQ (j : MF.Q) : σ := (MF.slotEquiv j).1

/-- The place numbered `(s, i)`. -/
def place (s : σ) (i : Fin (slots s)) : MF.Q := MF.slotEquiv.symm ⟨s, i⟩

/-- **The slot permutations act on the places.** -/
def move : SlotPerm slots →* Equiv.Perm MF.Q := placeMove MF.slotEquiv

/-- **The merge of a line into a place** (from the right). -/
def z (c : MF.P) (j : MF.Q) : Matrix (Fin k) (Fin k) ℂ := mergeRight MF.Fr.mul MF.image c j

/-- **The merge of a line into a place from the left.** -/
def slotLeft (c : MF.P) (j : MF.Q) : Matrix (Fin k) (Fin k) ℂ := mergeLeft MF.Fr.mul MF.image c j

/-- **The merges as line merges** (Lemma 13.19). -/
def merges : LineMerges k MF.P MF.Q := ⟨mergeRight MF.Fr.mul MF.image, MF.merges_orth⟩

/-- The compressed frame vector `ιᴴ e_t`. -/
def frameCol (t : MF.T) : Matrix (Fin k) Unit ℂ := frameColOf MF.ι t

/-- The cup of the codes on the lines. -/
def cup (c c' : MF.P) : ℂ := codeCup MF.lineMul MF.lineUnit c c'

/-- The passage of a block of lines through the frame, the last line first. -/
def cablePass : (p : ℕ) → (Fin p → MF.P) → MF.T → (Fin p → MF.P) → MF.T → ℂ := lineCable MF.linePass

/-- **The projection of the resolution at a slot permutation**: `π_gᴴ π_g`. -/
def resProj (g : SlotPerm slots) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  (framePi MF.Fr.mul MF.Fr.α g)ᴴ * framePi MF.Fr.mul MF.Fr.α g

/-- The merge entries of a merged frame are its maps `z`. -/
@[simp]
theorem merges_z_apply (c : MF.P) (j : MF.Q) : MF.merges.z c j = MF.z c j := rfl

/-- The merge `z c j` is the frame multiplication with the image `image c j` inserted on the right. -/
theorem z_def (c : MF.P) (j : MF.Q) : MF.z c j = MF.Fr.mul * insertRightUnit (MF.image c j) := rfl

/-- The left slot map is the frame multiplication with the image `image c j` inserted on the left. -/
theorem slotLeft_def (c : MF.P) (j : MF.Q) : MF.slotLeft c j = MF.Fr.mul * insertLeftUnit (MF.image c j) := rfl

/-- The slot placed at `(s, i)` has sort `s`. -/
theorem sortQ_place (s : σ) (i : Fin (slots s)) : MF.sortQ (MF.place s i) = s := by
  simp [sortQ, place]

/-- A slot permutation moves the slot placed at `(s, i)` to that placed at `(s, g s i)`. -/
theorem move_place (g : SlotPerm slots) (s : σ) (i : Fin (slots s)) :
    MF.move g (MF.place s i) = MF.place s (g s i) := by
  have h : MF.slotEquiv (MF.place s i) = ⟨s, i⟩ := MF.slotEquiv.apply_symm_apply _
  change (fun p : Σ s, Fin (slots s) => MF.place p.1 (g p.1 p.2)) (MF.slotEquiv (MF.place s i)) = _
  rw [h]

/-- The merges of a merged frame satisfy the Frobenius laws with the line multiplication, unit and
    adjoint. -/
theorem frob_laws' : MF.merges.FrobLaws MF.lineMul MF.lineUnit MF.lineAdj := MF.frobLaws

/-- The merges of a merged frame are braided with the line crossing. -/
theorem braided' : MF.merges.Braided MF.lineCross := MF.braided

/-- The merges vanish at the places of another sort. -/
theorem image_zero (c : MF.P) (j : MF.Q) (h : MF.sortP c ≠ MF.sortQ j) : MF.image c j = 0 := by
  rw [MF.image_eq, MF.zero c j h]
  ext r ⟨⟩
  simp [frameStateCol, Matrix.mul_apply]

/-- The merge `z c j` vanishes when the sorts of `c` and `j` differ. -/
theorem z_zero (c : MF.P) (j : MF.Q) (h : MF.sortP c ≠ MF.sortQ j) : MF.z c j = 0 := by
  rw [z_def, MF.image_zero c j h]
  ext a b
  simp [insertRightUnit, Matrix.mul_apply]

/-- **The passages of the frame through the letters of a record datum** (Lemma 13.19): the resolved letters `Lt` of the
regular part as the compressions of passages `framePass` of the full frame commuting with the regular projection, and
the passage of a merged line through a letter: moving `γ_j(c)` through the letter equals passing `c` through it and
merging into the same place. -/
structure Letters (letters : ℕ) (dim : Fin letters → ℕ) where
  /-- The passages of the regular part through the letters. -/
  Lt : ResolvedLetters MF.Fr letters dim
  /-- The passages of the full frame through the letters. -/
  framePass : (a : Fin letters) → Matrix (Fin (dim a) × MF.T) (MF.T × Fin (dim a)) ℂ
  pass_regular : ∀ a, framePass a * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ)) =
    ((1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) * framePass a
  pass_eq : ∀ a, Lt.pass a = ((1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ) ⊗ₖ MF.ιᴴ) * framePass a *
    (MF.ι ⊗ₖ (1 : Matrix (Fin (dim a)) (Fin (dim a)) ℂ))
  /-- The passage of a line through a letter: the line carrying `c` left of `y` carries `c'` right of `y'`. -/
  linePassLetter : (a : Fin letters) → Fin (dim a) → MF.P → MF.P → Fin (dim a) → ℂ
  /-- **A merged line passes a letter** (Lemma 13.19). -/
  image_passLetter : ∀ a c j y, Lt.pass a * columnTensor (MF.image c j) (basisCol y) =
    ∑ y', ∑ c', linePassLetter a y' c' c y • columnTensor (basisCol y') (MF.image c' j)

/-- **The merges at a read sort are the points** (the join of the line merges with `SortPoints` at the sorts read by
the readers, Lemma 13.19): the merge of the line of the point `x` into the place `(s, i)` is the right
multiplication by the image `h_(i,x)` of the point. -/
structure ReadAt (s : σ) (Pt : SortPoints MF.Fr s) where
  /-- The line coordinate of a point. -/
  line : Pt.X → MF.P
  line_sort : ∀ x, MF.sortP (line x) = s
  join : ∀ i x, MF.z (line x) (MF.place s i) = rightMulM MF.Fr.mul (Pt.h i x)

end MergedFrame

end SymPlGH.Evaluation.Frames
