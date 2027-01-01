module

public import SymPlGH.Evaluation.Odd.Codes.FrobRegularFrame

/-!
# The merges of the codes into the regular frame (Lemma 13.19, opened points)

See Lemma 13.19.

In the code diagrams of a family of Frobenius codes, on any word:

* the slot embedding of a code into a place of the word of its sort (`insertAt`): the code at the place, the units at
  the other places; it reads as the indicator of the points whose entry at the place is the point of the code
  (`read_insertAt`);
* the merge of a code into a place (`mergeAt`): the slot embedding beside the word, the slotwise product and the
  regular projection; it reads as the indicator of the regular points equal to the input point and whose entry at the
  place is the point of the code (`read_mergeAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-- COPY followed by a map of the second input: the map at the output point, when the first input is the output. -/
theorem copyProduct_mul_one_kronecker {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (Γ : Matrix Y Z ℂ) :
    copyProduct Y * ((1 : Matrix Y Y ℂ) ⊗ₖ Γ) = Matrix.of fun z vz => if vz.1 = z then Γ z vz.2 else 0 := by
  ext z ⟨v, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z, Finset.sum_eq_single z]
  · by_cases h : v = z
    · subst h
      simp [copyProduct]
    · simp [copyProduct, h, Ne.symm h]
  · intro b _ hb
    simp [copyProduct, hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [copyProduct, ha]
  · simp

/-- COPY followed by two maps of the inputs: the product of the two maps at the output point. -/
theorem copyProduct_mul_kronecker {Y Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z'] (A : Matrix Y Z ℂ) (B : Matrix Y Z' ℂ) :
    copyProduct Y * (A ⊗ₖ B) = Matrix.of fun z ab => A z ab.1 * B z ab.2 := by
  ext z ⟨a, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z, Finset.sum_eq_single z]
  · simp [copyProduct]
  · intro y _ hy
    simp [copyProduct, hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [copyProduct, hx]
  · simp

/-! ### The matrices of functions -/

section Graph

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The matrix of a function, the row of a point having its one at the image. -/
def graphMat (g : A → B) : Matrix A B ℂ := Matrix.of fun a b => if b = g a then 1 else 0

/-- The product of two graph matrices with an adjoint is the indicator of equal images. -/
theorem graphMat_mul_conjTranspose (g g' : A → B) :
    graphMat g * (graphMat g')ᴴ = Matrix.of fun a a' => if g a = g' a' then 1 else 0 := by
  ext a a'
  rw [Matrix.mul_apply, Finset.sum_eq_single (g a)]
  · by_cases h : g a = g' a' <;> simp [graphMat, h]
  · intro b _ hb
    simp [graphMat, hb]
  · simp

/-- A graph matrix times `M` reindexes the rows of `M`. -/
theorem graphMat_mul {Z : Type} (g : A → B) (M : Matrix B Z ℂ) : graphMat g * M = M.submatrix g id := by
  ext a z
  rw [Matrix.mul_apply, Finset.sum_eq_single (g a)]
  · simp [graphMat]
  · intro b _ hb
    simp [graphMat, hb]
  · simp

/-- A sum of reindexed matrices is the reindexed sum. -/
theorem sum_submatrix {ι A' : Type} [Fintype ι] (M : ι → Matrix A A ℂ) (e : A' → A) :
    ∑ i, (M i).submatrix e e = (∑ i, M i).submatrix e e := by
  ext a b
  simp [Matrix.sum_apply]

/-- The Gram matrix of a column-reindexed matrix is the reindexed Gram matrix. -/
theorem submatrix_conjTranspose_mul {Z W : Type} [Fintype Z] [DecidableEq Z] (M : Matrix A Z ℂ) (e : W ≃ Z) :
    (M.submatrix id e)ᴴ * M.submatrix id e = (Mᴴ * M).submatrix e e := by
  rw [conjTranspose_submatrix]
  exact (submatrix_mul _ _ _ id _ Function.bijective_id).symm

end Graph

/-- The points of a word followed by a letter, as the points of the word and of the letter. -/
def wordSnoc {σ : Type} (X : σ → Type) (w : List σ) (s : σ) : wordOf X (w ++ [s]) ≃ wordOf X w × X s :=
  (wordAppend X w [s]).trans ((Equiv.refl _).prodCongr (wordOne X s))

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-! ### The slot embeddings and the merges -/

section Merges

variable (F)

/-- **The slot embedding of a code into a place of a word of its sort** (Lemma 13.19, `γ_i`): the code at the place, the
units at the other places. -/
def insertAt : ∀ (w : List σ) (p : Fin w.length) (s : σ), w.get p = s → ((⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, _, h => h ▸ (𝟙 (F.letter c) ⊗ₘ F.wordUnit w)
  | c :: _, ⟨q + 1, hq⟩, s, h => F.unitFront c (insertAt _ ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)

/-- **The slot embedding of a code into the regular frame on a word**: the slot embedding cut by the regular
projection. -/
def slotEmb (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩ :=
  F.insertAt w p s h ≫ F.injProj w

/-- **The merge of a code into a place of a word** (Lemma 13.19, `β_i = m(I ⊗ γ_i)`): the slot embedding beside the
word, the slotwise product and the regular projection. -/
def mergeAt (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) : (⟨w ++ [s]⟩ : F.Diag) ⟶ ⟨w⟩ :=
  F.idLeft w (F.slotEmb w p s h) ≫ F.wordMul w ≫ F.injProj w

/-- Two maps of one-letter words into a word, side by side. -/
def pairOf {s t : σ} {w : List σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) (g : (⟨[t]⟩ : F.Diag) ⟶ ⟨w⟩) :
    (⟨[s, t]⟩ : F.Diag) ⟶ ⟨w ++ w⟩ :=
  f ⊗ₘ g

/-- The product of a code on its two-letter word. -/
def mulS (s : σ) : (⟨[s, s]⟩ : F.Diag) ⟶ ⟨[s]⟩ := F.mul s

/-- The crossing of two codes on their two-letter word. -/
def symS (s t : σ) : (⟨[s, t]⟩ : F.Diag) ⟶ ⟨[t, s]⟩ := F.sym s t

end Merges

namespace Coords

/-- The coordinate of a point at a place of a given sort. -/
def slotVal {w : List σ} (p : Fin w.length) {s : σ} (h : w.get p = s) (u : wordOf C.X w) : C.X s :=
  cast (congrArg C.X ((entry_fst C.X w u p).trans h)) (entry C.X w u p).2

/-- The entry of a word coordinate at a slot is the slot value with its sort. -/
theorem entry_eq_slotVal {w : List σ} (p : Fin w.length) {s : σ} (h : w.get p = s) (u : wordOf C.X w) :
    entry C.X w u p = ⟨s, C.slotVal p h u⟩ :=
  Sigma.ext ((entry_fst C.X w u p).trans h) (cast_heq _ _).symm

/-- Two slots of the same sort carry equal values exactly when their entries agree. -/
theorem slotVal_eq_iff {w : List σ} (p p' : Fin w.length) {s : σ} (h : w.get p = s) (h' : w.get p' = s)
    (u : wordOf C.X w) : C.slotVal p h u = C.slotVal p' h' u ↔ entry C.X w u p = entry C.X w u p' := by
  rw [C.entry_eq_slotVal p h u, C.entry_eq_slotVal p' h' u]
  exact ⟨fun e => by rw [e], fun e => eq_of_heq (Sigma.mk.inj e).2⟩

/-- **The slot embedding reads as the matrix of the coordinate at the place.** -/
theorem read_insertAt : ∀ (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s),
    C.read [s] w (F.insertAt w p s h) = (graphMat (C.slotVal p h)).submatrix id (wordOne C.X s)
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, hp⟩, s, h => by
      have hc : c = s := h
      subst hc
      show C.read ([c] ++ []) ([c] ++ w) (𝟙 (F.letter c) ⊗ₘ F.wordUnit w) = _
      rw [C.read_kron, C.read_id, read_wordUnit]
      ext ⟨a, r⟩ ⟨b, ⟨⟩⟩
      show (1 : Matrix (wordOf C.X [c]) (wordOf C.X [c]) ℂ) (a, ()) (b, ()) * 1 = if b = a then 1 else 0
      by_cases e : a = b
      · subst e
        calc _ = (1 : ℂ) * 1 := congrArg (· * (1 : ℂ)) (Matrix.one_apply_eq ((a, ()) : wordOf C.X [c]))
          _ = _ := by simp
      · calc _ = (0 : ℂ) * 1 := congrArg (· * (1 : ℂ))
              (Matrix.one_apply_ne (α := ℂ) (n := wordOf C.X [c]) fun h' => e (congrArg Prod.fst h'))
          _ = _ := by simp [Ne.symm e]
  | c :: w, ⟨q + 1, hq⟩, s, h => by
      show C.read [s] (c :: w) (F.unitFront c (F.insertAt w ⟨q, Nat.lt_of_succ_lt_succ hq⟩ s h)) = _
      rw [read_unitFront, C.read_unit, read_insertAt w _ s h]
      ext ⟨a, r⟩ v
      show (1 : ℂ) * graphMat (C.slotVal ⟨q, Nat.lt_of_succ_lt_succ hq⟩ h) r (wordOne C.X s v) = _
      rw [one_mul]
      rfl

/-- **The slot embedding into the regular frame reads as the regular points with their coordinate at the place.** -/
theorem read_slotEmb (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    C.read [s] w (F.slotEmb w p s h) =
      (dInd (Regular C.X w) * graphMat (C.slotVal p h)).submatrix id (wordOne C.X s) := by
  rw [slotEmb, C.read_comp, read_injProj, read_insertAt]
  rfl

/-- The reading of the multiplication of sort `s` is the COPY product on its points. -/
theorem read_mulS (s : σ) :
    C.read [s, s] [s] (F.mulS s) = (copyProduct (C.X s)).submatrix (wordOne C.X s) (wordTwo C.X s s) :=
  C.read_mul s

/-- The reading of the self-crossing of COPY slots is the coordinate exchange. -/
theorem read_symS (s t : σ) :
    C.read [s, t] [t, s] (F.symS s t) =
      (coordinateCodeExchange (D := C.X s) (X := C.X t)).submatrix (wordTwo C.X t s) (wordTwo C.X s t) :=
  C.read_sym s t

/-- The reading of a pair of one-letter diagrams is the word Kronecker product. -/
theorem read_pairOf {s t : σ} {w : List σ} (f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) (g : (⟨[t]⟩ : F.Diag) ⟶ ⟨w⟩) :
    C.read [s, t] (w ++ w) (F.pairOf f g) = wordKron (C.read [s] w f) (C.read [t] w g) := by
  show C.read ([s] ++ [t]) (w ++ w) ((f : (⟨[s]⟩ : F.Diag) ⟶ ⟨w⟩) ⊗ₘ g) = _
  rw [C.read_kron]
  rfl

/-- **The merge reads as the matrix of the regular points with their coordinate at the place.** -/
theorem read_mergeAt (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    C.read (w ++ [s]) w (F.mergeAt w p s h) =
      (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u)).submatrix id (wordSnoc C.X w s) := by
  rw [mergeAt, C.read_comp, C.read_comp, read_injProj, read_wordMul, read_idLeft, read_slotEmb]
  have e : wordKron (1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ)
      ((dInd (Regular C.X w) * graphMat (C.slotVal p h)).submatrix id (wordOne C.X s)) =
      ((1 : Matrix (wordOf C.X w) (wordOf C.X w) ℂ) ⊗ₖ (dInd (Regular C.X w) * graphMat (C.slotVal p h))).submatrix
        (wordAppend C.X w w) (wordSnoc C.X w s) := by
    ext a b
    rfl
  rw [e, Matrix.mul_assoc, submatrix_mul_equiv, copyProduct_mul_one_kronecker]
  have key : dInd (Regular C.X w) * (Matrix.of fun z (vz : wordOf C.X w × C.X s) =>
      if vz.1 = z then (dInd (Regular C.X w) * graphMat (C.slotVal p h)) z vz.2 else 0) =
      dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u) := by
    ext u ⟨v, y⟩
    rw [diagonal_mul, diagonal_mul]
    simp only [of_apply, graphMat, diagonal_mul, Prod.mk.injEq]
    by_cases hR : Regular C.X w u <;> simp [hR, ite_and]
  exact congrArg (fun M => M.submatrix id (wordSnoc C.X w s)) key

/-- **The merges into two places are orthogonal on the regular points** (Lemma 13.19). -/
theorem readMerge_mul_conjTranspose (w : List σ) (s : σ) (p p' : Fin w.length) (h : w.get p = s) (h' : w.get p' = s) :
    (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u)) *
      (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p' h' u))ᴴ =
      if p = p' then dInd (Regular C.X w) else 0 := by
  rw [conjTranspose_mul, dInd_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (graphMat _),
    graphMat_mul_conjTranspose]
  ext u u''
  rw [diagonal_mul, mul_diagonal, of_apply]
  by_cases hu : u = u''
  · subst hu
    by_cases hR : Regular C.X w u
    · have key : (u, C.slotVal p h u) = (u, C.slotVal p' h' u) ↔ p = p' := by
        rw [Prod.mk.injEq, C.slotVal_eq_iff p p' h h' u]
        exact ⟨fun e => hR e.2, fun e => ⟨rfl, by subst e; rfl⟩⟩
      by_cases hp : p = p'
      · simp [hR, hp]
      · simp [hR, hp, key]
    · split_ifs <;> simp [hR]
  · have hne : ¬ (u, C.slotVal p h u) = (u'', C.slotVal p' h' u'') := fun e => hu (congrArg Prod.fst e)
    simp only [hne, ↓reduceIte, mul_zero, zero_mul]
    split_ifs <;> simp [hu]

/-- On the frame word, the coordinates of a regular point at the places of a sort run once through the points. -/
theorem sum_slotVal_frame (s : σ) (u : wordOf C.X C.frameWord) (hu : Regular C.X C.frameWord u) (y : C.X s) :
    ∑ x : C.X s, (if C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = y then (1 : ℂ) else 0) = 1 := by
  have inj : Function.Injective fun x : C.X s => C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u := by
    intro x x' e
    have e' := (C.slotVal_eq_iff _ _ _ _ u).1 e
    have := C.framePos.injective (hu e')
    exact eq_of_heq (Sigma.mk.inj this).2
  let φ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  calc ∑ x : C.X s, (if C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u = y then (1 : ℂ) else 0)
      = ∑ x : C.X s, (if x = φ.symm y then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact propext ⟨fun e => by rw [← e]; exact (φ.symm_apply_apply x).symm,
          fun e => by rw [e]; exact φ.apply_symm_apply y⟩
    _ = 1 := by simp

/-- The entry of the Gram of the regular merge at `((v, y), (v', y'))` is `1` when `v = v'`, `v` is
    regular and `y`, `y'` are both the slot value of `v`, and `0` otherwise. -/
theorem readMerge_conjTranspose_mul_apply (w : List σ) (s : σ) (p : Fin w.length) (h : w.get p = s)
    (v v' : wordOf C.X w) (y y' : C.X s) :
    ((dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u))ᴴ *
      (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u))) (v, y) (v', y') =
      if v = v' ∧ Regular C.X w v ∧ y = C.slotVal p h v ∧ y' = C.slotVal p h v then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · simp only [conjTranspose_apply, diagonal_mul, graphMat, of_apply]
    by_cases hv : v' = v
    · subst hv
      by_cases hR : Regular C.X w v' <;> by_cases hy : y = C.slotVal p h v' <;>
        by_cases hy' : y' = C.slotVal p h v' <;> simp [hR, hy, hy']
    · have h1 : ¬ ((v', y') = (v, C.slotVal p h v)) := fun e => hv (congrArg Prod.fst e)
      have h2 : ¬ (v = v' ∧ Regular C.X w v ∧ y = C.slotVal p h v ∧ y' = C.slotVal p h v) := fun e => hv e.1.symm
      simp only [h1, h2, ↓reduceIte, mul_zero]
  · intro u _ hu
    simp [conjTranspose_apply, diagonal_mul, graphMat, Ne.symm hu]
  · simp

/-- The Gram of the regular merge is the diagonal indicator of pairs `(v, y)` with `v` regular and
    `y` the slot value of `v`. -/
theorem readMerge_conjTranspose_mul (w : List σ) (s : σ) (p : Fin w.length) (h : w.get p = s) :
    (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u))ᴴ *
      (dInd (Regular C.X w) * graphMat fun u => (u, C.slotVal p h u)) =
      diagonal fun a : wordOf C.X w × C.X s => if Regular C.X w a.1 ∧ a.2 = C.slotVal p h a.1 then 1 else 0 := by
  ext ⟨v, y⟩ ⟨v', y'⟩
  rw [C.readMerge_conjTranspose_mul_apply, diagonal_apply]
  by_cases hv : v = v'
  · subst hv
    by_cases hy : y = y'
    · subst hy
      simp
    · have h2 : ¬ ((v, y) = (v, y')) := fun e => hy (congrArg Prod.snd e)
      simp only [h2, ↓reduceIte]
      exact ite_eq_right_iff.2 fun e => absurd (e.2.2.1.trans e.2.2.2.symm) hy
  · have h1 : ¬ (v = v' ∧ Regular C.X w v ∧ y = C.slotVal p h v ∧ y' = C.slotVal p h v) := fun e => hv e.1
    have h2 : ¬ ((v, y) = (v', y')) := fun e => hv (congrArg Prod.fst e)
    simp only [h1, h2, ↓reduceIte]

/-- A sum of diagonal matrices is diagonal. -/
theorem sum_diagonal {ι I : Type} [Fintype ι] [DecidableEq I] (f : ι → I → ℂ) :
    ∑ i, diagonal (f i) = diagonal fun a => ∑ i, f i a := by
  show ∑ i, Matrix.diagonalAddMonoidHom I ℂ (f i) = _
  rw [← map_sum (Matrix.diagonalAddMonoidHom I ℂ)]
  show diagonal (∑ i, f i) = diagonal fun a => ∑ i, f i a
  congr 1
  funext a
  exact Finset.sum_apply a Finset.univ f

/-- **The merges into the places of a sort of the frame word are complete on the regular points** (Lemma 13.19). -/
theorem readMerge_complete (s : σ) :
    ∑ x : C.X s, (dInd (Regular C.X C.frameWord) *
      graphMat fun u => (u, C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u))ᴴ *
        (dInd (Regular C.X C.frameWord) *
          graphMat fun u => (u, C.slotVal (C.framePos ⟨s, x⟩) (C.frameWord_get ⟨s, x⟩) u)) =
      dInd (Regular C.X C.frameWord) ⊗ₖ (1 : Matrix (C.X s) (C.X s) ℂ) := by
  simp only [C.readMerge_conjTranspose_mul]
  rw [sum_diagonal, dInd_kronecker_one]
  congr 1
  funext a
  obtain ⟨v, y⟩ := a
  by_cases hR : Regular C.X C.frameWord v
  · simp only [hR, true_and, ↓reduceIte]
    exact (Finset.sum_congr rfl fun x _ => if_congr eq_comm rfl rfl).trans (C.sum_slotVal_frame s v hR y)
  · simp [hR]

end Coords

/-! ### The laws of the slot embeddings and of the merges -/

/-- **The slot embedding is multiplicative** (Lemma 13.19): the product of the code followed by the slot embedding is
the slotwise product of two slot embeddings. -/
theorem mulS_slotEmb (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    F.mulS s ≫ F.slotEmb w p s h = F.pairOf (F.slotEmb w p s h) (F.slotEmb w p s h) ≫ F.wordMul w ≫ F.injProj w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  have hA : wordKron ((dInd (Regular C.X w) * graphMat (C.slotVal p h)).submatrix id (wordOne C.X s))
      ((dInd (Regular C.X w) * graphMat (C.slotVal p h)).submatrix id (wordOne C.X s)) =
      ((dInd (Regular C.X w) * graphMat (C.slotVal p h)) ⊗ₖ (dInd (Regular C.X w) * graphMat (C.slotVal p h))).submatrix
        (wordAppend C.X w w) (wordTwo C.X s s) := by
    ext a b
    rfl
  have key : dInd (Regular C.X w) * graphMat (C.slotVal p h) * copyProduct (C.X s) =
      dInd (Regular C.X w) * Matrix.of fun z (ab : C.X s × C.X s) =>
        (dInd (Regular C.X w) * graphMat (C.slotVal p h)) z ab.1 *
          (dInd (Regular C.X w) * graphMat (C.slotVal p h)) z ab.2 := by
    rw [Matrix.mul_assoc, graphMat_mul]
    ext u ⟨a, b⟩
    rw [diagonal_mul, diagonal_mul]
    simp only [submatrix_apply, of_apply, diagonal_mul, graphMat, copyProduct, id]
    by_cases hR : Regular C.X w u <;> by_cases ha : a = C.slotVal p h u <;> by_cases hb : b = C.slotVal p h u <;>
      simp [hR, ha, hb]
  rw [C.read_comp, C.read_comp, C.read_comp, C.read_slotEmb, C.read_pairOf, C.read_slotEmb, C.read_injProj,
    C.read_wordMul, C.read_mulS, submatrix_mul_equiv]
  conv_rhs => rw [Matrix.mul_assoc, hA, submatrix_mul_equiv, copyProduct_mul_kronecker]
  exact congrArg (fun M => M.submatrix id (wordTwo C.X s s)) key

/-- **The slot embedding is unital** (Lemma 13.19): the unit of the code followed by the slot embedding is the unit
of the regular frame. -/
theorem unit_slotEmb (w : List σ) (p : Fin w.length) (s : σ) (h : w.get p = s) :
    F.unit s ≫ F.slotEmb w p s h = F.wordUnit w ≫ F.injProj w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_slotEmb, C.read_unit, C.read_regUnit]
  refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
  rw [submatrix_id_id, Matrix.mul_assoc, graphMat_mul]
  rfl

/-- **The slot embeddings into two places commute in the regular frame** (Lemma 13.19: the merges turn every
code crossing into exchange of copies). -/
theorem symS_slotEmb (w : List σ) (p q : Fin w.length) (s t : σ) (hs : w.get p = s) (ht : w.get q = t) :
    F.symS s t ≫ F.pairOf (F.slotEmb w q t ht) (F.slotEmb w p s hs) ≫ F.wordMul w ≫ F.injProj w =
      F.pairOf (F.slotEmb w p s hs) (F.slotEmb w q t ht) ≫ F.wordMul w ≫ F.injProj w := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_comp, C.read_comp, C.read_comp, C.read_comp, C.read_pairOf, C.read_pairOf,
    C.read_slotEmb, C.read_slotEmb, C.read_injProj, C.read_wordMul]
  rw [C.read_symS]
  have hL : wordKron ((dInd (Regular C.X w) * graphMat (C.slotVal q ht)).submatrix id (wordOne C.X t))
      ((dInd (Regular C.X w) * graphMat (C.slotVal p hs)).submatrix id (wordOne C.X s)) =
      ((dInd (Regular C.X w) * graphMat (C.slotVal q ht)) ⊗ₖ
        (dInd (Regular C.X w) * graphMat (C.slotVal p hs))).submatrix
        (wordAppend C.X w w) (wordTwo C.X t s) := by
    ext a b
    rfl
  have hR : wordKron ((dInd (Regular C.X w) * graphMat (C.slotVal p hs)).submatrix id (wordOne C.X s))
      ((dInd (Regular C.X w) * graphMat (C.slotVal q ht)).submatrix id (wordOne C.X t)) =
      ((dInd (Regular C.X w) * graphMat (C.slotVal p hs)) ⊗ₖ
        (dInd (Regular C.X w) * graphMat (C.slotVal q ht))).submatrix
        (wordAppend C.X w w) (wordTwo C.X s t) := by
    ext a b
    rfl
  rw [hL, hR]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← Matrix.mul_assoc, copyProduct_mul_kronecker,
    copyProduct_mul_kronecker, ← literal_eq_ofEquiv, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
  congr 1
  ext z ⟨a, b⟩
  simp only [submatrix_apply, of_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [mul_comm]

/-- **The merges into two places are orthogonal** (Lemma 13.19). -/
theorem mergeAt_orth (w : List σ) (s : σ) (p p' : Fin w.length) (h : w.get p = s) (h' : w.get p' = s) :
    (Diag.monoidalDagger F).adjoint (F.mergeAt w p' s h') ≫ F.mergeAt w p s h =
      if p = p' then F.injProj w else 0 := by
  obtain ⟨C⟩ := F.nonempty_coords
  apply C.read_injective
  rw [C.read_comp, C.read_adjoint, C.read_mergeAt, C.read_mergeAt, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_id_id, C.readMerge_mul_conjTranspose]
  split_ifs
  · rw [C.read_injProj]
  · rw [map_zero]

/-- **The merges into the places of a sort of the frame word are complete** (Lemma 13.19: the opened code is `n_s`
copies of the regular frame). -/
theorem mergeAt_complete (s : σ) :
    ∑ x : C.X s, F.mergeAt C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩) ≫
      (Diag.monoidalDagger F).adjoint (F.mergeAt C.frameWord (C.framePos ⟨s, x⟩) s (C.frameWord_get ⟨s, x⟩)) =
      F.idRight (F.injProj C.frameWord) [s] := by
  apply C.read_injective
  rw [map_sum, C.read_idRight, C.read_injProj]
  simp only [C.read_comp, C.read_adjoint, C.read_mergeAt, submatrix_conjTranspose_mul]
  rw [sum_submatrix, C.readMerge_complete]
  ext u v
  show dInd (Regular C.X C.frameWord) (wordSnoc C.X C.frameWord s u).1 (wordSnoc C.X C.frameWord s v).1 *
      (1 : Matrix (C.X s) (C.X s) ℂ) (wordSnoc C.X C.frameWord s u).2 (wordSnoc C.X C.frameWord s v).2 =
    dInd (Regular C.X C.frameWord) (wordAppend C.X C.frameWord [s] u).1 (wordAppend C.X C.frameWord [s] v).1 *
      (1 : Matrix (wordOf C.X [s]) (wordOf C.X [s]) ℂ) (wordAppend C.X C.frameWord [s] u).2
        (wordAppend C.X C.frameWord [s] v).2
  congr 1
  exact congrFun (congrFun (Matrix.submatrix_one_equiv (wordOne C.X s)) _) _

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
