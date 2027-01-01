module

public import SymPlGH.Decision.Compile.Flat
public import SymPlGH.Decision.Diagram.LitFlat
public import SymPlGH.Decision.Spaces.Rows.SweepGen

/-!
# Literal expressions as maps of the word category of all matrices

Theorem 43.4 at the literal level: the rows of a certificate are identities between
literal matrices on carrier words, and the containment of Section 43 is proved in the concrete category
of words whose maps are all matrices (`fullOn`). A letter `a` is the one-letter word; a word `U` is
realized with `osize = wsize` (`osize_real`).

* `LPh base`: the maps whose flat matrix is a literal expression over `base`; they are closed under
  the operations of a monoidal linear category (`wordClosed_LPh`).
* `ofFMOn`: the map with a given flat matrix (`toFM_ofFMOn`).
* `genS_of_litGen`: a literal expression over physical literals (closed under adjoints) and literal
  primitive states, whose adjoints are closed primitive states (`hadj`), is a generated map of the
  sweep, and so is its adjoint.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows

/-- **The alphabet of all matrices** on letters `L` with dimensions `dim`. -/
def fullOn (L : Type) (dim : L → ℕ) : Alphabet L where
  dim := dim
  Gen X Y := Word.Mat dim X Y
  read g := g

variable {L : Type} {dim : L → ℕ}

/-- The map with a given flat matrix. -/
def ofFMOn {X Y : Obj (fullOn L dim)} (A : FM) : X ⟶ Y :=
  Obj.ofMem (Matrix.of fun y x => A (flE (fullOn L dim).dim Y.word y) (flE (fullOn L dim).dim X.word x))
    ((fullOn L dim).gen_mem (X := X.word) (Y := Y.word)
      (Matrix.of fun y x => A (flE (fullOn L dim).dim Y.word y) (flE (fullOn L dim).dim X.word x)))

/-- The flat matrix of the map built from `A` is the box of `A` at the object sizes. -/
theorem toFM_ofFMOn {X Y : Obj (fullOn L dim)} (A : FM) :
    toFM (ofFMOn A : X ⟶ Y) = fbox (osize Y) (osize X) A := by
  refine Boxed.ext (boxed_toFM _) (boxed_fbox _ _ _) fun i hi j hj => ?_
  rw [toFM, matFM_apply _ _ _ hi hj]
  show A ((flE (fullOn L dim).dim Y.word) ((flE (fullOn L dim).dim Y.word).symm ⟨i, hi⟩))
    ((flE (fullOn L dim).dim X.word) ((flE (fullOn L dim).dim X.word).symm ⟨j, hj⟩)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp [fbox, hi, hj]

/-- The flat matrix of the map built from a boxed `A` is `A`. -/
theorem toFM_ofFMOn_of_boxed {X Y : Obj (fullOn L dim)} {A : FM}
    (h : Boxed (osize Y) (osize X) A) : toFM (ofFMOn A : X ⟶ Y) = A := by
  rw [toFM_ofFMOn, fbox_of_boxed h]

/-- The letters of the word category. -/
def letterOn (L : Type) (dim : L → ℕ) (a : L) : Obj (fullOn L dim) := ⟨.letter a⟩

/-- The size of a realized word is the word size of its letters. -/
theorem osize_real (U : Word L) :
    osize (real (letterOn L dim) U) = SymPlGH.Decision.Diagram.wsize dim U := by
  induction U with
  | empty => rfl
  | letter a => rfl
  | tensor U V ihU ihV => simp only [osize_tensor, ihU, ihV, SymPlGH.Decision.Diagram.wsize]

section Lit

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ}

/-- **The physical maps of a literal base**: maps whose flat matrix is a literal expression. -/
def LPh (nL : Λ ⊕ κ → ℕ) (base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop) {U V : Word (Λ ⊕ κ)}
    (f : real (letterOn (Λ ⊕ κ) nL) U ⟶ real (letterOn (Λ ⊕ κ) nL) V) : Prop :=
  LitGen nL base U V (toFM f)

/-- **The literal physical maps are closed under the operations of a monoidal linear category.** -/
theorem wordClosed_LPh (base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop) :
    WordClosed (letterOn (Λ ⊕ κ) nL) (LPh nL base) where
  id U := by
    unfold LPh; rw [toFM_id, osize_real]; exact LitGen.id U
  comp {U V W f g} hf hg := by
    unfold LPh at *; rw [toFM_comp, osize_real, osize_real, osize_real]; exact LitGen.comp hf hg
  tensor {U V U' V' f g} hf hg := by
    unfold LPh at *
    show LitGen nL base _ _ (toFM (f ⊗ₘ g))
    rw [toFM_tensorHom, osize_real, osize_real, osize_real, osize_real]
    exact LitGen.tensor hf hg
  assoc U V W := by
    unfold LPh; rw [toFM_associator_hom, osize_real, osize_real, osize_real]; exact LitGen.assoc U V W
  assocInv U V W := by
    unfold LPh; rw [toFM_associator_inv, osize_real, osize_real, osize_real]
    have := (LitGen.assoc (nL' := nL) (base := base) U V W).adjoint
    simp only [SymPlGH.Decision.Diagram.wsize, ← Nat.mul_assoc] at this
    rw [fadj_fid, Nat.mul_assoc] at this
    exact this
  leftUnitor U := by
    unfold LPh; rw [toFM_leftUnitor_hom, osize_real]; exact LitGen.lunitor U
  leftUnitorInv U := by
    unfold LPh; rw [toFM_leftUnitor_inv, osize_real]
    have := (LitGen.lunitor (nL' := nL) (base := base) U).adjoint
    simpa [SymPlGH.Decision.Diagram.wsize, fadj_fid] using this
  rightUnitor U := by
    unfold LPh; rw [toFM_rightUnitor_hom, osize_real]; exact LitGen.runitor U
  rightUnitorInv U := by
    unfold LPh; rw [toFM_rightUnitor_inv, osize_real]
    have := (LitGen.runitor (nL' := nL) (base := base) U).adjoint
    simpa [SymPlGH.Decision.Diagram.wsize, fadj_fid] using this

local notation "ws" => SymPlGH.Decision.Diagram.wsize nL

/-- Every literally generated matrix is boxed at the sizes of its words when the base matrices are. -/
theorem litGen_boxed {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hb : ∀ X Y t, base X Y t → Boxed (ws Y) (ws X) t) {X Y : Word (Λ ⊕ κ)} {t : FM}
    (ht : LitGen nL base X Y t) : Boxed (ws Y) (ws X) t := by
  induction ht with
  | base h => exact hb _ _ _ h
  | id X => exact boxed_fid _
  | comp _ _ _ _ => exact boxed_fmul _ _ _ _ _
  | tensor _ _ _ _ => exact boxed_fkron _ _ _ _ _ _
  | adjoint _ _ => exact boxed_fadj _ _ _
  | zero X Y => exact boxed_zero _ _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ h => exact h.smul c
  | assoc X Y Z => simpa [SymPlGH.Decision.Diagram.wsize, Nat.mul_assoc] using boxed_fid (ws X * (ws Y * ws Z))
  | lunitor X => simpa [SymPlGH.Decision.Diagram.wsize] using boxed_fid (ws X)
  | runitor X => simpa [SymPlGH.Decision.Diagram.wsize] using boxed_fid (ws X)

variable (nL) in
/-- Flat matrices of generated maps of the sweep. -/
def GenL (Ph : ∀ {U V : Word (Λ ⊕ κ)}, (real (letterOn (Λ ⊕ κ) nL) U ⟶ real (letterOn (Λ ⊕ κ) nL) V) → Prop)
    (prims : ∀ W : Word (Λ ⊕ κ), Set (𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) W))
    (X Y : Word (Λ ⊕ κ)) (t : FM) : Prop :=
  ∃ f : real (letterOn (Λ ⊕ κ) nL) X ⟶ real (letterOn (Λ ⊕ κ) nL) Y, GenS Ph prims f ∧ toFM f = t

section GenL

variable {Ph : ∀ {U V : Word (Λ ⊕ κ)}, (real (letterOn (Λ ⊕ κ) nL) U ⟶ real (letterOn (Λ ⊕ κ) nL) V) → Prop}
  {prims : ∀ W : Word (Λ ⊕ κ), Set (𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) W)}

/-- Generated literal matrices are closed under composition. -/
theorem GenL.comp {X Y Z : Word (Λ ⊕ κ)} {t s : FM} (h₁ : GenL nL Ph prims X Y t) (h₂ : GenL nL Ph prims Y Z s) :
    GenL nL Ph prims X Z (fmul (ws Z) (ws Y) (ws X) s t) := by
  obtain ⟨f, hf, rfl⟩ := h₁; obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨f ≫ g, GenS.comp hf hg, by rw [toFM_comp, osize_real, osize_real, osize_real]⟩

/-- Generated literal matrices are closed under tensor products. -/
theorem GenL.tensor {X Y X' Y' : Word (Λ ⊕ κ)} {t s : FM} (h₁ : GenL nL Ph prims X Y t)
    (h₂ : GenL nL Ph prims X' Y' s) :
    GenL nL Ph prims (.tensor X X') (.tensor Y Y') (fkron (ws Y) (ws X) (ws Y') (ws X') t s) := by
  obtain ⟨f, hf, rfl⟩ := h₁; obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨f ⊗ₘ g, GenS.tensor hf hg, by rw [toFM_tensorHom, osize_real, osize_real, osize_real, osize_real]⟩

/-- Generated literal matrices are closed under addition. -/
theorem GenL.add {X Y : Word (Λ ⊕ κ)} {t s : FM} (h₁ : GenL nL Ph prims X Y t) (h₂ : GenL nL Ph prims X Y s) :
    GenL nL Ph prims X Y (t + s) := by
  obtain ⟨f, hf, rfl⟩ := h₁; obtain ⟨g, hg, rfl⟩ := h₂
  exact ⟨f + g, GenS.add hf hg, toFM_add f g⟩

/-- Generated literal matrices are closed under scalar multiplication. -/
theorem GenL.smul {X Y : Word (Λ ⊕ κ)} {t : FM} (a : ℂ) (h : GenL nL Ph prims X Y t) :
    GenL nL Ph prims X Y (a • t) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨a • f, GenS.smul a hf, toFM_smul a f⟩

end GenL

variable (basePh : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop) (primL : Word (Λ ⊕ κ) → Set FM)

/-- The literal base of physical literals and primitive states. -/
def BaseP (X Y : Word (Λ ⊕ κ)) (t : FM) : Prop := basePh X Y t ∨ (X = .empty ∧ t ∈ primL Y)

variable (nL) in
/-- The primitive states of the word category: maps whose flat matrix is a literal primitive state. -/
def primsOn (W : Word (Λ ⊕ κ)) : Set (𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) W) :=
  {σ | toFM σ ∈ primL W}

/-- Every literally generated matrix over boxed base matrices is a generated literal matrix. -/
theorem genL_of_ph {X Y : Word (Λ ⊕ κ)} {t : FM} (hbox : ∀ X Y t, basePh X Y t → Boxed (ws Y) (ws X) t)
    (ht : LitGen nL basePh X Y t) : GenL nL (LPh nL basePh) (primsOn nL primL) X Y t := by
  have hb := litGen_boxed hbox ht
  have hb' : Boxed (osize (real (letterOn (Λ ⊕ κ) nL) Y)) (osize (real (letterOn (Λ ⊕ κ) nL) X)) t := by
    rw [osize_real, osize_real]; exact hb
  have e : toFM (ofFMOn t : real (letterOn (Λ ⊕ κ) nL) X ⟶ real (letterOn (Λ ⊕ κ) nL) Y) = t :=
    toFM_ofFMOn_of_boxed hb'
  refine ⟨ofFMOn t, GenS.ph ?_, e⟩
  show LitGen nL basePh X Y (toFM (ofFMOn t : real (letterOn (Λ ⊕ κ) nL) X ⟶ real (letterOn (Λ ⊕ κ) nL) Y))
  rw [e]; exact ht

/-- **Literal expressions over physical literals and primitive states are generated maps of the
sweep, and so are their adjoints** (Theorem 43.4 with the adjoints of the primitives given by `hadj`). -/
theorem genL_of_litGen (hsym : ∀ X Y t, basePh X Y t → basePh Y X (fadj (ws Y) (ws X) t))
    (hbox : ∀ X Y t, basePh X Y t → Boxed (ws Y) (ws X) t)
    (hboxP : ∀ W, ∀ p ∈ primL W, Boxed (ws W) 1 p)
    (hadj : ∀ W, ∀ p ∈ primL W, GenL nL (LPh nL basePh) (primsOn nL primL) W .empty (fadj (ws W) 1 p))
    {X Y : Word (Λ ⊕ κ)} {t : FM} (ht : LitGen nL (BaseP basePh primL) X Y t) :
    GenL nL (LPh nL basePh) (primsOn nL primL) X Y t ∧
      GenL nL (LPh nL basePh) (primsOn nL primL) Y X (fadj (ws Y) (ws X) t) := by
  induction ht with
  | @base X Y t h =>
    rcases h with h | ⟨rfl, hp⟩
    · exact ⟨genL_of_ph basePh primL hbox (LitGen.base h), genL_of_ph basePh primL hbox (LitGen.base (hsym _ _ _ h))⟩
    · have hb' : Boxed (osize (real (letterOn (Λ ⊕ κ) nL) Y)) (osize (real (letterOn (Λ ⊕ κ) nL) .empty)) t := by
        rw [osize_real, osize_real]; exact hboxP _ _ hp
      have e : toFM (ofFMOn t : real (letterOn (Λ ⊕ κ) nL) .empty ⟶ real (letterOn (Λ ⊕ κ) nL) Y) = t :=
        toFM_ofFMOn_of_boxed hb'
      have hm : (ofFMOn t : real (letterOn (Λ ⊕ κ) nL) .empty ⟶ real (letterOn (Λ ⊕ κ) nL) Y) ∈
          primsOn nL primL Y := by
        show toFM _ ∈ primL Y
        rw [e]; exact hp
      exact ⟨⟨ofFMOn t, GenS.prim hm, e⟩, hadj _ _ hp⟩
  | id X =>
    refine ⟨genL_of_ph basePh primL hbox (LitGen.id X), ?_⟩
    rw [fadj_fid]; exact genL_of_ph basePh primL hbox (LitGen.id X)
  | comp _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.comp ih₂.1, ?_⟩
    rw [fadj_fmul]; exact ih₂.2.comp ih₁.2
  | tensor _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.tensor ih₂.1, ?_⟩
    simp only [SymPlGH.Decision.Diagram.wsize]
    rw [fadj_fkron]; exact ih₁.2.tensor ih₂.2
  | @adjoint X Y t h ih =>
    refine ⟨ih.2, ?_⟩
    rw [fadj_fadj (litGen_boxed (fun X Y t h => by
      rcases h with h | ⟨rfl, hp⟩
      · exact hbox _ _ _ h
      · exact hboxP _ _ hp) h)]
    exact ih.1
  | zero X Y =>
    refine ⟨genL_of_ph basePh primL hbox (LitGen.zero X Y), ?_⟩
    rw [fadj_zero]; exact genL_of_ph basePh primL hbox (LitGen.zero Y X)
  | add _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.add ih₂.1, ?_⟩
    rw [fadj_add]; exact ih₁.2.add ih₂.2
  | smul c _ ih =>
    refine ⟨ih.1.smul c, ?_⟩
    rw [fadj_smul]; exact ih.2.smul _
  | assoc X Y Z =>
    exact ⟨genL_of_ph basePh primL hbox (LitGen.assoc X Y Z),
      genL_of_ph basePh primL hbox (LitGen.assoc X Y Z).adjoint⟩
  | lunitor X =>
    exact ⟨genL_of_ph basePh primL hbox (LitGen.lunitor X),
      genL_of_ph basePh primL hbox (LitGen.lunitor X).adjoint⟩
  | runitor X =>
    exact ⟨genL_of_ph basePh primL hbox (LitGen.runitor X),
      genL_of_ph basePh primL hbox (LitGen.runitor X).adjoint⟩

end Lit

end SymPlGH.Decision.Compile.Bal.OrdPal
