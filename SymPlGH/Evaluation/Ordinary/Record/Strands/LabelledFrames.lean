module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameEnds

@[expose] public section

attribute [local simp] Function.swap

/-!
# Frames of atoms whose strand matrices read the labels of their faces

Lemmas 17.27 and 17.26 (the
squared norm closes a prefix against its mirror), Section 17.

An atom reads the labels of its faces: at a tuple of tags its strand matrix is given at every pair of label paths of
its input and output words (`M t a p q`), and an expression is evaluated by the labelled evaluation `lvalB` of these
blocks, at a fixed exterior label.

* **Labelled frames of a set of atoms** (`AtomRelL`): for every atom of the set a map with code legs read at tags of
  the atom, and at every pair of label paths with common end labels the relation (E): the strand matrix at these
  paths, applied to the frame of the input path, is the frame of the output path applied to the fibre block of the
  map at the tags of the atom.
* **Labelled frames with reflections** (`AtomFramesL`): the same for the reflected atoms, with the adjoint maps.

The labelled evaluation of a closed expression over atoms with labelled frames, read at tuples of tags, is a fibre
reading at the exterior label (`value_mem_of_relL`), and so is the squared norm of the state of an expression from
the empty word (`normSq_mem_of_framesL`), from the reflected copies (`AtomFramesL.reflect`, `lvalB_reflectR`).
Labelled frames of two sets give labelled frames of their sum (`AtomRelL.sum`, `AtomFramesL.sum`), labelled frames of
each member of a set give labelled frames of the set (`AtomFramesL.ofEachIn`, `AtomFramesL.ofMem`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Reflected copies in the labelled evaluation -/

section Reflect

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K] (σ : K →+* K)
  (M : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)

/-- **The labelled blocks of the atoms and of their reflected copies**: the block of a reflected copy at two label
paths is the conjugate transpose of the block of the atom at the interchanged paths. -/
def matRL : ∀ x : A ⊕ A, Path Λ (inpR inp out x) → Path Λ (outR inp out x) →
    Matrix (WordIdx dim (outR inp out x)) (WordIdx dim (inpR inp out x)) K
  | .inl a => M a
  | .inr a => fun q p => (M a p q)ᵀ.map σ

/-- **An expression embedded among the reflected copies has its labelled evaluation.** -/
theorem lvalB_embedR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    lvalB (matRL σ M) (PExpr.embedR e) = lvalB M e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show lvalB (matRL σ M) (PExpr.embedR g) * lvalB (matRL σ M) (PExpr.embedR f) = lvalB M g * lvalB M f
    rw [lvalB_embedR f, lvalB_embedR g]
  | _, _, .tensor f g => by
    funext a b
    simp only [PExpr.embedR, lvalB, lvalB_embedR f, lvalB_embedR g]

/-- **The reflected copy has the conjugate transpose labelled evaluation.** -/
theorem lvalB_reflectR : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    lvalB (matRL σ M) (PExpr.reflectR e) = (lvalB M e)ᵀ.map σ
  | _, _, .atom k => by
    funext a b
    change (if a.1 0 = b.1 0 ∧ a.1 (Fin.last _) = b.1 (Fin.last _) then σ (M k a.1 b.1 b.2 a.2) else 0) =
      σ (if b.1 0 = a.1 0 ∧ b.1 (Fin.last _) = a.1 (Fin.last _) then M k a.1 b.1 b.2 a.2 else 0)
    by_cases h : a.1 0 = b.1 0 ∧ a.1 (Fin.last _) = b.1 (Fin.last _)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .id _ => by
    show (1 : Matrix _ _ K) = (1 : Matrix _ _ K)ᵀ.map σ
    rw [Matrix.transpose_one, Matrix.map_one σ σ.map_zero σ.map_one]
  | _, _, .comp f g => by
    show lvalB (matRL σ M) (PExpr.reflectR f) * lvalB (matRL σ M) (PExpr.reflectR g) = (lvalB M g * lvalB M f)ᵀ.map σ
    rw [lvalB_reflectR f, lvalB_reflectR g, Matrix.transpose_mul, Matrix.map_mul]
  | _, _, .tensor f g => by
    funext a b
    simp only [PExpr.reflectR, lvalB, lvalB_reflectR f, lvalB_reflectR g, Matrix.map_apply, Matrix.transpose_apply]
    rw [← map_mul]
    rfl

/-- **The test of an expression from the empty word**: the expression followed by its reflected copy, at an exterior
label, is the squared norm of the labelled state of the expression at that label. -/
theorem lvalB_testR {w : List (Fin n)} (e : PExpr A inp out [] w) (x : Λ) :
    lvalB (matRL σ M) (.comp (PExpr.embedR e) (PExpr.reflectR e)) (atLabel x, ()) (atLabel x, ()) =
      ∑ z : Path Λ w × WordIdx dim w, σ (lvalB M e z (atLabel x, ())) * lvalB M e z (atLabel x, ()) := by
  show (lvalB (matRL σ M) (PExpr.reflectR e) * lvalB (matRL σ M) (PExpr.embedR e)) (atLabel x, ()) (atLabel x, ()) = _
  rw [lvalB_reflectR, lvalB_embedR, Matrix.mul_apply]
  rfl

/-- **The labelled blocks of the atoms of two sets** over the sum of the atoms. -/
def sumMatL {B : Type} {inpB outB : B → List (Fin n)}
    (M₂ : ∀ b, Path Λ (inpB b) → Path Λ (outB b) → Matrix (WordIdx dim (outB b)) (WordIdx dim (inpB b)) K) :
    ∀ x : A ⊕ B, Path Λ (Sum.elim inp inpB x) → Path Λ (Sum.elim out outB x) →
      Matrix (WordIdx dim (Sum.elim out outB x)) (WordIdx dim (Sum.elim inp inpB x)) K
  | .inl a => M a
  | .inr b => M₂ b

end Reflect

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : P.K →+* P.K)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Labelled frames of a set of atoms** at tuples of `k` tags Section 17: for every atom of the
set a map with code legs read at the tags in the positions `idx`, and at every pair of label paths with common end
labels the relation (E) between the strand matrix of the atom at these paths and the fibre block of the map at the
tags of the atom, through the fixed frames `W`. -/
structure AtomRelL {A : Type} {inp out : A → List (Fin n)} (S : Set A) (k : ℕ)
    (M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K)
    (W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ) where
  /-- The number of code legs of an atom. -/
  legs : A → ℕ
  /-- The positions of the tags read by the legs. -/
  idx : ∀ a, Fin (legs a) → ℕ
  idx_lt : ∀ a ∈ S, ∀ i, idx a i < k
  /-- The fibre family of the map with code legs at every point of the legs. -/
  Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ
  /-- The map with code legs. -/
  G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a)))
  G_real : ∀ a, RReal (G a)
  dec : ∀ a, LegDecomp C (G a) (G_real a).mem (Ψ a)
  /-- The relation (E) at every pair of label paths with common end labels. -/
  rel : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
    (M t a p q).map κ * wordFrame W (inp a) p =
      wordFrame W (out a) q * fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q

/-- **Labelled frames of a set of atoms and of their reflected copies** (Lemma 17.27): the reflected atom has, at two
label paths, the conjugate transpose of the strand matrix of the atom at the interchanged paths, and the adjoint map. -/
structure AtomFramesL {A : Type} {inp out : A → List (Fin n)} (S : Set A) (k : ℕ)
    (M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K)
    (W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    extends AtomRelL Φ C σ' P κ e s S k M W where
  /-- The relation (E) at the reflected atom, at every pair of label paths with common end labels. -/
  relR : ∀ t, ∀ a ∈ S, ∀ (q : Path J₀ (out a)) (p : Path J₀ (inp a)), EndsAgree q p →
    ((M t a p q)ᵀ.map σ).map κ * wordFrame W (out a) q =
      wordFrame W (inp a) p * fibreBlkΨ Φ (someL σ') (inp := out) (out := inp)
        (fun a b c => (Ψ a (tagPointAt ι e t (idx a)) b c)ᴴ) a q p

variable {Φ C σ' P κ e s σ}

/-- **The labelled state of an expression from the empty word is the frame of its output path applied to the fibre
state** (Section 17): at an exterior label and an output label
path, the labelled strand state of an expression over atoms with labelled frames is the frame of the path applied to
the labelled fibre state at that path. -/
theorem lvalB_state_frame {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRelL Φ C σ' P κ e s S k M W) {w : List (Fin n)} (E : PExpr A inp out [] w)
    (hS : ∀ a ∈ PExpr.atoms E, a ∈ S) (t : Fin k → Fin d) (x : J₀) (q : Path J₀ w)
    (j : WordIdx (strandDim (d := sd) s) w) :
    κ (lvalB (M t) E (q, j) (atLabel x, ())) = ∑ j', wordFrame W w q j j' *
      lvalB (fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a)))) E (q, j') (atLabel x, ()) := by
  classical
  let blkS : ∀ a : A, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) ℂ :=
    fun a p q => if a ∈ PExpr.atoms E then (M t a p q).map κ else 0
  let blkProgram : ∀ a : A, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (pdim Φ (someL σ')) (out a)) (WordIdx (pdim Φ (someL σ')) (inp a)) ℂ :=
    fun a p q => if a ∈ PExpr.atoms E then
      fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a))) a p q else 0
  have hW : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      blkS a p q * wordFrame W (inp a) p = wordFrame W (out a) q * blkProgram a p q := by
    intro a p q h0 h1
    by_cases ha : a ∈ PExpr.atoms E
    · simp only [blkS, blkProgram, ha, ↓reduceIte]
      exact R.rel t a (hS a ha) p q ⟨h0, h1⟩
    · simp [blkS, blkProgram, ha]
  have hS' : lvalB (fun a p q => (M t a p q).map κ) E = lvalB blkS E :=
    lvalB_congr_ends E fun a ha p q _ _ => by simp only [blkS, ha, ↓reduceIte]
  have hP' : lvalB blkProgram E = lvalB (fibreBlkΨ Φ (someL σ') (fun a => R.Ψ a (tagPointAt ι e t (R.idx a)))) E :=
    lvalB_congr_ends E fun a ha p q _ _ => by simp only [blkProgram, ha, ↓reduceIte]
  have h := lvalB_frame W hW E (atLabel x) q j ()
  simp only [wordFrame, Fintype.sum_unique, Matrix.one_apply_eq, mul_one] at h
  rw [← hP', ← h, ← hS', lvalB_map κ (M t) E, Matrix.map_apply]

/-! ## Reflected copies -/

/-- **Labelled frames of the atoms with their reflected copies** from labelled frames with reflections: the reflected
copy has the adjoint map with the legs bent back. -/
def AtomFramesL.reflect {O : CodeOps F} (hO : OpsLiteral C O) {A : Type} {inp out : A → List (Fin n)}
    {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (F : AtomFramesL Φ C σ' P κ e s σ S k M W) :
    AtomRelL Φ C σ' P κ e s (inp := inpR inp out) (out := outR inp out) (reflSet S) k
      (fun t => matRL σ (M t)) W where
  legs := Sum.elim F.legs F.legs
  idx x := match x with
    | .inl a => F.idx a
    | .inr a => F.idx a
  idx_lt x hx := match x, hx with
    | .inl a, ha => F.idx_lt a ha
    | .inr a, ha => F.idx_lt a ha
  Ψ x := match x with
    | .inl a => F.Ψ a
    | .inr a => fun j b c => (F.Ψ a j b c)ᴴ
  G x := match x with
    | .inl a => F.G a
    | .inr a => (legDecomp_reflect (C := C) hO (F.G_real a) (F.dec a)).choose
  G_real x := match x with
    | .inl a => F.G_real a
    | .inr a => (legDecomp_reflect (C := C) hO (F.G_real a) (F.dec a)).choose_spec.choose
  dec x := match x with
    | .inl a => F.dec a
    | .inr a => (legDecomp_reflect (C := C) hO (F.G_real a) (F.dec a)).choose_spec.choose_spec
  rel t x hx := match x, hx with
    | .inl a, ha => F.rel t a ha
    | .inr a, ha => F.relR t a ha

/-! ## Sums -/

/-- **Labelled frames of the atoms of two sets** over the sum of the atoms. -/
def AtomRelL.sum {A B : Type} {inpA outA : A → List (Fin n)} {inpB outB : B → List (Fin n)}
    {S₁ : Set A} {S₂ : Set B} {k : ℕ}
    {M₁ : (Fin k → Fin d) → ∀ a, Path J₀ (inpA a) → Path J₀ (outA a) →
      Matrix (WordIdx (strandDim (d := sd) s) (outA a)) (WordIdx (strandDim (d := sd) s) (inpA a)) P.K}
    {M₂ : (Fin k → Fin d) → ∀ b, Path J₀ (inpB b) → Path J₀ (outB b) →
      Matrix (WordIdx (strandDim (d := sd) s) (outB b)) (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R₁ : AtomRelL Φ C σ' P κ e s S₁ k M₁ W) (R₂ : AtomRelL Φ C σ' P κ e s S₂ k M₂ W) :
    AtomRelL Φ C σ' P κ e s (inp := Sum.elim inpA inpB) (out := Sum.elim outA outB) (sumSet S₁ S₂) k
      (fun t => sumMatL (M₁ t) (M₂ t)) W where
  legs := Sum.elim R₁.legs R₂.legs
  idx x := match x with
    | .inl a => R₁.idx a
    | .inr b => R₂.idx b
  idx_lt x hx := match x, hx with
    | .inl a, ha => R₁.idx_lt a ha
    | .inr b, hb => R₂.idx_lt b hb
  Ψ x := match x with
    | .inl a => R₁.Ψ a
    | .inr b => R₂.Ψ b
  G x := match x with
    | .inl a => R₁.G a
    | .inr b => R₂.G b
  G_real x := match x with
    | .inl a => R₁.G_real a
    | .inr b => R₂.G_real b
  dec x := match x with
    | .inl a => R₁.dec a
    | .inr b => R₂.dec b
  rel t x hx := match x, hx with
    | .inl a, ha => R₁.rel t a ha
    | .inr b, hb => R₂.rel t b hb

/-- **Labelled frames with reflections of the atoms of two sets** over the sum of the atoms. -/
def AtomFramesL.sum {A B : Type} {inpA outA : A → List (Fin n)} {inpB outB : B → List (Fin n)}
    {S₁ : Set A} {S₂ : Set B} {k : ℕ}
    {M₁ : (Fin k → Fin d) → ∀ a, Path J₀ (inpA a) → Path J₀ (outA a) →
      Matrix (WordIdx (strandDim (d := sd) s) (outA a)) (WordIdx (strandDim (d := sd) s) (inpA a)) P.K}
    {M₂ : (Fin k → Fin d) → ∀ b, Path J₀ (inpB b) → Path J₀ (outB b) →
      Matrix (WordIdx (strandDim (d := sd) s) (outB b)) (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (F₁ : AtomFramesL Φ C σ' P κ e s σ S₁ k M₁ W) (F₂ : AtomFramesL Φ C σ' P κ e s σ S₂ k M₂ W) :
    AtomFramesL Φ C σ' P κ e s σ (inp := Sum.elim inpA inpB) (out := Sum.elim outA outB) (sumSet S₁ S₂) k
      (fun t => sumMatL (M₁ t) (M₂ t)) W where
  toAtomRelL := F₁.toAtomRelL.sum F₂.toAtomRelL
  relR t x hx := match x, hx with
    | .inl a, ha => F₁.relR t a ha
    | .inr b, hb => F₂.relR t b hb

/-! ## Gluing frames of members -/

section Glue

variable {A : Type} {inp out : A → List (Fin n)} {k : ℕ}
  {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
    Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
  {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}

/-- **Labelled frames of a subset** from labelled frames of a set. -/
def AtomRelL.mono {S S' : Set A} (hS : S ⊆ S') (R : AtomRelL Φ C σ' P κ e s S' k M W) :
    AtomRelL Φ C σ' P κ e s S k M W where
  legs := R.legs
  idx := R.idx
  idx_lt a ha := R.idx_lt a (hS ha)
  Ψ := R.Ψ
  G := R.G
  G_real := R.G_real
  dec := R.dec
  rel t a ha := R.rel t a (hS ha)

/-- **Labelled frames with reflections of a subset** from labelled frames with reflections of a set. -/
def AtomFramesL.mono {S S' : Set A} (hS : S ⊆ S') (F : AtomFramesL Φ C σ' P κ e s σ S' k M W) :
    AtomFramesL Φ C σ' P κ e s σ S k M W where
  toAtomRelL := F.toAtomRelL.mono hS
  relR t a ha := F.relR t a (hS ha)

/-- **Labelled frames with reflections of the empty set of atoms**, carried by maps with code legs of all atoms. -/
def AtomFramesL.empty (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a)) :
    AtomFramesL Φ C σ' P κ e s σ (∅ : Set A) k M W where
  legs := legs
  idx := idx
  idx_lt _ ha := absurd ha (Set.notMem_empty _)
  Ψ := Ψ
  G := G
  G_real := hG
  dec := hdec
  rel _ _ ha := absurd ha (Set.notMem_empty _)
  relR _ _ ha := absurd ha (Set.notMem_empty _)

/-- **Labelled frames with reflections of a set of atoms from labelled frames of each atom within it.** -/
def AtomFramesL.ofEachIn (S : Set A) (Fa : ∀ a : A, AtomFramesL Φ C σ' P κ e s σ ({a} ∩ S) k M W) :
    AtomFramesL Φ C σ' P κ e s σ S k M W where
  legs a := (Fa a).legs a
  idx a := (Fa a).idx a
  idx_lt a ha := (Fa a).idx_lt a ⟨rfl, ha⟩
  Ψ a := (Fa a).Ψ a
  G a := (Fa a).G a
  G_real a := (Fa a).G_real a
  dec a := (Fa a).dec a
  rel t a ha p q h := by
    rw [(Fa a).rel t a ⟨rfl, ha⟩ p q h]
    congr 1
  relR t a ha q p h := by
    rw [(Fa a).relR t a ⟨rfl, ha⟩ q p h]
    congr 1

open Classical in
/-- **Labelled frames with reflections of a set of atoms from labelled frames of each of its members**, the atoms
outside the set carried by labelled frames of the empty set. -/
def AtomFramesL.ofMem (S : Set A) (E : AtomFramesL Φ C σ' P κ e s σ (∅ : Set A) k M W)
    (Fa : ∀ a ∈ S, AtomFramesL Φ C σ' P κ e s σ {a} k M W) : AtomFramesL Φ C σ' P κ e s σ S k M W :=
  AtomFramesL.ofEachIn S fun a =>
    if h : a ∈ S then (Fa a h).mono Set.inter_subset_left
    else E.mono fun _ hb => absurd (show a ∈ S from (Set.mem_singleton_iff.1 hb.1) ▸ hb.2) h

end Glue

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
