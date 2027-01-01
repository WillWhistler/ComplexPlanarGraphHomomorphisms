module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LocalReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# Frames of atoms and their reflected copies

See Lemmas 17.27 and 17.26 and Theorem 17.23.

**Frames of a set of atoms** (`AtomRel`): fixed frames on the letters, and for every atom of the set a map with
code legs read at tags of the atom and a family of blocks keeping the end labels, such that the strand matrix of
the atom at every tuple of tags is related by the frames to the blocks (the relation (E)), and the blocks at common
end labels are the fibre blocks of the map at the tags of the atom. **Frames with reflections** (`AtomFrames`) carry
the same for the reflected atoms, with the adjoint maps.

Every closed expression over a set with frames has, read at tuples of tags, a fibre reading as its value
(`value_mem_of_rel`). Frames with reflections give frames of the atoms with their reflected copies
(`AtomFrames.reflect`); frames of two sets give frames of their sum (`AtomRel.sum`, `AtomFrames.sum`); frames at
tuples of `n` tags give frames of two copies of the atoms at tuples of `n + n` tags, the first copy reading the
first half and the second copy the second half (`AtomRel.copies`, `AtomFrames.copies`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) (σ : P.K →+* P.K)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Frames of a set of atoms** at tuples of `k` tags Lemma 17.26: for every atom of the set a map with
code legs read at the tags in the positions `idx`, and blocks keeping the end labels, related to the strand
matrices by the fixed frames `W` (the relation (E)) and equal at common end labels to the fibre blocks of the map
at the tags. -/
structure AtomRel {A : Type} {inp out : A → List (Fin n)} (S : Set A) (k : ℕ)
    (M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K)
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
  /-- The blocks of an atom at a tuple of tags. -/
  blk : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
    Matrix (WordIdx (pdim Φ (someL σ')) (out a)) (WordIdx (pdim Φ (someL σ')) (inp a)) ℂ
  rel : ∀ t, ∀ a ∈ S, ∀ p, (M t a).map κ * wordFrame W (inp a) p = ∑ q, wordFrame W (out a) q * blk t a p q
  ends : ∀ t, ∀ a ∈ S, ∀ p q j i, blk t a p q j i ≠ 0 → q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _)
  fibre : ∀ t, ∀ a ∈ S, ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    blk t a p q = fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q

/-- **Frames of a set of atoms and of their reflected copies** (Lemma 17.27): the reflected atom has the
conjugate transpose strand matrix and the adjoint map; its blocks are related to it by the same frames. -/
structure AtomFrames {A : Type} {inp out : A → List (Fin n)} (S : Set A) (k : ℕ)
    (M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K)
    (W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    extends AtomRel Φ C σ' P κ e s S k M W where
  /-- The blocks of a reflected atom at a tuple of tags. -/
  blkR : (Fin k → Fin d) → ∀ a, Path J₀ (out a) → Path J₀ (inp a) →
    Matrix (WordIdx (pdim Φ (someL σ')) (inp a)) (WordIdx (pdim Φ (someL σ')) (out a)) ℂ
  relR : ∀ t, ∀ a ∈ S, ∀ q, ((M t a)ᵀ.map σ).map κ * wordFrame W (out a) q =
    ∑ p, wordFrame W (inp a) p * blkR t a q p
  endsR : ∀ t, ∀ a ∈ S, ∀ q p j i, blkR t a q p j i ≠ 0 → p 0 = q 0 ∧ p (Fin.last _) = q (Fin.last _)
  fibreR : ∀ t, ∀ a ∈ S, ∀ q p, p 0 = q 0 → p (Fin.last _) = q (Fin.last _) →
    blkR t a q p = fibreBlkΨ Φ (someL σ') (inp := out) (out := inp)
      (fun a b c => (Ψ a (tagPointAt ι e t (idx a)) b c)ᴴ) a q p

variable {Φ C σ' P κ e s σ}

/-! ## Reflected copies -/

/-- The set of a sum type that is `S₁` on the left summand and `S₂` on the right. -/
def sumSet {A B : Type} (S₁ : Set A) (S₂ : Set B) : Set (A ⊕ B) := {x | Sum.elim (· ∈ S₁) (· ∈ S₂) x}

/-- The atoms with their reflected copies over a set: both copies of the atoms of the set. -/
def reflSet {A : Type} (S : Set A) : Set (A ⊕ A) := sumSet S S

/-- **Frames of the atoms with their reflected copies** from frames with reflections: the reflected copy has the
adjoint map with the legs bent back. -/
def AtomFrames.reflect {O : CodeOps F} (hO : OpsLiteral C O) {A : Type} {inp out : A → List (Fin n)}
    {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (F : AtomFrames Φ C σ' P κ e s σ S k M W) :
    AtomRel Φ C σ' P κ e s (inp := inpR inp out) (out := outR inp out) (reflSet S) k
      (fun t => matR (strandDim (d := sd) s) σ (M t)) W where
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
  blk t x := match x with
    | .inl a => F.blk t a
    | .inr a => F.blkR t a
  rel t x hx := match x, hx with
    | .inl a, ha => F.rel t a ha
    | .inr a, ha => F.relR t a ha
  ends t x hx := match x, hx with
    | .inl a, ha => F.ends t a ha
    | .inr a, ha => F.endsR t a ha
  fibre t x hx := match x, hx with
    | .inl a, ha => F.fibre t a ha
    | .inr a, ha => F.fibreR t a ha

/-! ## Sums -/

/-- The matrices of the atoms of a sum. -/
def sumMat {A B : Type} {inpA outA : A → List (Fin n)} {inpB outB : B → List (Fin n)} {dim : Fin n → ℕ}
    {K : Type} (M₁ : ∀ a, Matrix (WordIdx dim (outA a)) (WordIdx dim (inpA a)) K)
    (M₂ : ∀ b, Matrix (WordIdx dim (outB b)) (WordIdx dim (inpB b)) K) :
    ∀ x : A ⊕ B, Matrix (WordIdx dim (Sum.elim outA outB x)) (WordIdx dim (Sum.elim inpA inpB x)) K
  | .inl a => M₁ a
  | .inr b => M₂ b

/-- **Frames of the atoms of two sets** over the sum of the atoms. -/
def AtomRel.sum {A B : Type} {inpA outA : A → List (Fin n)} {inpB outB : B → List (Fin n)}
    {S₁ : Set A} {S₂ : Set B} {k : ℕ}
    {M₁ : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (outA a))
      (WordIdx (strandDim (d := sd) s) (inpA a)) P.K}
    {M₂ : (Fin k → Fin d) → ∀ b, Matrix (WordIdx (strandDim (d := sd) s) (outB b))
      (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R₁ : AtomRel Φ C σ' P κ e s S₁ k M₁ W) (R₂ : AtomRel Φ C σ' P κ e s S₂ k M₂ W) :
    AtomRel Φ C σ' P κ e s (inp := Sum.elim inpA inpB) (out := Sum.elim outA outB) (sumSet S₁ S₂) k
      (fun t => sumMat (M₁ t) (M₂ t)) W where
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
  blk t x := match x with
    | .inl a => R₁.blk t a
    | .inr b => R₂.blk t b
  rel t x hx := match x, hx with
    | .inl a, ha => R₁.rel t a ha
    | .inr b, hb => R₂.rel t b hb
  ends t x hx := match x, hx with
    | .inl a, ha => R₁.ends t a ha
    | .inr b, hb => R₂.ends t b hb
  fibre t x hx := match x, hx with
    | .inl a, ha => R₁.fibre t a ha
    | .inr b, hb => R₂.fibre t b hb

/-- **Frames with reflections of the atoms of two sets** over the sum of the atoms. -/
def AtomFrames.sum {A B : Type} {inpA outA : A → List (Fin n)} {inpB outB : B → List (Fin n)}
    {S₁ : Set A} {S₂ : Set B} {k : ℕ}
    {M₁ : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (outA a))
      (WordIdx (strandDim (d := sd) s) (inpA a)) P.K}
    {M₂ : (Fin k → Fin d) → ∀ b, Matrix (WordIdx (strandDim (d := sd) s) (outB b))
      (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (F₁ : AtomFrames Φ C σ' P κ e s σ S₁ k M₁ W) (F₂ : AtomFrames Φ C σ' P κ e s σ S₂ k M₂ W) :
    AtomFrames Φ C σ' P κ e s σ (inp := Sum.elim inpA inpB) (out := Sum.elim outA outB) (sumSet S₁ S₂) k
      (fun t => sumMat (M₁ t) (M₂ t)) W where
  toAtomRel := F₁.toAtomRel.sum F₂.toAtomRel
  blkR t x := match x with
    | .inl a => F₁.blkR t a
    | .inr b => F₂.blkR t b
  relR t x hx := match x, hx with
    | .inl a, ha => F₁.relR t a ha
    | .inr b, hb => F₂.relR t b hb
  endsR t x hx := match x, hx with
    | .inl a, ha => F₁.endsR t a ha
    | .inr b, hb => F₂.endsR t b hb
  fibreR t x hx := match x, hx with
    | .inl a, ha => F₁.fibreR t a ha
    | .inr b, hb => F₂.fibreR t b hb

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
