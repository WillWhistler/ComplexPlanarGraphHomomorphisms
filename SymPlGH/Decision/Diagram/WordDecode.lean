module

public import SymPlGH.Decision.Diagram.Decode
public import SymPlGH.Decision.Spaces.Words.WordLemma

/-!
# Decoded readings of generated maps on words

See Section 43. Words in letters `L` are encoded recursively:
the empty word by `η`, a letter by its encoding `j a`, a tensor product by the balanced Kronecker
encoding (`wenc`; literal sizes `wsize`). If the unitors of the letters and of the empty word
intertwine with identities (the decoded unitor identities), then all associators and unitors do
(`lunitor_intw`, `runitor_intw`, `Intw.assoc_p`), and **every map generated from intertwining
generators intertwines with some literal matrix** (`generated_intw`). Together with the closure
lemmas of `Decode`, a literal expression in the generators is the decoded reading of the
generated map with the same expression.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d) {L : Type} (Dl : L → C) (nL : L → ℕ)
  (jL : L → FM) (η : FM)

/-- The literal size of a word. -/
def wsize : Word L → ℕ
  | .empty => 1
  | .letter a => nL a
  | .tensor X Y => wsize X * wsize Y

/-- The encoding of a word: `η` on the empty word, `j a` on a letter, the balanced Kronecker
encoding on a tensor product. -/
def wenc : Word L → FM
  | .empty => η
  | .letter a => jL a
  | .tensor X Y => tensorEnc r (real Dl X) (real Dl Y) (wsize nL X) (wsize nL Y) (wenc X) (wenc Y)

/-- The base data of a word encoding: the letter and unit encodings are fixed by the projections,
and the decoded unitor identities hold at the letters and at the empty word. -/
structure WordEnc : Prop where
  boxed_unit : Boxed (r.osz (𝟙_ C)) 1 η
  fix_unit : fmul (r.osz (𝟙_ C)) (r.osz (𝟙_ C)) 1 (r.fP (r.ol (𝟙_ C))) η = η
  boxed_letter : ∀ a, Boxed (r.osz (Dl a)) (nL a) (jL a)
  fix_letter : ∀ a, fmul (r.osz (Dl a)) (r.osz (Dl a)) (nL a) (r.fP (r.ol (Dl a))) (jL a) = jL a
  lu : ∀ X : Word L, X = .empty ∨ (∃ a, X = .letter a) →
    fmul (r.osz (real Dl X)) (r.osz (𝟙_ C ⊗ real Dl X)) (1 * wsize nL X) (r.read (λ_ (real Dl X)).hom)
      (wenc r Dl nL jL η (.tensor .empty X)) = wenc r Dl nL jL η X
  ru : ∀ X : Word L, X = .empty ∨ (∃ a, X = .letter a) →
    fmul (r.osz (real Dl X)) (r.osz (real Dl X ⊗ 𝟙_ C)) (wsize nL X * 1) (r.read (ρ_ (real Dl X)).hom)
      (wenc r Dl nL jL η (.tensor X .empty)) = wenc r Dl nL jL η X

variable {r Dl nL jL η}

/-- Under a word encoding, the encoding of every word is boxed at its realized size by its word
    size. -/
theorem WordEnc.boxed (h : WordEnc r Dl nL jL η) :
    ∀ X : Word L, Boxed (r.osz (real Dl X)) (wsize nL X) (wenc r Dl nL jL η X)
  | .empty => h.boxed_unit
  | .letter a => h.boxed_letter a
  | .tensor X Y => by
    simp only [wenc, wsize, tensorEnc]
    exact boxed_fmul _ _ _ _ _

/-- Under a word encoding, the projection of the realized word fixes the encoding of every word. -/
theorem WordEnc.fix (h : WordEnc r Dl nL jL η) :
    ∀ X : Word L, fmul (r.osz (real Dl X)) (r.osz (real Dl X)) (wsize nL X) (r.fP (r.ol (real Dl X)))
      (wenc r Dl nL jL η X) = wenc r Dl nL jL η X
  | .empty => h.fix_unit
  | .letter a => h.fix_letter a
  | .tensor X Y => by
    simp only [wenc, wsize, tensorEnc]
    exact fProgram_fmul_fP _ _

/-- At the empty word and at letters, the left unitor intertwines the encodings with the identity. -/
theorem WordEnc.lunitor_base (h : WordEnc r Dl nL jL η) (X : Word L)
    (hX : X = .empty ∨ ∃ a, X = .letter a) :
    Intw r (1 * wsize nL X) (wsize nL X) (wenc r Dl nL jL η (.tensor .empty X))
      (wenc r Dl nL jL η X) (λ_ (real Dl X)).hom (fid (wsize nL X)) := by
  have hb : Boxed (r.osz (real Dl X)) (1 * wsize nL X) (wenc r Dl nL jL η X) := by
    rw [one_mul]; exact h.boxed X
  have := Intw.of_unitary (n := 1 * wsize nL X) (λ_ (real Dl X)).hom (λ_ (real Dl X)).inv (Iso.hom_inv_id _)
    (d.adjoint_leftUnitor _) (h.fix (.tensor .empty X)) hb (h.lu X hX)
  simpa only [one_mul] using this

/-- At the empty word and at letters, the right unitor intertwines the encodings with the identity. -/
theorem WordEnc.runitor_base (h : WordEnc r Dl nL jL η) (X : Word L)
    (hX : X = .empty ∨ ∃ a, X = .letter a) :
    Intw r (wsize nL X * 1) (wsize nL X) (wenc r Dl nL jL η (.tensor X .empty))
      (wenc r Dl nL jL η X) (ρ_ (real Dl X)).hom (fid (wsize nL X)) := by
  have hb : Boxed (r.osz (real Dl X)) (wsize nL X * 1) (wenc r Dl nL jL η X) := by
    rw [mul_one]; exact h.boxed X
  have := Intw.of_unitary (n := wsize nL X * 1) (ρ_ (real Dl X)).hom (ρ_ (real Dl X)).inv (Iso.hom_inv_id _)
    (d.adjoint_rightUnitor _) (h.fix (.tensor X .empty)) hb (h.ru X hX)
  simpa only [mul_one] using this

/-- **All left unitors intertwine with identities.** -/
theorem WordEnc.lunitor (h : WordEnc r Dl nL jL η) :
    ∀ X : Word L, Intw r (1 * wsize nL X) (wsize nL X) (wenc r Dl nL jL η (.tensor .empty X))
      (wenc r Dl nL jL η X) (λ_ (real Dl X)).hom (fid (wsize nL X))
  | .empty => h.lunitor_base _ (Or.inl rfl)
  | .letter a => h.lunitor_base _ (Or.inr ⟨a, rfl⟩)
  | .tensor Y Z => Intw.lunitor_tensor h.fix_unit (h.boxed Z) (h.fix Z) (h.lunitor Y)

/-- **All right unitors intertwine with identities.** -/
theorem WordEnc.runitor (h : WordEnc r Dl nL jL η) :
    ∀ X : Word L, Intw r (wsize nL X * 1) (wsize nL X) (wenc r Dl nL jL η (.tensor X .empty))
      (wenc r Dl nL jL η X) (ρ_ (real Dl X)).hom (fid (wsize nL X))
  | .empty => h.runitor_base _ (Or.inl rfl)
  | .letter a => h.runitor_base _ (Or.inr ⟨a, rfl⟩)
  | .tensor Y Z => Intw.runitor_tensor h.fix_unit (h.boxed Y) (h.fix Y) (h.runitor Z)

/-- **Associators intertwine with identities.** -/
theorem WordEnc.assoc (h : WordEnc r Dl nL jL η) (X Y Z : Word L) :
    Intw r (wsize nL X * wsize nL Y * wsize nL Z) (wsize nL X * (wsize nL Y * wsize nL Z))
      (wenc r Dl nL jL η (.tensor (.tensor X Y) Z)) (wenc r Dl nL jL η (.tensor X (.tensor Y Z)))
      (α_ (real Dl X) (real Dl Y) (real Dl Z)).hom (fid (wsize nL X * (wsize nL Y * wsize nL Z))) :=
  Intw.assoc_p (h.fix X) (h.fix Z)

section Generated

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {nL' : Λ ⊕ κ → ℕ} {jL' : Λ ⊕ κ → FM}

/-- **Every map generated from intertwining generators intertwines with a literal matrix**
(Lemma 43.1). -/
theorem generated_intw (h : WordEnc r (gl R D) nL' jL' η)
    {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (hG : ∀ X Y, ∀ g ∈ G X Y, ∃ t, Intw r (wsize nL' X) (wsize nL' Y) (wenc r (gl R D) nL' jL' η X)
      (wenc r (gl R D) nL' jL' η Y) g t)
    {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y} (hf : Generated d G f) :
    ∃ t, Intw r (wsize nL' X) (wsize nL' Y) (wenc r (gl R D) nL' jL' η X)
      (wenc r (gl R D) nL' jL' η Y) f t := by
  induction hf with
  | gen hg => exact hG _ _ _ hg
  | id X => exact ⟨_, Intw.idF (h.boxed X) (h.fix X)⟩
  | assoc X Y Z => exact ⟨_, h.assoc X Y Z⟩
  | leftUnitor X => exact ⟨_, h.lunitor X⟩
  | rightUnitor X => exact ⟨_, h.runitor X⟩
  | comp _ _ ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨s, hs⟩ := ihg
    exact ⟨_, ht.comp hs⟩
  | tensor _ _ ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨s, hs⟩ := ihg
    exact ⟨_, ht.tensorP hs⟩
  | adjoint _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, ht.adjoint⟩
  | zero => exact ⟨0, Intw.zero⟩
  | add _ _ ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨s, hs⟩ := ihg
    exact ⟨_, ht.add hs⟩
  | smul c _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, ht.smul c⟩

end Generated

section Literal

variable {κ Λ : Type} {R : κ → C} {D : Λ → C} (nL' : Λ ⊕ κ → ℕ)

/-- **Literal expressions** over base literal matrices between words: closed under identities,
composition, Kronecker products, adjoints, sums, scalars, zero, and the coherence maps with the
identity as literal matrix. -/
inductive LitGen (base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop) : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop
  | base {X Y t} : base X Y t → LitGen base X Y t
  | id (X) : LitGen base X X (fid (wsize nL' X))
  | comp {X Y Z t s} : LitGen base X Y t → LitGen base Y Z s →
      LitGen base X Z (fmul (wsize nL' Z) (wsize nL' Y) (wsize nL' X) s t)
  | tensor {X Y X' Y' t s} : LitGen base X Y t → LitGen base X' Y' s →
      LitGen base (.tensor X X') (.tensor Y Y')
        (fkron (wsize nL' Y) (wsize nL' X) (wsize nL' Y') (wsize nL' X') t s)
  | adjoint {X Y t} : LitGen base X Y t → LitGen base Y X (fadj (wsize nL' Y) (wsize nL' X) t)
  | zero (X Y) : LitGen base X Y 0
  | add {X Y t s} : LitGen base X Y t → LitGen base X Y s → LitGen base X Y (t + s)
  | smul {X Y t} (c : ℂ) : LitGen base X Y t → LitGen base X Y (c • t)
  | assoc (X Y Z) : LitGen base (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
      (fid (wsize nL' X * (wsize nL' Y * wsize nL' Z)))
  | lunitor (X) : LitGen base (.tensor .empty X) X (fid (wsize nL' X))
  | runitor (X) : LitGen base (.tensor X .empty) X (fid (wsize nL' X))

variable {nL'}

/-- **Every literal expression in intertwining generators is the decoded reading of a generated
map** (the literal-to-model direction; Section 43). -/
theorem exists_generated_of_lit {jL' : Λ ⊕ κ → FM} (h : WordEnc r (gl R D) nL' jL' η)
    {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
    (hbase : ∀ X Y t, base X Y t → ∃ g ∈ G X Y, Intw r (wsize nL' X) (wsize nL' Y)
      (wenc r (gl R D) nL' jL' η X) (wenc r (gl R D) nL' jL' η Y) g t)
    {X Y : Word (Λ ⊕ κ)} {t : FM} (ht : LitGen nL' base X Y t) :
    ∃ f : real (gl R D) X ⟶ real (gl R D) Y, Generated d G f ∧
      Intw r (wsize nL' X) (wsize nL' Y) (wenc r (gl R D) nL' jL' η X) (wenc r (gl R D) nL' jL' η Y) f t := by
  induction ht with
  | base hb =>
    obtain ⟨g, hg, hgi⟩ := hbase _ _ _ hb
    exact ⟨g, Generated.gen hg, hgi⟩
  | id X => exact ⟨_, Generated.id X, Intw.idF (h.boxed X) (h.fix X)⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hfi⟩ := ih₁
    obtain ⟨g, hg, hgi⟩ := ih₂
    exact ⟨f ≫ g, Generated.comp hf hg, hfi.comp hgi⟩
  | tensor _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hfi⟩ := ih₁
    obtain ⟨g, hg, hgi⟩ := ih₂
    exact ⟨f ⊗ₘ g, Generated.tensor hf hg, hfi.tensorP hgi⟩
  | adjoint _ ih =>
    obtain ⟨f, hf, hfi⟩ := ih
    exact ⟨_, Generated.adjoint hf, hfi.adjoint⟩
  | zero X Y => exact ⟨0, Generated.zero, Intw.zero⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hfi⟩ := ih₁
    obtain ⟨g, hg, hgi⟩ := ih₂
    exact ⟨f + g, Generated.add hf hg, hfi.add hgi⟩
  | smul c _ ih =>
    obtain ⟨f, hf, hfi⟩ := ih
    exact ⟨c • f, Generated.smul c hf, hfi.smul c⟩
  | assoc X Y Z => exact ⟨_, Generated.assoc X Y Z, h.assoc X Y Z⟩
  | lunitor X =>
    have := h.lunitor X
    exact ⟨_, Generated.leftUnitor X, this⟩
  | runitor X =>
    have := h.runitor X
    exact ⟨_, Generated.rightUnitor X, this⟩

/-- Reading the literal matrix back with a left inverse of the target encoding. -/
theorem Intw.decode_left {X Y : C} {nX nY : ℕ} {JX JY : FM} {f : X ⟶ Y} {t M : FM}
    (hf : Intw r nX nY JX JY f t) (hM : fmul nY (r.osz Y) nY M JY = fid nY) :
    fmul nY (r.osz Y) nX M (fmul (r.osz Y) (r.osz X) nX (r.read f) JX) = t := by
  rw [hf.2.1, ← fmul_assoc, hM, fmul_fid_left hf.1]

end Literal

end SymPlGH.Decision.Diagram
