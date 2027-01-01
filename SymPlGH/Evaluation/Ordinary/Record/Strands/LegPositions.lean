module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderLetters
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PassOfList

/-!
# The controlled projectors at a position of a word

See Lemmas 17.27 and 17.24.

A generated map with one code leg on the right of its output **decomposes at the opened points** (`RLeg`) when its
fibre sends a vector to the sum over the opened points of the joined vectors of its components there and the point at
the right label. A map with its code leg on the left followed by a literal passage of the code past its output
decomposes with its components along the opened points (`rLeg_pass`), and the components are unique (`RLeg.unique`).
A generated map before it, or after its other leg, composes with the components (`rLeg_mul`, `rLeg_kron_one`).

On a word `X ⊗ W`, the identity of `X` beside a decomposed map on `W` decomposes with the identity beside the
components (`consR`, `rLeg_consR`), and a decomposed map on `X` whose code then passes `W` literally decomposes with
the components beside the identity (`consL`, `rLeg_consL`). So the controlled projector of the letter at one position
of a word, with its code leg routed to the right end of the word (`legAt`), decomposes with the operator at that
position read on the fibre (`shapeAt`, `rLeg_legAt`). A generated map interchanging two such placements, on its input
and on its output, commutes at every opened point with the operators they decompose into (`comm_of_legLaw`).

In Kronecker coordinates an operator by position equal to the identity off one position is, on the fibre at a pair of
outer labels, the same operator at that position, its blocks on the letter read through the letter columns
(`kronAt_cons_conj`, `kronAt_conj_posOp_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record LabelProp
open scoped Kronecker BigOperators

section Shape

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The relative tensor product of two families sends a joined vector to the joined vector of the images.** -/
theorem relKron_mulVec_relTensorVec {X Y X' Y' : Word L} (A : ∀ a b, Matrix (Φ.Idx X' a b) (Φ.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (Φ.Idx Y' a b) (Φ.Idx Y a b) ℂ) {a c : J₀} (b : J₀) (x : Φ.Idx X a b → ℂ)
    (y : Φ.Idx Y b c → ℂ) :
    relKron Φ A B a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b x y =
      relTensorVec (I₁ := fun m => Φ.Idx X' a m) (I₂ := fun m => Φ.Idx Y' m c) b (A a b *ᵥ x) (B b c *ᵥ y) := by
  funext ⟨b', i', j'⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · by_cases h : b' = b
    · subst h
      simp only [relKron, blockDiagonal'_apply_eq, relTensorVec, dite_true, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    · simp only [relKron, blockDiagonal'_apply_ne _ _ _ h, zero_mul, Finset.sum_const_zero, relTensorVec, h,
        dite_false]
  · intro b'' _ hb
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [relTensorVec, hb, dite_false, mul_zero]
  · simp

/-- An operator conjugated by `J` acts on a joined vector through `J`. -/
theorem J_conj_mulVec (X Y : Word L) (a c : J₀) (K : Matrix (RelIdx Φ X Y a c) (RelIdx Φ X Y a c) ℂ)
    (v : RelIdx Φ X Y a c → ℂ) :
    (Φ.J X Y a c * K * (Φ.J X Y a c)ᴴ) *ᵥ (Φ.J X Y a c *ᵥ v) = Φ.J X Y a c *ᵥ (K *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (Φ.j_unitary X Y a c).1, Matrix.mul_one, ← Matrix.mulVec_mulVec]

variable {n : ℕ} (σ : Fin n → L)

/-- **An operator at one position of a word, on the fibre** (Lemma 17.27): from blocks `H x` on the letters, at the
head the blocks of the head letter beside the identity of the rest of the word, further on the identity of the head
letter beside the operator on the rest, joined by `J`. -/
def shapeAt (H : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (u : List (Fin n)), ℕ → ∀ a c : J₀, Matrix (Φ.Idx (ofList σ u) a c) (Φ.Idx (ofList σ u) a c) ℂ
  | [], _, _, _ => 1
  | x :: u, 0, a, c => Φ.J (.letter (σ x)) (ofList σ u) a c *
      relKron Φ (H x) (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c *
      (Φ.J (.letter (σ x)) (ofList σ u) a c)ᴴ
  | x :: u, m + 1, a, c => Φ.J (.letter (σ x)) (ofList σ u) a c *
      relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ))
        (shapeAt H u m) a c * (Φ.J (.letter (σ x)) (ofList σ u) a c)ᴴ

/-- The operator at a position of a word depends only on the blocks of the letter at that position. -/
theorem shapeAt_congr
    (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) :
    ∀ (u : List (Fin n)) (m : ℕ) (hm : m < u.length), H u[m] = H' u[m] → shapeAt Φ σ H u m = shapeAt Φ σ H' u m
  | [], _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | x :: u, 0, _, h => by
    funext a c
    simp only [shapeAt]
    rw [show H x = H' x from h]
  | x :: u, m + 1, hm, h => by
    funext a c
    simp only [shapeAt]
    rw [shapeAt_congr H H' u m (by simp only [List.length_cons] at hm; omega) h]

/-- The block of an operator on the coordinates of a letter between two pairs of labels, read through the letter
columns, is its entry at the numbered coordinates. -/
theorem letterCol_conj_apply (x : Fin n) (a b a' b' : J₀) (R : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (i : Φ.Idx (.letter (σ x)) a b) (i' : Φ.Idx (.letter (σ x)) a' b') :
    ((letterCol Φ σ x a b)ᴴ * R * letterCol Φ σ x a' b') i i' =
      R (totEquiv Φ σ x ⟨(a, b), i⟩) (totEquiv Φ σ x ⟨(a', b'), i'⟩) := by
  simp [Matrix.mul_apply, letterCol]

/-- A block on the fibre of a letter, placed on the coordinates of the letter by its letter columns, has its entries at
the numbered coordinates of the block. -/
theorem letterCol_mul_conj_apply (x : Fin n) (a b : J₀)
    (Dm : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) (i i' : Φ.Idx (.letter (σ x)) a b) :
    (letterCol Φ σ x a b * Dm * (letterCol Φ σ x a b)ᴴ) (totEquiv Φ σ x ⟨(a, b), i⟩)
      (totEquiv Φ σ x ⟨(a, b), i'⟩) = Dm i i' := by
  simp [Matrix.mul_apply, letterCol]

/-- The identity read through the letter columns at a pair of labels is the identity. -/
theorem letterCol_conj_one (x : Fin n) (a b : J₀) :
    (letterCol Φ σ x a b)ᴴ * (1 : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) * letterCol Φ σ x a b = 1 := by
  ext i i'
  rw [letterCol_conj_apply]
  simp [Matrix.one_apply]

/-- **An operator by position in Kronecker coordinates of `x :: w`, product of one on the letter and one on the rest,
on the fibre at a pair of outer labels**: the blocks of the first on the letter, read through the letter columns,
beside the second on the fibres of the rest, joined by `J`, when the first keeps the labels. -/
theorem kronAt_cons_conj (x : Fin n) (w : List (Fin n)) (R : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hR : ∀ s s', R s s' ≠ 0 → LabelProp.coordLabels Φ σ x s = LabelProp.coordLabels Φ σ x s')
    (Z : Matrix (WordIdx (pdim Φ σ) w) (WordIdx (pdim Φ σ) w) ℂ) (a c : J₀) :
    (kronAt Φ σ (x :: w) a c)ᴴ * (R ⊗ₖ Z) * kronAt Φ σ (x :: w) a c =
      Φ.J (.letter (σ x)) (ofList σ w) a c *
        relKron Φ (fun a b => (letterCol Φ σ x a b)ᴴ * R * letterCol Φ σ x a b)
          (fun b c => (kronAt Φ σ w b c)ᴴ * Z * kronAt Φ σ w b c) a c *
        (Φ.J (.letter (σ x)) (ofList σ w) a c)ᴴ := by
  rw [kronAt_cons]
  set KR : Matrix (WordIdx (pdim Φ σ) (x :: w)) (RelIdx Φ (.letter (σ x)) (ofList σ w) a c) ℂ :=
    Matrix.of fun s r => kronRel Φ σ x w s ⟨(a, c), r⟩ with hKR
  have hsplit : ∀ (b b' : J₀) (p : Φ.Idx (.letter (σ x)) a b × Φ.Idx (ofList σ w) b c)
      (p' : Φ.Idx (.letter (σ x)) a b' × Φ.Idx (ofList σ w) b' c),
      (KRᴴ * (R ⊗ₖ Z) * KR) ⟨b, p⟩ ⟨b', p'⟩ =
        ((letterCol Φ σ x a b)ᴴ * R * letterCol Φ σ x a b') p.1 p'.1 *
          ((kronAt Φ σ w b c)ᴴ * Z * kronAt Φ σ w b' c) p.2 p'.2 := by
    intro b b' p p'
    have e : (KRᴴ * (R ⊗ₖ Z) * KR) ⟨b, p⟩ ⟨b', p'⟩ =
        ((letterCol Φ σ x a b ⊗ₖ kronAt Φ σ w b c)ᴴ * (R ⊗ₖ Z) *
          (letterCol Φ σ x a b' ⊗ₖ kronAt Φ σ w b' c)) p p' := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [e, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.kroneckerMap_apply]
  have key : KRᴴ * (R ⊗ₖ Z) * KR = relKron Φ (fun a b => (letterCol Φ σ x a b)ᴴ * R * letterCol Φ σ x a b)
      (fun b c => (kronAt Φ σ w b c)ᴴ * Z * kronAt Φ σ w b c) a c := by
    ext ⟨b, p⟩ ⟨b', p'⟩
    rw [hsplit]
    by_cases hb : b = b'
    · subst hb
      simp only [relKron, blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
    · rw [relKron, blockDiagonal'_apply_ne _ _ _ hb, letterCol_conj_apply]
      have h0 : R (totEquiv Φ σ x ⟨(a, b), p.1⟩) (totEquiv Φ σ x ⟨(a, b'), p'.1⟩) = 0 := by
        by_contra hne
        have e := hR _ _ hne
        rw [LabelProp.coordLabels_totEquiv, LabelProp.coordLabels_totEquiv] at e
        exact hb (congrArg Prod.snd e)
      rw [h0, zero_mul]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← key]
  simp only [Matrix.mul_assoc]

/-- **The operator by position equal to `P` at the position `m` and to the identity elsewhere, on the fibre at a pair of
outer labels**, is the operator at that position with the blocks of `P` on the letter read through the letter columns,
when `P` keeps the labels. -/
theorem kronAt_conj_posOp_single (P : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hP : ∀ x s s', P x s s' ≠ 0 → LabelProp.coordLabels Φ σ x s = LabelProp.coordLabels Φ σ x s') :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
      (kronAt Φ σ u a c)ᴴ * posOp u (PosFam.single m P) * kronAt Φ σ u a c =
        shapeAt Φ σ (fun x a b => (letterCol Φ σ x a b)ᴴ * P x * letterCol Φ σ x a b) u m a c
  | [], _, a, c => by
    show (kronAt Φ σ [] a c)ᴴ * 1 * kronAt Φ σ [] a c = 1
    rw [Matrix.mul_one, LabelProp.kronAt_gram]
  | x :: u, 0, a, c => by
    have hsh : PosFam.shift 1 (PosFam.single 0 P) = (1 : PosFam (pdim Φ σ)) := by
      funext k
      simp [PosFam.shift, PosFam.single]
    have h1 : posOp (x :: u) (PosFam.single 0 P) = P x ⊗ₖ (1 : Matrix (WordIdx (pdim Φ σ) u) _ ℂ) := by
      show (PosFam.single 0 P) 0 x ⊗ₖ posOp u (PosFam.shift 1 (PosFam.single 0 P)) = _
      rw [hsh, posOp_one]
      simp [PosFam.single]
    rw [h1, kronAt_cons_conj Φ σ x u (P x) (hP x) 1 a c]
    simp only [shapeAt, Matrix.mul_one, LabelProp.kronAt_gram]
  | x :: u, m + 1, a, c => by
    have hsh : PosFam.shift 1 (PosFam.single (m + 1) P) = PosFam.single m P := by
      funext k
      simp [PosFam.shift, PosFam.single]
    have h1 : posOp (x :: u) (PosFam.single (m + 1) P) =
        (1 : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) ⊗ₖ posOp u (PosFam.single m P) := by
      show (PosFam.single (m + 1) P) 0 x ⊗ₖ posOp u (PosFam.shift 1 (PosFam.single (m + 1) P)) = _
      rw [hsh]
      simp [PosFam.single]
    have h1R : ∀ s s', (1 : Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) s s' ≠ 0 →
        LabelProp.coordLabels Φ σ x s = LabelProp.coordLabels Φ σ x s' := by
      intro s s' h
      by_cases e : s = s'
      · rw [e]
      · exact absurd (Matrix.one_apply_ne e) h
    rw [h1, kronAt_cons_conj Φ σ x u 1 h1R _ a c]
    simp only [shapeAt, letterCol_conj_one]
    have e : (fun b c' => (kronAt Φ σ u b c')ᴴ * posOp u (PosFam.single m P) * kronAt Φ σ u b c') =
        shapeAt Φ σ (fun x a b => (letterCol Φ σ x a b)ᴴ * P x * letterCol Φ σ x a b) u m :=
      funext fun b => funext fun c' => kronAt_conj_posOp_single P hP u m b c'
    rw [e]

end Shape

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Legs

variable (C : CodeFibre Φ D)

/-- **A map with one code leg on the right decomposes at the opened points** with the families `Ψ i`: its fibre sends
a vector to the sum over the opened points of the joined vectors of its image by `Ψ i` and the point `i` at the right
label. -/
def RLeg {X Y : Word (Option ι)} (M : F.homSpan X (.tensor Y codeLetter))
    (Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ) : Prop :=
  ∀ (a c : J₀) (ξ : Φ.Idx X a c → ℂ), Φ.map M a c *ᵥ ξ =
    ∑ i, Φ.J Y codeLetter a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
      (I₂ := fun b => Φ.Idx codeLetter b c) c (Ψ i a c *ᵥ ξ) (C.pv c i)

/-- The component along an opened point, at the right label, of a vector of the fibre of `Y ⊗ κ`. -/
def rightComp {Y : Word (Option ι)} (a c : J₀) (i : Fin D) (v : Φ.Idx (.tensor Y codeLetter) a c → ℂ) :
    Φ.Idx Y a c → ℂ :=
  fun y => ∑ k, star (C.pv c i k) * ((Φ.J Y codeLetter a c)ᴴ *ᵥ v) ⟨c, (y, k)⟩

variable {C}

/-- The right component of a joined vector. -/
theorem rightComp_joined {Y : Word (Option ι)} (a c : J₀) (i j : Fin D) (η : Φ.Idx Y a c → ℂ) :
    rightComp C a c i (Φ.J Y codeLetter a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b)
      (I₂ := fun b => Φ.Idx codeLetter b c) c η (C.pv c j)) = (if i = j then (1 : ℂ) else 0) • η := by
  funext y
  simp only [rightComp, Matrix.mulVec_mulVec, (Φ.j_unitary Y codeLetter a c).1, Matrix.one_mulVec, relTensorVec,
    dite_true, Pi.smul_apply, smul_eq_mul]
  rw [← C.pv_orthonormal c i j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The right component is additive over finite sums. -/
theorem rightComp_sum {Y : Word (Option ι)} (a c : J₀) (i : Fin D) {κ : Type} (s : Finset κ)
    (v : κ → Φ.Idx (.tensor Y codeLetter) a c → ℂ) :
    rightComp C a c i (∑ j ∈ s, v j) = ∑ j ∈ s, rightComp C a c i (v j) := by
  funext y
  simp only [rightComp, Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **The components of a decomposition are read off the fibre** along the opened points. -/
theorem RLeg.rightComp_eq {X Y : Word (Option ι)} {M : F.homSpan X (.tensor Y codeLetter)}
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ} (h : RLeg C M Ψ) (i : Fin D) (a c : J₀)
    (ξ : Φ.Idx X a c → ℂ) : rightComp C a c i (Φ.map M a c *ᵥ ξ) = Ψ i a c *ᵥ ξ := by
  rw [h a c ξ, rightComp_sum]
  simp only [rightComp_joined, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The components of a decomposition are unique.** -/
theorem RLeg.unique {X Y : Word (Option ι)} {M : F.homSpan X (.tensor Y codeLetter)}
    {Ψ Ψ' : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ} (h : RLeg C M Ψ) (h' : RLeg C M Ψ')
    (i : Fin D) (a c : J₀) : Ψ i a c = Ψ' i a c :=
  Matrix.ext_iff_mulVec.mpr fun ξ => (h.rightComp_eq i a c ξ).symm.trans (h'.rightComp_eq i a c ξ)

/-- Right legs are invariant under equality of maps. -/
theorem RLeg.congr_val {X Y : Word (Option ι)} {M M' : F.homSpan X (.tensor Y codeLetter)}
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ} (h : RLeg C M Ψ) (e : M.1 = M'.1) :
    RLeg C M' Ψ := by
  obtain rfl : M = M' := Subtype.ext e
  exact h

/-- **A map with a code leg on the left followed by a literal passage of the code past its output** decomposes with its
components along the opened points. -/
theorem rLeg_pass {X Y : Word (Option ι)} (R : F.homSpan X (.tensor codeLetter Y))
    {P : Mat F.dim (.tensor codeLetter Y) (.tensor Y codeLetter)} (hP : P ∈ F.homSpan _ _) (hp : Passage C P hP) :
    RLeg C ⟨P * R.1, F.comp_mem R.2 hP⟩ fun i a c => codeCompOf C R a c i := by
  intro a c ξ
  rw [map_mul_mulVec R.2 hP, codeLeft_expand (C := C) a c (Φ.map R a c *ᵥ ξ)]
  simp only [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp a c i, codeCompOf_mulVec]

/-- **A generated map after the other leg composes with the components.** -/
theorem rLeg_kron_one {X Y Y' : Word (Option ι)} {M : F.homSpan X (.tensor Y codeLetter)}
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ} (h : RLeg C M Ψ) (G : F.homSpan Y Y') :
    RLeg C ⟨(G.1 ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * M.1, F.comp_mem M.2 (F.tensor_mem G.2 (F.one_mem _))⟩
      fun i a c => Φ.map G a c * Ψ i a c := by
  intro a c ξ
  rw [map_mul_mulVec M.2 (F.tensor_mem G.2 (F.one_mem _)), h a c ξ]
  simp only [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kron_one_mulVec G a c c, Matrix.mulVec_mulVec]

/-- **A generated map before composes with the components.** -/
theorem rLeg_mul {X X' Y : Word (Option ι)} {M : F.homSpan X (.tensor Y codeLetter)}
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ} (h : RLeg C M Ψ) (G : F.homSpan X' X) :
    RLeg C ⟨M.1 * G.1, F.comp_mem G.2 M.2⟩ fun i a c => Ψ i a c * Φ.map G a c := by
  intro a c ξ
  rw [map_mul_mulVec G.2 M.2, h a c]
  simp only [Matrix.mulVec_mulVec]

variable (C) in
/-- A map from a word `X₁ ⊗ X₂` decomposes when its fibre does so on the joined vectors. -/
theorem rLeg_of_joined {X₁ X₂ Y : Word (Option ι)} {M : F.homSpan (.tensor X₁ X₂) (.tensor Y codeLetter)}
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx (.tensor X₁ X₂) a c) ℂ}
    (h : ∀ (a b c : J₀) (x : Φ.Idx X₁ a b → ℂ) (y : Φ.Idx X₂ b c → ℂ),
      Φ.map M a c *ᵥ (Φ.J X₁ X₂ a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X₁ a m) (I₂ := fun m => Φ.Idx X₂ m c) b x y) =
        ∑ i, Φ.J Y codeLetter a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx Y a m) (I₂ := fun m => Φ.Idx codeLetter m c) c
          (Ψ i a c *ᵥ (Φ.J X₁ X₂ a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx X₁ a m)
            (I₂ := fun m => Φ.Idx X₂ m c) b x y)) (C.pv c i)) :
    RLeg C M Ψ := by
  intro a c ξ
  rw [J_combination X₁ X₂ a c ξ]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, h, relTensorVec_sum_left', relTensorVec_smul_left',
    Finset.smul_sum]
  rw [Finset.sum_comm]

/-- **The identity of a word beside a map with a code leg on the right**, the code leg then on the right of the
pair. -/
def consR (X : Word (Option ι)) {W : Word (Option ι)} (M : Mat F.dim W (.tensor W codeLetter)) :
    Mat F.dim (.tensor X W) (.tensor (.tensor X W) codeLetter) :=
  ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim W) (Index F.dim codeLetter)).symm *
    ((1 : Mat F.dim X X) ⊗ₖ M)

/-- Consing on the right preserves membership in the span. -/
theorem consR_mem (X : Word (Option ι)) {W : Word (Option ι)} {M : Mat F.dim W (.tensor W codeLetter)}
    (hM : M ∈ F.homSpan _ _) : consR X M ∈ F.homSpan _ _ :=
  F.comp_mem (F.tensor_mem (F.one_mem X) hM) (mem_assoc_symm X W codeLetter)

/-- **The identity of a word beside a decomposed map** decomposes with the identity beside the components. -/
theorem rLeg_consR (X : Word (Option ι)) {W : Word (Option ι)} {M : Mat F.dim W (.tensor W codeLetter)}
    (hM : M ∈ F.homSpan _ _) {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx W a c) (Φ.Idx W a c) ℂ}
    (h : RLeg C ⟨M, hM⟩ Ψ) :
    RLeg C ⟨consR X M, consR_mem X hM⟩ fun i a c => Φ.J X W a c *
      relKron Φ (fun a b => (1 : Matrix (Φ.Idx X a b) (Φ.Idx X a b) ℂ)) (Ψ i) a c * (Φ.J X W a c)ᴴ := by
  refine rLeg_of_joined C fun a b c x y => ?_
  refine (map_mul_mulVec (F.tensor_mem (F.one_mem X) hM) (mem_assoc_symm X W codeLetter) (consR_mem X hM) a c
    _).trans ?_
  rw [one_kron_mulVec ⟨M, hM⟩ a b c x y, h b c y, relTensorVec_sum_right', Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [assoc_symm_mulVec X W codeLetter a b c c x (Ψ i b c *ᵥ y) (C.pv c i), J_conj_mulVec,
    relKron_mulVec_relTensorVec, Matrix.one_mulVec]

/-- **A map with a code leg on the right on the first word of a pair, the code then passing the second word**, the
code leg then on the right of the pair. -/
def consL {X W : Word (Option ι)} (M : Mat F.dim X (.tensor X codeLetter))
    (P : Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter)) :
    Mat F.dim (.tensor X W) (.tensor (.tensor X W) codeLetter) :=
  ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim W) (Index F.dim codeLetter)).symm *
    (((1 : Mat F.dim X X) ⊗ₖ P) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim codeLetter) (Index F.dim W)) *
        (M ⊗ₖ (1 : Mat F.dim W W))))

/-- Consing on the left preserves membership in the span. -/
theorem consL_mem {X W : Word (Option ι)} {M : Mat F.dim X (.tensor X codeLetter)} (hM : M ∈ F.homSpan _ _)
    {P : Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter)} (hP : P ∈ F.homSpan _ _) :
    consL M P ∈ F.homSpan _ _ :=
  F.comp_mem (F.comp_mem (F.comp_mem (F.tensor_mem hM (F.one_mem W)) (mem_assoc' X codeLetter W))
    (F.tensor_mem (F.one_mem X) hP)) (mem_assoc_symm X W codeLetter)

/-- **A decomposed map on the first word whose code passes the second word literally** decomposes with the components
beside the identity. -/
theorem rLeg_consL {X W : Word (Option ι)} {M : Mat F.dim X (.tensor X codeLetter)} (hM : M ∈ F.homSpan _ _)
    {Ψ : Fin D → ∀ a c : J₀, Matrix (Φ.Idx X a c) (Φ.Idx X a c) ℂ} (h : RLeg C ⟨M, hM⟩ Ψ)
    {P : Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter)} (hP : P ∈ F.homSpan _ _) (hp : Passage C P hP) :
    RLeg C ⟨consL M P, consL_mem hM hP⟩ fun i a c => Φ.J X W a c *
      relKron Φ (Ψ i) (fun a b => (1 : Matrix (Φ.Idx W a b) (Φ.Idx W a b) ℂ)) a c * (Φ.J X W a c)ᴴ := by
  refine rLeg_of_joined C fun a b c x y => ?_
  refine (map_mul4_mulVec Φ (F.tensor_mem hM (F.one_mem W)) (mem_assoc' X codeLetter W)
    (F.tensor_mem (F.one_mem X) hP) (mem_assoc_symm X W codeLetter) (consL_mem hM hP) a c _).trans ?_
  rw [kron_one_mulVec ⟨M, hM⟩ a b c x y, h a b x, relTensorVec_sum_left']
  simp only [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Φ.J_assoc X codeLetter W a b b c (Ψ i a b *ᵥ x) (C.pv b i) y, one_kron_mulVec ⟨P, hP⟩ a b c, hp b c i y,
    assoc_symm_mulVec X W codeLetter a b c c (Ψ i a b *ᵥ x) y (C.pv c i), J_conj_mulVec,
    relKron_mulVec_relTensorVec, Matrix.one_mulVec]

end Legs

section Positions

variable (O : CodeOps F) {n : ℕ} (σ' : Fin n → ι)
  (RQ : ∀ x : Fin n, Mat F.dim (.letter (some (σ' x))) (.tensor codeLetter (.letter (some (σ' x)))))

/-- **The controlled projector of the letter at a position of a word, its code leg routed to the right end of the
word**: at the head, the projector of the head letter, its code then passing the head letter and the rest of the word;
further on, the identity of the head letter beside the projector in the rest. -/
def legAt : ∀ (u : List (Fin n)), ℕ → Mat F.dim (ofList (someL σ') u) (.tensor (ofList (someL σ') u) codeLetter)
  | [], _ => 0
  | x :: u, 0 => consL (O.crossKY (σ' x) * RQ x) (passOfList O σ' u)
  | x :: u, m + 1 => consR (.letter (some (σ' x))) (legAt u m)

/-- The legs at each position lie in the span. -/
theorem legAt_mem (h_rq : ∀ x, RQ x ∈ F.homSpan _ _) :
    ∀ (u : List (Fin n)) (m : ℕ), legAt O σ' RQ u m ∈ F.homSpan _ _
  | [], _ => Submodule.zero_mem _
  | x :: u, 0 => consL_mem (F.comp_mem (h_rq x) (O.crossKY_real (σ' x)).mem) (rReal_passOfList O σ' u).mem
  | _ :: u, m + 1 => consR_mem _ (legAt_mem h_rq u m)

variable {O σ' RQ}

/-- **The controlled projector at a position of a word decomposes with the operator at that position**, its blocks on
the letter the components of the controlled projector of the letter, when the code maps are literal at the opened
points. -/
theorem rLeg_legAt (C : CodeFibre Φ D) (hO : OpsLiteral C O) (h_rq : ∀ x, RQ x ∈ F.homSpan _ _) :
    ∀ (u : List (Fin n)) (m : ℕ), m < u.length →
      RLeg C ⟨legAt O σ' RQ u m, legAt_mem O σ' RQ h_rq u m⟩
        fun i => shapeAt Φ (someL σ') (fun x a b => codeCompOf C ⟨RQ x, h_rq x⟩ a b i) u m
  | [], _, hm => absurd hm (Nat.not_lt_zero _)
  | x :: u, 0, _ => rLeg_consL (F.comp_mem (h_rq x) (O.crossKY_real (σ' x)).mem)
      (rLeg_pass ⟨RQ x, h_rq x⟩ (O.crossKY_real (σ' x)).mem (hO.crossKY (σ' x)))
      (rReal_passOfList O σ' u).mem (passage_passOfList hO σ' u)
  | x :: u, m + 1, hm => rLeg_consR (.letter (some (σ' x))) (legAt_mem O σ' RQ h_rq u m)
      (rLeg_legAt C hO h_rq u m (by simp only [List.length_cons] at hm; omega))

/-- The law of a map with the controlled projectors at two positions holds for the map carried along equalities of
the words. -/
theorem legLaw_listCast {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (B : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) {mi mo : ℕ}
    (h : (B ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * legAt O σ' RQ u mi = legAt O σ' RQ v mo * B) :
    (Ribbon.listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) hu hv B ⊗ₖ
        (1 : Mat F.dim codeLetter codeLetter)) * legAt O σ' RQ u' mi =
      legAt O σ' RQ v' mo *
        Ribbon.listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) hu hv B := by
  subst hu hv
  exact h

/-- **A generated map interchanging the controlled projectors at two positions commutes with the operators at these
positions** at every opened point: if beside the identity of the code it takes the projector at the position `mi` of
its input word to the projector at the position `mo` of its output word, its fibre takes the operator at `mi` to the
operator at `mo`. -/
theorem comm_of_legLaw (C : CodeFibre Φ D) (hO : OpsLiteral C O) (h_rq : ∀ x, RQ x ∈ F.homSpan _ _)
    {u v : List (Fin n)} (B : F.homSpan (ofList (someL σ') u) (ofList (someL σ') v)) {mi mo : ℕ}
    (hmi : mi < u.length) (hmo : mo < v.length)
    (hlaw : (B.1 ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * legAt O σ' RQ u mi = legAt O σ' RQ v mo * B.1)
    (i : Fin D) (a c : J₀) :
    Φ.map B a c * shapeAt Φ (someL σ') (fun x a b => codeCompOf C ⟨RQ x, h_rq x⟩ a b i) u mi a c =
      shapeAt Φ (someL σ') (fun x a b => codeCompOf C ⟨RQ x, h_rq x⟩ a b i) v mo a c * Φ.map B a c :=
  RLeg.unique ((rLeg_kron_one (rLeg_legAt C hO h_rq u mi hmi) B).congr_val hlaw)
    (rLeg_mul (rLeg_legAt C hO h_rq v mo hmo) B) i a c

variable (σ') in
/-- **The states of the lines of a list beside a letter**: the map from the one-letter word of the letter to the word
of the lines followed by the letter, the states of the lines on the left of the identity of the letter. -/
def hostMap (s : ∀ y : Fin n, Mat F.dim .empty (.letter (some (σ' y)))) (x : Fin n) :
    ∀ ls : List (Fin n), Mat F.dim (ofList (someL σ') [x]) (ofList (someL σ') (ls ++ [x]))
  | [] => (1 : Mat F.dim (ofList (someL σ') [x]) (ofList (someL σ') [x]))
  | y :: ls => (s y ⊗ₖ hostMap s x ls) *
      ofEquiv (Equiv.uniqueProd (Index F.dim (ofList (someL σ') [x])) Unit).symm

/-- **The states of the lines beside a letter interchange the controlled projectors of the letter** (the interchange
law): on the input at the letter, on the output at the letter after the lines. -/
theorem hostMap_legLaw (s : ∀ y : Fin n, Mat F.dim .empty (.letter (some (σ' y)))) (x : Fin n) :
    ∀ ls : List (Fin n), (hostMap σ' s x ls ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * legAt O σ' RQ [x] 0 =
      legAt O σ' RQ (ls ++ [x]) ls.length * hostMap σ' s x ls
  | [] => by
    show ((1 : Mat F.dim (ofList (someL σ') [x]) (ofList (someL σ') [x])) ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) *
      legAt O σ' RQ [x] 0 = legAt O σ' RQ [x] 0 * (1 : Mat F.dim (ofList (someL σ') [x]) (ofList (someL σ') [x]))
    rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  | y :: ls => by
    have ih := hostMap_legLaw s x ls
    set L := legAt O σ' RQ [x] 0
    set H := hostMap σ' s x ls
    set L' := legAt O σ' RQ (ls ++ [x]) ls.length
    set u := ofEquiv (Equiv.uniqueProd (Index F.dim (ofList (someL σ') [x])) Unit).symm with hu
    show (((s y ⊗ₖ H) * u) ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * L =
      consR (.letter (some (σ' y))) L' * ((s y ⊗ₖ H) * u)
    have e1 : ((1 : Mat F.dim (.letter (some (σ' y))) (.letter (some (σ' y)))) ⊗ₖ L') * (s y ⊗ₖ H) =
        (s y ⊗ₖ (H ⊗ₖ (1 : Mat F.dim codeLetter codeLetter))) * ((1 : Mat F.dim .empty .empty) ⊗ₖ L) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ih]
    have e2 : ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (some (σ' y))))
          (Index F.dim (ofList (someL σ') (ls ++ [x]))) (Index F.dim codeLetter)).symm *
          (s y ⊗ₖ (H ⊗ₖ (1 : Mat F.dim codeLetter codeLetter))) =
        ((s y ⊗ₖ H) ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) *
          ofEquiv (Equiv.prodAssoc (Index F.dim (.empty : Word (Option ι))) (Index F.dim (ofList (someL σ') [x]))
            (Index F.dim codeLetter)).symm := by
      rw [ofEquiv_mul, mul_ofEquiv]
      ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
      simp [Matrix.kroneckerMap_apply, mul_assoc]
    have e3 : ofEquiv (Equiv.prodAssoc (Index F.dim (.empty : Word (Option ι))) (Index F.dim (ofList (someL σ') [x]))
          (Index F.dim codeLetter)).symm * ((1 : Mat F.dim .empty .empty) ⊗ₖ L) * u =
        (u ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * L := by
      rw [hu, Matrix.mul_assoc, mul_ofEquiv, ofEquiv_mul,
        ← ofEquiv_refl (X := Index F.dim (codeLetter : Word (Option ι))), ofEquiv_prod, ofEquiv_mul]
      ext ⟨⟨a, b⟩, c⟩ j
      simp [Matrix.kroneckerMap_apply]
    rw [consR, Matrix.mul_assoc, ← Matrix.mul_assoc _ (s y ⊗ₖ H) u, e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ u, e3, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Positions

end CodeLegs

end SymPlGH.Evaluation.Ordinary.TypedRecord
