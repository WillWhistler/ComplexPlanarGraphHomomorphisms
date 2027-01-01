module

public import SymPlGH.Decision.Even.Open.EndPieces

/-!
# The unmarked end trees as trees of layout pieces: fills and COPY vertices

Section 14 and Theorem 42.1: a tree is a finite plane tree of COPY vertices, strips and decoders on one strand
joined along the physical legs, with bends allowed. A tree of layout pieces with parent leg `A_L` reads a tree of
the strand (`StrandTree`) for a strand kit `K` (`TreeReads`) when its state is the tensor of the strand tree read with
`K` on the assignments of the contour word, its enumeration is the row-major number of the assignment, and its interval
word is joined to the object of the contour word by a generated map read as the identity; the object of a word of
letters reads each letter `a` as the general word `ow a` (`lword`). The pieces read the kit `pieceKit lay R pass dec`:
`lay.P` colours, the dimensions and decoder words of the roles, the passage blocks `pass` of the strip pieces and the
decoder entries `dec` of the decoder pieces; with the passage blocks and the decoder columns of the roles it is the
strand `A_L` of the kit of the certificate (`kitL_eq_pieceKit`).

* `FillReads`: a fill reads a word and a value on the colours of its slots; built from the empty fill, old letters
  and children (`fillReads_nil`, `fillReads_old`, `fillReads_child`).
* `treeReads_of_node`: a node of a piece whose tensor contracts the value of its fill to the strand tree reads it.
* `treeReads_copy0`, `treeReads_copy2`: a COPY vertex with `n` children is a chain of binary COPY pieces closed by a
  nullary one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open scoped Kronecker

/-- The strand `A_L` of the kit of a certificate. -/
abbrev kitL (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) : StrandKit :=
  (kitOf s lay A R).strand false

/-- **The strand kit read by the layout pieces of the strand `A_L`**: `lay.P` colours, the dimensions and the decoder
words of the roles, the passage blocks `pass` read by the strip pieces and the decoder entries `dec` read by the decoder
pieces. -/
def pieceKit (lay : EvenLayout) (R : Cert.EvenRoles) (pass : Blocks ℂ) (dec : ℕ → ℕ → List ℕ → ℂ) : StrandKit :=
  ⟨lay.P, R.dim, pass, fun d => (R.decoders.getD d default).2.2.1, dec⟩

mutual
/-- **A good tree of the strand of the shore `sh`**: its strips carry table letters and its decoders are decoders of
the shore. -/
def StrandTree.Good (R : Cert.EvenRoles) (sh : Bool) : StrandTree → Prop
  | .copy cs => cs.Good R sh
  | .strip W c => (∀ x ∈ W, x.1 < R.letters.length) ∧ c.Good R sh
  | .decoder d => d ∈ decsOf R sh
  | .mark => True

/-- A good forest of the strand of the shore `sh`. -/
def StrandForest.Good (R : Cert.EvenRoles) (sh : Bool) : StrandForest → Prop
  | .nil => True
  | .cons t rest => t.Good R sh ∧ rest.Good R sh
end

/-! ### The slot matrices of fills at colours -/

section FillMat

variable {K : Type} [Field K] {ιc : Type} {Hc : ιc → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {A : PieceAlphabet K Hc} (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) K)

/-- The matrix of the empty fill is one. -/
theorem fillMat_nil (c : A.SigCol []) (y : (PieceFill.nil : PieceFill A []).Y) :
    (PieceFill.nil : PieceFill A []).mat T c y = 1 := by
  cases c
  cases y
  exact Matrix.one_apply_eq (α := K) ()

/-- The matrix of a fill at an old letter is the letter indicator times the matrix of the rest. -/
theorem fillMat_old (o : A.Old) {S : List (A.Kind ⊕ A.Old)} (rest : PieceFill A S) (c₁ : A.OA o)
    (c₂ : A.SigCol S) (y₁ : A.OA o) (y₂ : rest.Y) :
    (PieceFill.old o rest).mat T ((c₁, c₂) : A.SigCol (.inr o :: S)) ((y₁, y₂) : (PieceFill.old o rest).Y) =
      (if c₁ = y₁ then 1 else 0) * rest.mat T c₂ y₂ := by
  show (1 : Matrix (A.OA o) (A.OA o) K) c₁ y₁ * rest.mat T c₂ y₂ = _
  rw [Matrix.one_apply]

/-- The matrix of a fill at a child is the state of the child times the matrix of the rest. -/
theorem fillMat_child {k : A.Kind} (t : PieceTree A (some k)) {S : List (A.Kind ⊕ A.Old)} (rest : PieceFill A S)
    (c₁ : A.P k) (c₂ : A.SigCol S) (y₁ : t.Y) (y₂ : rest.Y) :
    (PieceFill.child t rest).mat T ((c₁, c₂) : A.SigCol (.inl k :: S)) ((y₁, y₂) : (PieceFill.child t rest).Y) =
      t.state T c₁ y₁ * rest.mat T c₂ y₂ := rfl

end FillMat

/-- The index of the element of a numbering at a flat index. -/
theorem num_idx_symm {X : Type} (a : Cert.Num X) {k : ℕ} (hk : k < a.n) : a.idx (a.e.symm ⟨k, hk⟩) = k := by
  simp [Cert.Num.idx]

/-- A sum over a numbered type whose terms vanish off one flat index. -/
theorem sum_single_idx {X : Type} [Fintype X] (a : Cert.Num X) {k : ℕ} (hk : k < a.n) (F : X → ℂ)
    (hF : ∀ x, a.idx x ≠ k → F x = 0) : ∑ x : X, F x = F (a.e.symm ⟨k, hk⟩) :=
  Fintype.sum_eq_single _ fun x hx => hF x fun e => hx (a.idx_injective (e.trans (num_idx_symm a hk).symm))

/-- A double sum over a numbered type with the indicator of one flat index in both places. -/
theorem sum_sum_ite_idx {X : Type} [Fintype X] (a : Cert.Num X) {k : ℕ} (hk : k < a.n) (F : X → X → ℂ) :
    ∑ x : X, ∑ x' : X, (if a.idx x = k ∧ a.idx x' = k then (1 : ℂ) else 0) * F x x' =
      F (a.e.symm ⟨k, hk⟩) (a.e.symm ⟨k, hk⟩) := by
  rw [sum_single_idx a hk]
  · rw [sum_single_idx a hk]
    · simp [num_idx_symm]
    · intro x hx
      simp [hx]
  · intro x hx
    exact Finset.sum_eq_zero fun x' _ => by simp [hx]

/-- **The general word of a word of letters**, each letter `a` read as the general word `ow a`, nested to the right. -/
def lword {α : Type} (ow : Letter → Spaces.Word α) : Word → Spaces.Word α
  | [] => .empty
  | a :: w => .tensor (ow a) (lword ow w)

/-- Read through single letters, the general word of a word of letters is the right-nested word of its letters. -/
theorem lword_letter {κ Λ : Type} (ℓ : Letter → Λ ⊕ κ) :
    ∀ w : Word, lword (fun a => .letter (ℓ a)) w = balWord ℓ w
  | [] => rfl
  | a :: w => congrArg (Spaces.Word.tensor (.letter (ℓ a))) (lword_letter ℓ w)

section Trees

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (R : Cert.EvenRoles) (hok : Cert.LayOK s lay) (ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem))

/-- The colours of the slots of a fill, read through their numberings. -/
def slotCols : (S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)) →
    (Cert.alphaOf M Dt h hP hE lay).SigCol S → List ℕ
  | [], _ => []
  | x :: S, c => ((Cert.numOf M Dt h hP hE lay).slot x).idx c.1 :: slotCols S c.2

/-- **A tree of layout pieces with parent leg of kind `k` reads a tree of a strand for the kit `K`**: through a map
`fl` of its assignments to assignments of the contour word, its state is the tensor of the strand tree, its enumeration
is the row-major number of the assignment, its interval word and the object of the contour word have the size of the
contour word, and the first is joined to the second by a generated map read as the identity. -/
def TreeReads (k : (Cert.alphaOf M Dt h hP hE lay).Kind) (K : StrandKit) (st : StrandTree)
    (pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some k)) : Prop :=
  ∃ fl : pt.Y → List ℕ,
    (∀ y, Valid R.dim (st.word K) (fl y)) ∧
    (∀ p y, pt.state (Cert.tensorOf M Dt h hP hE lay) p y =
      st.val K (((Cert.numOf M Dt h hP hE lay).po (some k)).idx p) 0 (fl y)) ∧
    (∀ y, ((pt.benc h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
      wordNum R.dim (st.word K) (fl y)) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (pt.bw (wordRem s lay))) =
      wordSize R.dim (st.word K) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.word K))) =
      wordSize R.dim (st.word K) ∧
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (pt.bw (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.word K)),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (pt.bw (wordRem s lay))))

/-- **A fill reads a word and a value on the colours of its slots**: through a map `fl` of its assignments to
assignments of the word, its slot matrix is the value at the colours of the slots, its enumeration is the row-major
number, its word and the object of the word have the size of the word, and the first is joined to the second by a
generated map read as the identity. -/
def FillReads {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (f : PieceFill (Cert.alphaOf M Dt h hP hE lay) S) (w : Word) (V : List ℕ → List ℕ → ℂ) : Prop :=
  ∃ fl : f.Y → List ℕ,
    (∀ y, Valid R.dim w (fl y)) ∧
    (∀ c y, f.mat (Cert.tensorOf M Dt h hP hE lay) c y = V (slotCols M Dt h hP hE S c) (fl y)) ∧
    (∀ y, ((f.benc h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) = wordNum R.dim w (fl y)) ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bw (wordRem s lay))) = wordSize R.dim w ∧
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w)) = wordSize R.dim w ∧
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bw (wordRem s lay)) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (f.bw (wordRem s lay))))

/-- The reassociation joining the objects of two words of letters to the object of their concatenation. -/
def joinL : (u v : Word) →
    (Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor (lword ow u) (lword ow v)) ⟶
      Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (u ++ v)))
  | [], v => (λ_ (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow v))).hom
  | a :: u, v => (α_ _ _ _).hom ≫ (𝟙 (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a)) ⊗ₘ joinL u v)

/-- The join of two letter words is generated. -/
theorem joinL_generated (u v : Word) :
    Spaces.Words.Generated M.d Dt.G (X := .tensor (lword ow u) (lword ow v)) (Y := lword ow (u ++ v))
      (joinL M ow u v) := by
  induction u with
  | nil => exact Spaces.Words.Generated.leftUnitor (lword ow v)
  | cons a u ih =>
    exact Spaces.Words.Generated.comp (Spaces.Words.Generated.assoc (ow a) (lword ow u) (lword ow v))
      (Spaces.Words.Generated.tensor (Spaces.Words.Generated.id (ow a)) ih)

variable {M Dt h hP hE R hok ow}

/-- The product encoding of two coordinates is the product of their encodings. -/
theorem prodEnc_val {X Y : Type} {Wa Wb : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}
    (ea : X ≃ Fin (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) Wa)))
    (eb : Y ≃ Fin (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) Wb))) (x : X) (y : Y) :
    ((prodEnc ea eb (x, y) : Fin _) : ℕ) =
      (eb y : ℕ) + M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) Wb) * (ea x : ℕ) := by
  simp [prodEnc, finProdFinEquiv_apply_val]

variable (ht : Cert.TrivFlat M.r)

include ht in
/-- The size of the realized letter word of `u ++ v` is the product of the sizes. -/
theorem osz_lword_append : ∀ u v : Word,
    M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (u ++ v))) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow u)) *
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow v))
  | [], v => by show _ = M.r.osz (𝟙_ M.C) * _; rw [Cert.osz_unit' ht, one_mul]; rfl
  | a :: u, v => by
    show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (u ++ v))) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow u)) * _
    rw [Cert.osz_tensor' ht, Cert.osz_tensor' ht, osz_lword_append u v, Nat.mul_assoc]

include ht in
/-- The reassociation of two words of letters reads as an identity. -/
theorem read_joinL_triv : ∀ u v : Word,
    M.r.read (joinL M ow u v) = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (u ++ v))))
  | [], v => Cert.read_leftUnitor_hom ht _
  | a :: u, v => by
    show M.r.read ((α_ _ _ _).hom ≫ (𝟙 (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a)) ⊗ₘ joinL M ow u v)) = _
    have hs : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor (lword ow u) (lword ow v))) =
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (u ++ v))) := by
      show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow u) ⊗
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow v)) = _
      rw [Cert.osz_tensor' ht, osz_lword_append ht]
    rw [Cert.read_comp_fid_right ht _ _ (Cert.read_assoc_hom ht _ _ _) (by simp only [Cert.osz_tensor' ht]; ring),
      Cert.read_tensor' ht, Cert.read_id' ht, read_joinL_triv u v, hs, fkron_fid]
    exact (congrArg fid (Cert.osz_tensor' ht _ _)).symm

include ht in
/-- The generated map joining a tensor of two words to the object of the concatenated word, read as the identity. -/
theorem exists_joinIso {W₁ W₂ : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} {w₁ w₂ : Word}
    (ι₁ : Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁))
    (g₁ : Spaces.Words.Generated M.d Dt.G ι₁)
    (r₁ : M.r.read ι₁ = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁)))
    (s₁ : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁)) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁))
    (ι₂ : Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂))
    (g₂ : Spaces.Words.Generated M.d Dt.G ι₂)
    (r₂ : M.r.read ι₂ = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂)))
    (s₂ : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂)) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂)) :
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor W₁ W₂) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (w₁ ++ w₂)),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor W₁ W₂))) := by
  refine ⟨(ι₁ ⊗ₘ ι₂) ≫ joinL M ow w₁ w₂,
    Spaces.Words.Generated.comp (Spaces.Words.Generated.tensor g₁ g₂) (joinL_generated M Dt ow w₁ w₂), ?_⟩
  have hj := read_joinL_triv ht (ow := ow) w₁ w₂
  rw [osz_lword_append ht] at hj
  have hg : M.r.read (joinL M ow w₁ w₂) =
      fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁) ⊗
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂))) := by
    rw [hj, Cert.osz_tensor' ht]
  have hs : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (w₁ ++ w₂))) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁) ⊗
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂)) := by
    rw [osz_lword_append ht, Cert.osz_tensor' ht]
  rw [Cert.read_comp_fid_left ht _ _ hg hs, Cert.read_tensor' ht, r₁, r₂, s₁, s₂, fkron_fid,
    Spaces.Words.real_tensor, Cert.osz_tensor' ht]

include ht in
/-- The generated map from the word of an old letter to the object of a table letter read as that old letter, read as
the identity. -/
theorem exists_letterIso (o : (evenAug s lay).Rem) (a : Letter) (hoa : ow a = wordRem s lay o) :
    ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow [a]),
      Spaces.Words.Generated M.d Dt.G ι ∧
        M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o))) := by
  let X := Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o)
  have hr : M.r.read (M.d.adjoint (ρ_ X).hom : X ⟶ X ⊗ 𝟙_ M.C) = fid (M.r.osz X) := by
    rw [M.d.adjoint_rightUnitor, Cert.read_rightUnitor_inv ht]
  have e : (Spaces.Word.tensor (wordRem s lay o) .empty :
      Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) = lword ow [a] := by
    show _ = Spaces.Word.tensor (ow a) .empty
    rw [hoa]
  obtain ⟨ι, hι, hιr⟩ := bc_gen_cast_tgt (M := M) (Dt := Dt) e (M.d.adjoint (ρ_ X).hom : X ⟶ X ⊗ 𝟙_ M.C)
    (Spaces.Words.Generated.adjoint (Spaces.Words.Generated.rightUnitor _))
  exact ⟨ι, hι, hιr.trans hr⟩

/-- The encoding of a fill at an old letter adds the old index times the size of the rest. -/
theorem benc_old (o : (evenAug s lay).Rem)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S) (y₁ : (Cert.alphaOf M Dt h hP hE lay).OA o)
    (y₂ : rest.Y) :
    (((PieceFill.old o rest).benc h (wordRem s lay) (fun _ => Equiv.refl _)
        ((y₁, y₂) : (PieceFill.old o rest).Y) : Fin _) : ℕ) =
      ((rest.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₂ : Fin _) : ℕ) +
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rest.bw (wordRem s lay))) *
          ((Cert.numOf M Dt h hP hE lay).on o).idx y₁ :=
  prodEnc_val _ _ y₁ y₂

/-- The encoding of a fill at a child adds the child encoding times the size of the rest. -/
theorem benc_child {k : (Cert.alphaOf M Dt h hP hE lay).Kind}
    (pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some k))
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S) (y₁ : pt.Y) (y₂ : rest.Y) :
    (((PieceFill.child pt rest).benc h (wordRem s lay) (fun _ => Equiv.refl _)
        ((y₁, y₂) : (PieceFill.child pt rest).Y) : Fin _) : ℕ) =
      ((rest.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₂ : Fin _) : ℕ) +
        M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rest.bw (wordRem s lay))) *
          ((pt.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₁ : Fin _) : ℕ) :=
  prodEnc_val _ _ y₁ y₂

include ht in
/-- **The empty fill** reads the empty word with the value one. -/
theorem fillReads_nil :
    FillReads M Dt h hP hE R ow (PieceFill.nil (A := Cert.alphaOf M Dt h hP hE lay)) [] (fun _ _ => 1) := by
  refine ⟨fun _ => [], fun _ => List.Forall₂.nil, fun c y => ?_, fun y => by rfl, Cert.osz_unit' ht,
    Cert.osz_unit' ht, 𝟙 _, Spaces.Words.Generated.id _, Cert.read_id' ht _⟩
  exact fillMat_nil (Cert.tensorOf M Dt h hP hE lay) c y

include ht in
/-- **An old letter before a fill** reads the letter before the word, its slot colour equal to its index. -/
theorem fillReads_old (hok : Cert.LayOK s lay) (o : (evenAug s lay).Rem) (a : Letter) (hoa : ow a = wordRem s lay o)
    (hd : s.dim o.val = R.dim a.1)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w : Word} {V : List ℕ → List ℕ → ℂ}
    (hr : FillReads M Dt h hP hE R ow rest w V) :
    FillReads M Dt h hP hE R ow (PieceFill.old o rest) (a :: w)
      (fun cs l => (if cs.headD 0 = l.headD 0 then 1 else 0) * V cs.tail l.tail) := by
  obtain ⟨fl, hv, hm, hb, hs, hs', ι, hι, hιr⟩ := hr
  have hon : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o)) = R.dim a.1 :=
    (Cert.on_n M Dt h hP hE hok o).trans hd
  obtain ⟨ιa, hιa, hιar⟩ := exists_letterIso ht o a hoa
  have hsa : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow [a])) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (wordRem s lay o)) := by
    show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗ 𝟙_ M.C) = _
    rw [Cert.osz_ru ht, hoa]
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ιa hιa hιar hsa ι hι hιr (hs'.trans hs.symm)
  refine ⟨fun y => ((Cert.numOf M Dt h hP hE lay).on o).idx y.1 :: fl y.2,
    fun y => List.Forall₂.cons (hon ▸ Cert.Num.idx_lt _ y.1) (hv y.2), fun c y => ?_,
    fun y => ?_, ?_, ?_, ιj, hιj, hιjr⟩
  · obtain ⟨c₁, c₂⟩ := c
    obtain ⟨y₁, y₂⟩ := y
    refine (fillMat_old (Cert.tensorOf M Dt h hP hE lay) o rest c₁ c₂ y₁ y₂).trans ?_
    rw [hm c₂ y₂]
    show _ = (if ((Cert.numOf M Dt h hP hE lay).on o).idx c₁ = ((Cert.numOf M Dt h hP hE lay).on o).idx y₁
      then 1 else 0) * V (slotCols M Dt h hP hE S c₂) (fl y₂)
    congr 1
    exact ite_cond_congr (propext ⟨fun e => congrArg _ e, fun e => Cert.Num.idx_injective _ e⟩)
  · obtain ⟨y₁, y₂⟩ := y
    refine (benc_old o rest y₁ y₂).trans ?_
    rw [hb y₂, hs]
    show _ = ((Cert.numOf M Dt h hP hE lay).on o).idx y₁ * wordSize R.dim w + wordNum R.dim w (fl y₂)
    ring
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor (wordRem s lay o) (rest.bw (wordRem s lay)))) = _
    rw [Spaces.Words.real_tensor, Cert.osz_tensor' ht, hon, hs, wordSize_cons]
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (ow a) ⊗
      Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w)) = _
    rw [Cert.osz_tensor' ht, hs', wordSize_cons, hoa, hon]

include ht in
/-- **A child tree before a fill** reads the contour word of the strand tree before the word, its slot colour the
colour of its root. -/
theorem fillReads_child {k : (Cert.alphaOf M Dt h hP hE lay).Kind} {K : StrandKit} {st : StrandTree}
    {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some k)}
    (hpt : TreeReads M Dt h hP hE R ow k K st pt)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {rest : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w : Word} {V : List ℕ → List ℕ → ℂ}
    (hr : FillReads M Dt h hP hE R ow rest w V) :
    FillReads M Dt h hP hE R ow (PieceFill.child pt rest) (st.word K ++ w)
      (fun cs l => st.val K (cs.headD 0) 0 (l.take (st.word K).length) *
        V cs.tail (l.drop (st.word K).length)) := by
  obtain ⟨fl₁, hv₁, hm₁, hb₁, hs₁, hs₁', ι₁, hι₁, hι₁r⟩ := hpt
  obtain ⟨fl₂, hv₂, hm₂, hb₂, hs₂, hs₂', ι₂, hι₂, hι₂r⟩ := hr
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ι₁ hι₁ hι₁r (hs₁'.trans hs₁.symm) ι₂ hι₂ hι₂r (hs₂'.trans hs₂.symm)
  refine ⟨fun y => fl₁ y.1 ++ fl₂ y.2, fun y => List.rel_append (hv₁ y.1) (hv₂ y.2), fun c y => ?_,
    fun y => ?_, ?_, ?_, ιj, hιj, hιjr⟩
  · obtain ⟨c₁, c₂⟩ := c
    obtain ⟨y₁, y₂⟩ := y
    refine (fillMat_child (Cert.tensorOf M Dt h hP hE lay) pt rest c₁ c₂ y₁ y₂).trans ?_
    rw [hm₁ c₁ y₁, hm₂ c₂ y₂]
    have hl : (fl₁ y₁).length = (st.word K).length := (hv₁ y₁).length_eq.symm
    show _ = st.val K
        (((Cert.numOf M Dt h hP hE lay).po (some k)).idx c₁) 0
        ((fl₁ y₁ ++ fl₂ y₂).take (st.word K).length) *
      V (slotCols M Dt h hP hE S c₂) ((fl₁ y₁ ++ fl₂ y₂).drop (st.word K).length)
    rw [List.take_left' hl, List.drop_left' hl]
  · obtain ⟨y₁, y₂⟩ := y
    refine (benc_child pt rest y₁ y₂).trans ?_
    rw [hb₁ y₁, hb₂ y₂, hs₂]
    show _ = wordNum R.dim (st.word K ++ w) (fl₁ y₁ ++ fl₂ y₂)
    rw [wordNum_append (hv₁ y₁)]
    ring
  · show M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D)
      (.tensor (pt.bw (wordRem s lay)) (rest.bw (wordRem s lay)))) = _
    rw [Spaces.Words.real_tensor, Cert.osz_tensor' ht, hs₁, hs₂, wordSize_append]
  · rw [osz_lword_append ht, hs₁', hs₂', wordSize_append]

/-- A fill reading a word reads any equal word with any value agreeing on its assignments. -/
theorem FillReads.mono {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    {f : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w w' : Word} {V V' : List ℕ → List ℕ → ℂ}
    (hf : FillReads M Dt h hP hE R ow f w V) (hw : w = w')
    (hV : ∀ cs l, Valid R.dim w l → V cs l = V' cs l) : FillReads M Dt h hP hE R ow f w' V' := by
  subst hw
  obtain ⟨fl, hv, hm, hb, hs, hs', ι, hι, hιr⟩ := hf
  exact ⟨fl, hv, fun c y => (hm c y).trans (hV _ _ (hv y)), hb, hs, hs', ι, hι, hιr⟩

/-- A tree of pieces reading a strand tree reads every strand tree with the same contour word and the same tensor on
its assignments. -/
theorem TreeReads.congr {k : (Cert.alphaOf M Dt h hP hE lay).Kind} {K : StrandKit} {st st' : StrandTree}
    {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some k)}
    (hr : TreeReads M Dt h hP hE R ow k K st pt) (hw : st.word K = st'.word K)
    (hv : ∀ p l, p < ((Cert.numOf M Dt h hP hE lay).po (some k)).n → Valid R.dim (st.word K) l →
      st.val K p 0 l = st'.val K p 0 l) :
    TreeReads M Dt h hP hE R ow k K st' pt := by
  unfold TreeReads at hr ⊢
  rw [← hw]
  obtain ⟨fl, hvl, hm, hb, hs, hs', ι, hι, hιr⟩ := hr
  exact ⟨fl, hvl, fun p y => (hm p y).trans (hv _ _ (Cert.Num.idx_lt _ p) (hvl y)), hb, hs, hs', ι, hι, hιr⟩

include ht in
/-- **A node of a piece reads a strand tree** when its fill reads the contour word and the flat tensor of the piece
contracts the value of the fill to the tensor of the strand tree. -/
theorem treeReads_of_node {k : (Cert.alphaOf M Dt h hP hE lay).Kind} {K : StrandKit} {st : StrandTree}
    (π : Fin lay.pieces.length)
    {S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)}
    (hS : (Cert.alphaOf M Dt h hP hE lay).sig π = S)
    (hl : (Cert.alphaOf M Dt h hP hE lay).parent π = some k)
    {f : PieceFill (Cert.alphaOf M Dt h hP hE lay) S} {w : Word} {V : List ℕ → List ℕ → ℂ}
    (hf : FillReads M Dt h hP hE R ow f w V) (hw : st.word K = w)
    (hv : ∀ p : (Cert.alphaOf M Dt h hP hE lay).PO (some k), ∀ o, Valid R.dim w o →
      ∑ c : (Cert.alphaOf M Dt h hP hE lay).SigCol S,
        (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π)) (((Cert.numOf M Dt h hP hE lay).sig S).idx c)
          (((Cert.numOf M Dt h hP hE lay).po (some k)).idx p) *
          V (slotCols M Dt h hP hE S c) o =
        st.val K (((Cert.numOf M Dt h hP hE lay).po (some k)).idx p) 0 o) :
    ∃ pt, TreeReads M Dt h hP hE R ow k K st pt := by
  subst hw
  obtain ⟨pt, ey, hst, hbw, hbe⟩ := exists_node M Dt h hP hE π hS hl f
  obtain ⟨fl, hvl, hm, hb, hs, hs', ι, hι, hιr⟩ := hf
  obtain ⟨ι', hι', hι'r⟩ := bc_gen_cast_src (M := M) (Dt := Dt) hbw.symm ι hι
  refine ⟨pt, fun y => fl (ey y), fun y => hvl (ey y), fun p y => ?_, fun y => ?_, ?_, hs', ι', hι', ?_⟩
  · rw [hst]
    simp_rw [hm]
    exact hv p _ (hvl _)
  · rw [hbe, hb]
  · rw [hbw]; exact hs
  · rw [hι'r, hιr, hbw]

/-! ### Sums over the colours of the slots -/

/-- A sum over the colours of `x :: S` is the double sum over the colours of `x` and of `S`. -/
theorem sum_sigCol_cons (x : (Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)
    (S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old))
    (g : (Cert.alphaOf M Dt h hP hE lay).SigCol (x :: S) → ℂ) :
    ∑ c, g c = ∑ c₁ : (Cert.alphaOf M Dt h hP hE lay).SlotCol x, ∑ c₂ : (Cert.alphaOf M Dt h hP hE lay).SigCol S,
      g (c₁, c₂) :=
  Fintype.sum_prod_type g

/-- A sum over the colours of the empty signature is the value at its unique colour. -/
theorem sum_sigCol_nil (g : (Cert.alphaOf M Dt h hP hE lay).SigCol [] → ℂ) : ∑ c, g c = g () :=
  Fintype.sum_unique (ι := Unit) g

/-- The index of a colour of `x :: S` is numbered lexicographically. -/
theorem sigIdx_cons (x : (Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)
    (S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old))
    (c₁ : (Cert.alphaOf M Dt h hP hE lay).SlotCol x) (c₂ : (Cert.alphaOf M Dt h hP hE lay).SigCol S) :
    ((Cert.numOf M Dt h hP hE lay).sig (x :: S)).idx (c₁, c₂) =
      ((Cert.numOf M Dt h hP hE lay).slot x).idx c₁ * ((Cert.numOf M Dt h hP hE lay).sig S).n +
        ((Cert.numOf M Dt h hP hE lay).sig S).idx c₂ :=
  Cert.Num.idx_prod _ _ _ _

/-- The colour of the empty signature has index `0`. -/
theorem sigIdx_unit : ((Cert.numOf M Dt h hP hE lay).sig []).idx () = 0 :=
  Cert.Num.idx_unit ()

/-- The empty signature has one colour. -/
theorem sigN_nil : ((Cert.numOf M Dt h hP hE lay).sig []).n = 1 := rfl

/-- The number of colours of `x :: S` is the product of the numbers. -/
theorem sigN_cons (x : (Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)
    (S : List ((Cert.alphaOf M Dt h hP hE lay).Kind ⊕ (Cert.alphaOf M Dt h hP hE lay).Old)) :
    ((Cert.numOf M Dt h hP hE lay).sig (x :: S)).n =
      ((Cert.numOf M Dt h hP hE lay).slot x).n * ((Cert.numOf M Dt h hP hE lay).sig S).n := rfl

/-- The index of every position of the marked kind is below its size. -/
theorem poIdx_lt (p : (Cert.alphaOf M Dt h hP hE lay).PO (some (Cert.mkOf M Dt h hP hE hok))) :
    ((Cert.numOf M Dt h hP hE lay).po (some (Cert.mkOf M Dt h hP hE hok))).idx p < lay.P :=
  Cert.Num.idx_lt _ p

/-- The index of every position of a kind is below its size. -/
theorem poIdx_ltN {k : (Cert.alphaOf M Dt h hP hE lay).Kind} (p : (Cert.alphaOf M Dt h hP hE lay).PO (some k)) :
    ((Cert.numOf M Dt h hP hE lay).po (some k)).idx p < ((Cert.numOf M Dt h hP hE lay).slot (.inl k)).n :=
  Cert.Num.idx_lt _ p

/-- A colour of a leg of kind `k` of size `lay.P` is below `lay.P`. -/
theorem poIdxK_lt {k : (Cert.alphaOf M Dt h hP hE lay).Kind} (hk : ((Cert.numOf M Dt h hP hE lay).pn k).n = lay.P)
    (p : (Cert.alphaOf M Dt h hP hE lay).PO (some k)) : ((Cert.numOf M Dt h hP hE lay).po (some k)).idx p < lay.P :=
  lt_of_lt_of_eq (Cert.Num.idx_lt _ p) hk

/-- For a kind with `P` colours, the index of every slot colour is below `P`. -/
theorem slotIdxK_lt {k : (Cert.alphaOf M Dt h hP hE lay).Kind} (hk : ((Cert.numOf M Dt h hP hE lay).pn k).n = lay.P)
    (c : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inl k)) :
    ((Cert.numOf M Dt h hP hE lay).slot (.inl k)).idx c < lay.P :=
  lt_of_lt_of_eq (Cert.Num.idx_lt _ c) hk

variable (Q : Cert.PRoles) (hpc : Cert.PcLaws s lay R Q A)

include hpc in
/-- The leg of the strand of a shore has `lay.P` colours. -/
theorem kindOf_n (sh : Bool) :
    ((Cert.numOf M Dt h hP hE lay).pn (kindOf M Dt h hP hE hok hpc.kindR.1 sh)).n = lay.P := by
  cases sh
  · rfl
  · exact hpc.kindR.2

include ht hpc in
/-- **The nullary COPY of the strand of a shore** is its piece. -/
theorem treeReads_copy0 (sh : Bool) {K : StrandKit} :
    ∃ pt, TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) K (.copy .nil) pt := by
  obtain ⟨tg, htQ, ht1, ht2⟩ := hpc.coverCopy sh 1 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h1 : (Q.tag π.val).1 = 1 := by rw [hπ]; exact ht1
  obtain ⟨hpar, hsig⟩ := copy0_shape M Dt h hP hE hok hpc sh π h1 (by rw [hπ]; exact ht2)
  refine treeReads_of_node ht π hsig hpar (fillReads_nil ht) rfl fun p o _ => ?_
  have hlaw := hpc.copy0 π.val π.isLt h1 _ (poIdxK_lt (kindOf_n Q hpc sh) p)
  rw [Cert.pcT, pieces_getD] at hlaw
  simp only [sum_sigCol_nil, sigIdx_unit, hlaw, mul_one]
  rfl

include hpc in
/-- **The entries of the binary COPY piece**: one exactly when both slot colours are the parent colour. -/
theorem copy2_entry (sh : Bool) (π : Fin lay.pieces.length) (h0 : (Q.tag π.val).1 = 0)
    (p : (Cert.alphaOf M Dt h hP hE lay).PO (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh)))
    (c₁ c₂ : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))) :
    (evenAug s lay).mat A (Cert.pslot (lay.pieces.get π))
        (((Cert.numOf M Dt h hP hE lay).sig [.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh),
          .inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)]).idx (c₁, (c₂, ())))
        (((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p) =
      if ((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx c₁ =
          ((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p ∧
        ((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx c₂ =
          ((Cert.numOf M Dt h hP hE lay).po (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx p then 1 else 0 := by
  have hk : ((Cert.numOf M Dt h hP hE lay).pn (kindOf M Dt h hP hE hok hpc.kindR.1 sh)).n = lay.P :=
    kindOf_n Q hpc sh
  have hlaw := hpc.copy2 π.val π.isLt h0 _ (slotIdxK_lt hk c₁) _ (slotIdxK_lt hk c₂) _ (poIdxK_lt hk p)
  rw [Cert.pcT, pieces_getD] at hlaw
  erw [sigIdx_cons, sigIdx_cons]
  rw [sigIdx_unit, sigN_cons, sigN_nil]
  have e : ((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).n = lay.P := hk
  rw [e, show ∀ a b : ℕ, a * (lay.P * 1) + (b * 1 + 0) = a * lay.P + b from fun a b => by ring]
  exact hlaw

include ht hpc in
/-- **A COPY vertex with a first child** is the binary COPY piece above the first child and the COPY vertex of the
other children. -/
theorem treeReads_copy2 (sh : Bool) {K : StrandKit} {t : StrandTree} {cs : StrandForest}
    {pt₁ pt₂ : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))}
    (h₁ : TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) K t pt₁)
    (h₂ : TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) K (.copy cs) pt₂) :
    ∃ pt, TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) K (.copy (.cons t cs)) pt := by
  obtain ⟨tg, htQ, ht0, ht2⟩ := hpc.coverCopy sh 0 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h0 : (Q.tag π.val).1 = 0 := by rw [hπ]; exact ht0
  obtain ⟨hpar, hsig⟩ := copy2_shape M Dt h hP hE hok hpc sh π h0 (by rw [hπ]; exact ht2)
  refine treeReads_of_node ht π hsig hpar (fillReads_child ht h₁ (fillReads_child ht h₂ (fillReads_nil ht)))
    (by rw [List.append_nil]; rfl) fun p o ho => ?_
  have hlen : o.length =
      (t.word K).length + ((StrandTree.copy cs).word K).length := by
    have := ho.length_eq
    simp only [List.length_append, List.length_nil, add_zero] at this
    omega
  simp only [sum_sigCol_cons, sum_sigCol_nil, copy2_entry Q hpc sh π h0 p, slotCols, List.headD_cons,
    List.tail_cons, mul_one]
  rw [sum_sum_ite_idx _ (poIdx_ltN p), num_idx_symm]
  have htk : (o.drop (t.word K).length).take ((StrandTree.copy cs).word K).length =
      o.drop (t.word K).length :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [htk]
  rfl

end Trees

end SymPlGH.Decision.Even.Open
