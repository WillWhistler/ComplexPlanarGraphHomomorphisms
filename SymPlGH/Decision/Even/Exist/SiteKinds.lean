module

public import SymPlGH.Decision.Even.Exist.SitePassages
public import SymPlGH.Decision.Even.Exist.CertFamily
public import SymPlGH.Decision.Even.Exist.WholeTable

/-!
# The kinds of an even certificate are the physical sites

Section 42, the physical pieces. They are `A_L`, `A_R` with coordinate COPY, their dualities, binary and
nullary COPY and their bends; a tree is a finite plane tree of COPY vertices, strips and decoders on that strand,
with the counit at a closed root, and the pieces are actual (Theorem 42.2).

A flat matrix holding the entries of a native map between two word objects is a member of the native class
(`LetterFamily.mem_nc_of_entries`). For a kind whose object carries the coordinate COPY and the uniform vector as
native maps, the binary COPY, the nullary COPY and the counit at a closed root are members of the native class
(`LetterFamily.mem_nc_copy2`, `mem_nc_copy0`, `mem_nc_counit`); a native map between the objects of two pairs of
letters, read flat, is a member between the two-letter words (`LetterFamily.mem_nc_two`).

The kinds of the certificate are the physical sites of the two shores (`siteKinds`): the kind `0` is the site of the
left shore (the mark kind), the kind `1` the site of the right shore, every further kind the empty object, so that
the kind sizes are those of the layout `[q, q]`. The sites carry the coordinate COPY and the uniform vector
(`siteKinds_copy`, `siteKinds_ones`) and the passages of the strands through the old words (`siteKinds_passage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Decision.Compile
open scoped Matrix Kronecker BigOperators

/-- The diagonal of the coordinate COPY: the double sum of the COPY entries against two coordinate columns. -/
theorem copy_sum {I : Type} [Fintype I] [DecidableEq I] (c₁ c₂ p : I) :
    (∑ x : I, ∑ x₁ : I, if p = x ∧ p = x₁ then if c₂ = x₁ then if c₁ = x then (1 : ℂ) else 0 else 0 else 0) =
      if c₁ = p ∧ c₂ = p then 1 else 0 := by
  rw [Fintype.sum_eq_single p fun x hx =>
      Fintype.sum_eq_zero _ fun x₁ => ite_eq_right_iff.2 fun h => (hx h.1.symm).elim,
    Fintype.sum_eq_single p fun x₁ hx => ite_eq_right_iff.2 fun h => (hx h.2.symm).elim,
    ite_eq_left (⟨rfl, rfl⟩ : p = p ∧ p = p)]
  by_cases h1 : c₁ = p <;> by_cases h2 : c₂ = p <;> simp [h1, h2]

namespace LetterFamily

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (F : LetterFamily R) (Mi : MirrorData R)

/-- **A flat matrix holding the entries of a native map between two word objects is a member of the native class.** -/
theorem mem_nc_of_entries {X Y : List ELtr}
    {f : Matrix (wordObj F.obj Y).X (wordObj F.obj X).X ℂ} (hf : f ∈ (wordObj F.obj X).Hom (wordObj F.obj Y))
    {M : FM} (hbox : Boxed (eszL F.sz Y) (eszL F.sz X) M)
    (hM : ∀ y x, M (F.wordEqv Y y) (F.wordEqv X x) = f y x) : M ∈ (F.nc Mi).N X Y := by
  refine ⟨f, hf, ?_⟩
  show F.flat X Y f = M
  funext i j
  by_cases h : i < eszL F.sz Y ∧ j < eszL F.sz X
  · obtain ⟨y, rfl⟩ : ∃ y, ((F.wordEqv Y y : Fin _) : ℕ) = i := ⟨(F.wordEqv Y).symm ⟨i, h.1⟩, by simp⟩
    obtain ⟨x, rfl⟩ : ∃ x, ((F.wordEqv X x : Fin _) : ℕ) = j := ⟨(F.wordEqv X).symm ⟨j, h.2⟩, by simp⟩
    rw [F.flat_apply, hM]
  · rw [hbox i j h]
    simp only [LetterFamily.flat]
    rw [dite_eq_right h]

/-- The size of a one-letter list is the size of the letter. -/
theorem eszL_one (ℓ : ELtr) : eszL F.sz [ℓ] = F.sz ℓ := by
  rw [eszL_cons, eszL_nil, mul_one]

/-- The size of a two-letter list is the product of the sizes. -/
theorem eszL_two (ℓ ℓ' : ELtr) : eszL F.sz [ℓ, ℓ'] = F.sz ℓ * F.sz ℓ' := by
  rw [eszL_cons, F.eszL_one]

/-- The coordinate of a one-letter word is numbered by the letter. -/
theorem wordEqv_one (ℓ : ELtr) (a : (F.obj ℓ).X) (u : (wordObj F.obj []).X) :
    ((F.wordEqv [ℓ] (a, u) : Fin _) : ℕ) = (F.eqv ℓ a : ℕ) := by
  rw [F.wordEqv_cons, F.wordEqv_nil, eszL_nil, mul_one, add_zero]

/-- The coordinate `(a, b)` of a two-letter word is numbered lexicographically. -/
theorem wordEqv_two (ℓ ℓ' : ELtr) (a : (F.obj ℓ).X) (b : (F.obj ℓ').X) (u : (wordObj F.obj []).X) :
    ((F.wordEqv [ℓ, ℓ'] (a, (b, u)) : Fin _) : ℕ) = (F.eqv ℓ a : ℕ) * F.sz ℓ' + (F.eqv ℓ' b : ℕ) := by
  rw [F.wordEqv_cons, F.wordEqv_one, F.eszL_one]

/-- **A native map between the objects of two pairs of letters, read flat, is a member of the native class** between
the two-letter words. -/
theorem mem_nc_two (ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ELtr)
    {W : Matrix ((F.obj ℓ₃).tensor (F.obj ℓ₄)).X ((F.obj ℓ₁).tensor (F.obj ℓ₂)).X ℂ}
    (hW : W ∈ ((F.obj ℓ₁).tensor (F.obj ℓ₂)).Hom ((F.obj ℓ₃).tensor (F.obj ℓ₄)))
    {M : FM} (hbox : Boxed (F.sz ℓ₃ * F.sz ℓ₄) (F.sz ℓ₁ * F.sz ℓ₂) M)
    (hM : ∀ a b c d, M ((F.eqv ℓ₃ a : ℕ) * F.sz ℓ₄ + F.eqv ℓ₄ b) ((F.eqv ℓ₁ c : ℕ) * F.sz ℓ₂ + F.eqv ℓ₂ d) =
      W (a, b) (c, d)) :
    M ∈ (F.nc Mi).N [ℓ₁, ℓ₂] [ℓ₃, ℓ₄] := by
  have hf : ((1 : Matrix (F.obj ℓ₃).X (F.obj ℓ₃).X ℂ) ⊗ₖ runit (F.obj ℓ₄)) * W *
      ((1 : Matrix (F.obj ℓ₁).X (F.obj ℓ₁).X ℂ) ⊗ₖ runit (F.obj ℓ₂))ᴴ ∈
      (wordObj F.obj [ℓ₁, ℓ₂]).Hom (wordObj F.obj [ℓ₃, ℓ₄]) :=
    comp_mem (adjoint_mem Mi (tensor_mem (one_mem _) (runit_mem _)))
      (comp_mem hW (tensor_mem (one_mem _) (runit_mem _)))
  refine F.mem_nc_of_entries Mi hf ?_ ?_
  · rw [F.eszL_two, F.eszL_two]; exact hbox
  · rintro ⟨a, b, ⟨⟩⟩ ⟨c, d, ⟨⟩⟩
    rw [F.wordEqv_two, F.wordEqv_two, hM]
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, runit, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite (starRingEnd ℂ)]

/-- **The binary COPY of a kind is a member of the native class** (Section 42): the coordinate COPY of its object. -/
theorem mem_nc_copy2 (k : ℕ)
    (hcopy : (coordinateCopy : Matrix ((F.kind k).X × (F.kind k).X) (F.kind k).X ℂ) ∈
      (F.kind k).Hom ((F.kind k).tensor (F.kind k)))
    {M : FM} (hbox : Boxed (F.kindSz k * F.kindSz k) (F.kindSz k) M)
    (hM : ∀ c₁ < F.kindSz k, ∀ c₂ < F.kindSz k, ∀ p < F.kindSz k,
      M (c₁ * F.kindSz k + c₂) p = if c₁ = p ∧ c₂ = p then 1 else 0) :
    M ∈ (F.nc Mi).N [.kind k] [.kind k, .kind k] := by
  have hf : ((1 : Matrix (F.kind k).X (F.kind k).X ℂ) ⊗ₖ runit (F.kind k)) *
      (coordinateCopy : Matrix ((F.kind k).X × (F.kind k).X) (F.kind k).X ℂ) * (runit (F.kind k))ᴴ ∈
      (wordObj F.obj [.kind k]).Hom (wordObj F.obj [.kind k, .kind k]) :=
    comp_mem (adjoint_mem Mi (runit_mem _)) (comp_mem hcopy (tensor_mem (one_mem _) (runit_mem _)))
  refine F.mem_nc_of_entries Mi hf ?_ ?_
  · rw [F.eszL_two, F.eszL_one]; exact hbox
  · rintro ⟨c₁, c₂, ⟨⟩⟩ ⟨p, ⟨⟩⟩
    have h' : M ((F.eqv (.kind k) c₁ : ℕ) * F.sz (.kind k) + (F.eqv (.kind k) c₂ : ℕ)) (F.eqv (.kind k) p : ℕ) =
        if (F.eqv (.kind k) c₁ : ℕ) = F.eqv (.kind k) p ∧ (F.eqv (.kind k) c₂ : ℕ) = F.eqv (.kind k) p then 1 else 0 :=
      hM _ (F.eqv _ c₁).isLt _ (F.eqv _ c₂).isLt _ (F.eqv _ p).isLt
    rw [F.wordEqv_two, F.wordEqv_one, h']
    simp only [Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, runit, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, coordinateCopy]
    simp [Fintype.sum_prod_type, Prod.ext_iff, eq_comm]
    exact (copy_sum c₁ c₂ p).symm

/-- **The nullary COPY of a kind is a member of the native class** (Section 42): the row of ones, the adjoint of the
uniform vector of its object. -/
theorem mem_nc_copy0 (k : ℕ) (hones : onesVec (F.kind k).X ∈ (unitObj R).Hom (F.kind k))
    {M : FM} (hbox : Boxed 1 (F.kindSz k) M) (hM : ∀ p < F.kindSz k, M 0 p = 1) :
    M ∈ (F.nc Mi).N [.kind k] [] := by
  have hf : (onesVec (F.kind k).X)ᴴ * (runit (F.kind k))ᴴ ∈
      (wordObj F.obj [.kind k]).Hom (wordObj F.obj []) :=
    comp_mem (adjoint_mem Mi (runit_mem _)) (adjoint_mem Mi hones)
  refine F.mem_nc_of_entries Mi hf ?_ ?_
  · rw [F.eszL_one, eszL_nil]; exact hbox
  · rintro ⟨⟩ ⟨p, ⟨⟩⟩
    rw [F.wordEqv_one, LetterFamily.wordEqv_nil, hM _ (F.eqv _ p).isLt]
    simp [Matrix.mul_apply, runit, onesVec, Matrix.one_apply, Matrix.conjTranspose_apply]

/-- **The counit of a kind at a closed root is a member of the native class** (Section 42: at a closed root the
counit is used): the uniform vector of its object. -/
theorem mem_nc_counit (k : ℕ) (hones : onesVec (F.kind k).X ∈ (unitObj R).Hom (F.kind k))
    {M : FM} (hbox : Boxed (F.kindSz k) 1 M) (hM : ∀ p < F.kindSz k, M p 0 = 1) :
    M ∈ (F.nc Mi).N [] [.kind k] := by
  have hf : runit (F.kind k) * onesVec (F.kind k).X ∈ (wordObj F.obj []).Hom (wordObj F.obj [.kind k]) :=
    comp_mem hones (runit_mem _)
  refine F.mem_nc_of_entries Mi hf ?_ ?_
  · rw [F.eszL_one, eszL_nil]; exact hbox
  · rintro ⟨p, ⟨⟩⟩ ⟨⟩
    rw [F.wordEqv_one, LetterFamily.wordEqv_nil, hM _ (F.eqv _ p).isLt]
    simp [Matrix.mul_apply, runit, onesVec, Matrix.one_apply]

end LetterFamily

/-! ### The physical sites as the kinds -/

/-- **The empty native object**: the zero range of the unit object. -/
def emptyObj {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) : NativeObject R :=
  (unitObj R).ofRange (0 : Matrix (unitObj R).X (Fin 0) ℂ) (Matrix.ext fun i _ => i.elim0)
    (by rw [Matrix.zero_mul]; exact zero_mem _)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}

variable (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)

/-- The encoder control of the site of a shore. -/
def shoreControl : (sh : Bool) → CheckerboardEncoderControl D.residuePalette sh
    (if sh then (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
      else (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q))
    D.presentation.field.complexEmbedding
  | false => DL.control
  | true => DR.control

/-- The kind of the site of a shore: `0` for the left shore (the mark kind), `1` for the right shore. -/
def shoreKind (sh : Bool) : ℕ := if sh then 1 else 0

/-- The object of a kind: the sites of the two shores, then the empty object. -/
def siteObjAt : ℕ → NativeObject D.residuePalette
  | 0 => siteObj DL.control
  | 1 => siteObj DR.control
  | _ + 2 => emptyObj D.residuePalette

/-- The size of a kind: `q` for the two sites, `0` beyond. -/
def siteSz (q : ℕ) : ℕ → ℕ
  | 0 => q
  | 1 => q
  | _ + 2 => 0

/-- **The kinds of an even certificate**: the physical sites of the two shores with the colours of the shores as
coordinates, then the empty object. -/
def siteKinds : KindObjs D.residuePalette where
  obj := siteObjAt DL DR
  sz := siteSz q
  eqv
    | 0 => Equiv.refl _
    | 1 => Equiv.refl _
    | _ + 2 => Equiv.refl _

variable {DL DR}

/-- The site kind of each shore has `q` coordinates. -/
theorem siteSz_shoreKind (sh : Bool) : siteSz q (shoreKind sh) = q := by cases sh <;> rfl

/-- The kind sizes of the sites are those of the layout `[q, q]`. -/
theorem siteSz_eq_getD (k : ℕ) : siteSz q k = [q, q].getD k 0 := by
  rcases k with _ | _ | k <;> rfl

/-- Every coordinate of a shore site kind is numbered below `q`. -/
theorem siteKinds_eqv (sh : Bool) (p : ((siteKinds DL DR).obj (shoreKind sh)).X) :
    (((siteKinds DL DR).eqv (shoreKind sh) p : Fin _) : ℕ) < q := by
  exact lt_of_lt_of_eq ((siteKinds DL DR).eqv (shoreKind sh) p).isLt (siteSz_shoreKind sh)

/-- **The site of a shore carries the coordinate COPY** (Section 42). -/
theorem siteKinds_copy (sh : Bool) :
    (coordinateCopy : Matrix (((siteKinds DL DR).obj (shoreKind sh)).X × ((siteKinds DL DR).obj (shoreKind sh)).X)
      ((siteKinds DL DR).obj (shoreKind sh)).X ℂ) ∈
      ((siteKinds DL DR).obj (shoreKind sh)).Hom
        (((siteKinds DL DR).obj (shoreKind sh)).tensor ((siteKinds DL DR).obj (shoreKind sh))) := by
  cases sh
  · exact copy_mem DL.control
  · exact copy_mem DR.control

/-- **The site of a shore carries the uniform vector** (Section 42, the nullary COPY and its bend). -/
theorem siteKinds_ones (Mi : MirrorData D.residuePalette) (sh : Bool) :
    onesVec ((siteKinds DL DR).obj (shoreKind sh)).X ∈
      (unitObj D.residuePalette).Hom ((siteKinds DL DR).obj (shoreKind sh)) := by
  cases sh
  · exact ones_mem Mi DL.control
  · exact ones_mem Mi DR.control

variable {C : D.RightEntranceCarriers DR.control period phasePeriod} {E : EvenTableLetters D DL DR C}
  {src : NativeSourceUnit period phasePeriod}

/-- **The strand of a shore passes through an old word as a native map of the site** (Section 14): the
passage of the word, read at the coordinates of the site, with the blocks of the passages of the letters. -/
theorem siteKinds_passage (Mi : MirrorData D.residuePalette) (sh : Bool) {V : Word} (Y : E.WordChain V src) :
    ∃ W : Matrix (WordAssign E.dim V × ((siteKinds DL DR).obj (shoreKind sh)).X)
        (((siteKinds DL DR).obj (shoreKind sh)).X × WordAssign E.dim V) ℂ,
      W ∈ (((siteKinds DL DR).obj (shoreKind sh)).tensor (OldTable.flatObj E V)).Hom
        ((OldTable.flatObj E V).tensor ((siteKinds DL DR).obj (shoreKind sh))) ∧
      ∀ t' j i t, W (t', j) (i, t) =
        wordBlock q (tableBlocksC E sh) V ((siteKinds DL DR).eqv (shoreKind sh) j : ℕ)
          ((siteKinds DL DR).eqv (shoreKind sh) i : ℕ) (WordAssign.toList V t') (WordAssign.toList V t) := by
  have hentry : ∀ (b : Bool) (j i : Fin q) (t' t : WordAssign E.dim V),
      letterWordPassage (E.passMatrix b) V (t', j) (i, t) =
        wordBlock q (tableBlocksC E b) V j i (WordAssign.toList V t') (WordAssign.toList V t) := by
    intro b j i t' t
    have h := passageBlock_letterWordPassage (E.passMatrix b) V j i t' t
    rw [show passageBlock (letterWordPassage (E.passMatrix b) V) j i t' t =
      letterWordPassage (E.passMatrix b) V (t', j) (i, t) from rfl] at h
    rw [h]
    exact wordBlock_congr_blocks V (fun x _ j' i' hj' hi' a b' ha hb' =>
      E.natBlock_passMatrix b x j' i' a b' hj' hi' ha hb') j i i.isLt _ _
      (WordAssign.valid_toList V t') (WordAssign.valid_toList V t)
  cases sh
  · exact ⟨letterWordPassage (E.passMatrix false) V, wordPassage_mem Mi Y false DL.control,
      fun t' j i t => hentry false j i t' t⟩
  · exact ⟨letterWordPassage (E.passMatrix true) V, wordPassage_mem Mi Y true DR.control,
      fun t' j i t => hentry true j i t' t⟩

end SymPlGH.Decision.Even.Exist
