module

public import SymPlGH.Even.Support.TableNames
public import SymPlGH.Even.Support.WordAppend
public import SymPlGH.Even.Support.CodeFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# Native maps between old words, read on index lists

Theorem 42.2 (the native category: spans of cyclic diagrams on replica charge words, a rigid dagger
category with scalar unit; native maps read in fixed orthonormal charts), with Section 14: the native object of
an old word `V` has the assignments of `V` as coordinates (`OldTable.flatObj`).

A function of two index lists is a native map `V → W` (`NativeE`) when its matrix on the assignments
(`eMat`) is a native map of the objects of the two words. Native maps are closed under sums, scalars, composition
(`NativeE.comp`, a sum over the valid index lists of the middle word), adjoints (`NativeE.adj`) and the tensor
product of concatenated words (`NativeE.tensor`, through the native joining of the assignments `flatJoin`). The
identity is native, actual states are native states (`NativeE.state`), compressions of actual placed maps are
native (`NativeE.compress`), and a map is native exactly when its bent state is (`NativeE.bend_iff`); in particular
the coordinate cups are native (`NativeE.cup`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

/-! ### Permutation matrices -/

section Perm

/-- The Kronecker product of permutation matrices is the permutation matrix of the product
    equivalence. -/
theorem permMat_kron {S T S' T' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] (e : S ≃ T)
    (e' : S' ≃ T') : permMat e ⊗ₖ permMat e' = permMat (Equiv.prodCongr e e') := by
  ext ⟨t, t'⟩ ⟨s, s'⟩
  simp only [Matrix.kroneckerMap_apply, permMat_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map_apply, Prod.mk.injEq]
  by_cases h₁ : e.symm t = s <;> by_cases h₂ : e'.symm t' = s' <;> simp [h₁, h₂]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The splitting of the coordinates of the word of a concatenation of native objects. -/
def appendEqv {β : Type} (M : β → NativeObject R) :
    ∀ v w : List β, (wordObj M (v ++ w)).X ≃ (wordObj M v).X × (wordObj M w).X
  | [], w => (Equiv.uniqueProd (wordObj M w).X Unit).symm
  | x :: v, w => ((Equiv.refl (M x).X).prodCongr (appendEqv M v w)).trans
      (Equiv.prodAssoc (M x).X (wordObj M v).X (wordObj M w).X).symm

/-- **The comparison of the word of a concatenation with the product of the words is the permutation matrix of the
splitting of coordinates.** -/
theorem wordAppendIso_eq_permMat {β : Type} (M : β → NativeObject R) :
    ∀ v w : List β, wordAppendIso M v w = permMat (appendEqv M v w)
  | [], _ => rfl
  | x :: v, w => by
    rw [wordAppendIso, wordAppendIso_eq_permMat M v w, assocMat_eq_permMat, permMat_conjTranspose,
      one_kron_permMat, permMat_mul]
    rfl

end Perm

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-! ### Joining assignments -/

/-- The list of an assignment of `V ++ W` is the concatenation of the lists of its two parts. -/
theorem toList_assignAppend {dim : ℕ → ℕ} (V W : Word) (t : WordAssign dim (V ++ W)) :
    WordAssign.toList (V ++ W) t =
      WordAssign.toList V (assignAppend V W t).1 ++ WordAssign.toList W (assignAppend V W t).2 := by
  have h := toList_assignAppend_symm (dim := dim) V W (assignAppend V W t).1 (assignAppend V W t).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h

/-- The assignment of an appended word at a split point is the appended assignments. -/
theorem wordAssignEquiv_appendEqv_symm :
    ∀ (V W : Word) (z₁ : (wordObj (OldTable.letterObj E) V).X) (z₂ : (wordObj (OldTable.letterObj E) W).X),
      OldTable.wordAssignEquiv E (V ++ W) ((appendEqv (OldTable.letterObj E) V W).symm (z₁, z₂)) =
        (assignAppend V W).symm (OldTable.wordAssignEquiv E V z₁, OldTable.wordAssignEquiv E W z₂)
  | [], _, _, _ => rfl
  | x :: V, W, (i, z₁), z₂ => by
    have ih := wordAssignEquiv_appendEqv_symm V W z₁ z₂
    change (i, OldTable.wordAssignEquiv E (V ++ W) ((appendEqv (OldTable.letterObj E) V W).symm (z₁, z₂))) =
      (i, (assignAppend V W).symm (OldTable.wordAssignEquiv E V z₁, OldTable.wordAssignEquiv E W z₂))
    rw [ih]

/-- The joining of the assignments of two old words into the assignments of the concatenation. -/
def flatJoin (V W : Word) : Matrix (WordAssign E.dim (V ++ W)) (WordAssign E.dim V × WordAssign E.dim W) ℂ :=
  permMat (assignAppend V W).symm

/-- The flat join matrix has entry `1` where the assignment splits as the given pair and `0`
    elsewhere. -/
theorem flatJoin_apply (V W : Word) (t : WordAssign E.dim (V ++ W)) (p : WordAssign E.dim V × WordAssign E.dim W) :
    flatJoin E V W t p = if assignAppend V W t = p then 1 else 0 := by
  rw [flatJoin, permMat_apply, Equiv.symm_symm]

/-- **The joining of assignments is native** (Theorem 42.2, the native category is monoidal): it is the comparison of
the words of the native letters, read in the coordinates of the old words. -/
theorem flatJoin_mem (Mi : MirrorData D.residuePalette) (V W : Word) :
    flatJoin E V W ∈ ((OldTable.flatObj E V).tensor (OldTable.flatObj E W)).Hom (OldTable.flatObj E (V ++ W)) := by
  have hA := OldTable.flatComparison_mem E (V ++ W)
  have hB := adjoint_mem Mi (wordAppendIso_mem (OldTable.letterObj E) Mi V W)
  have hC := adjoint_mem Mi (tensor_mem (OldTable.flatComparison_mem E V) (OldTable.flatComparison_mem E W))
  have h := comp_mem hC (comp_mem hB hA)
  have e : OldTable.flatComparison E (V ++ W) * ((wordAppendIso (OldTable.letterObj E) V W)ᴴ *
      (OldTable.flatComparison E V ⊗ₖ OldTable.flatComparison E W)ᴴ) = flatJoin E V W := by
    have c1 : OldTable.flatComparison E (V ++ W) = permMat (OldTable.wordAssignEquiv E (V ++ W)) := rfl
    have c2 : OldTable.flatComparison E V = permMat (OldTable.wordAssignEquiv E V) := rfl
    have c3 : OldTable.flatComparison E W = permMat (OldTable.wordAssignEquiv E W) := rfl
    rw [c1, c2, c3, wordAppendIso_eq_permMat, permMat_kron, permMat_conjTranspose, permMat_conjTranspose,
      permMat_mul, permMat_mul, flatJoin]
    congr 1
    refine Equiv.ext fun p => ?_
    obtain ⟨a, b⟩ := p
    simp only [Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
    rw [wordAssignEquiv_appendEqv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← e, ← Matrix.mul_assoc]
  exact h

/-- **The unit object is the object of the empty word**: the comparison of their single coordinates is native. -/
theorem flatUnit_mem :
    (Matrix.of fun (_ : (OldTable.flatObj E []).X) (_ : (unitObj D.residuePalette).X) => (1 : ℂ)) ∈
      (unitObj D.residuePalette).Hom (OldTable.flatObj E []) := by
  rw [mem_hom_iff]
  exact mem_nativeSpan_of_empty _ _ _ _ _

/-- The only valid assignment of the empty word is the empty list. -/
theorem valid_nil_eq {dim : ℕ → ℕ} {i : List ℕ} (h : Valid dim [] i) : i = [] := by
  cases h
  rfl

/-- A valid assignment of a one-letter word is a single entry below its dimension. -/
theorem valid_singleton_eq {dim : ℕ → ℕ} {a : Letter} {l : List ℕ} (h : Valid dim [a] l) :
    ∃ x, l = [x] ∧ x < dim a.1 := by
  rcases h with _ | ⟨h₀, rest⟩
  cases rest
  exact ⟨_, rfl, h₀⟩

/-! ### Native maps read on index lists -/

/-- The matrix of a function of index lists on the assignments of two old words. -/
def eMat (V W : Word) (f : List ℕ → List ℕ → ℂ) : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ :=
  Matrix.of fun o i => f (WordAssign.toList W o) (WordAssign.toList V i)

/-- **A native map between two old words, read on index lists** (Lemma 14.20). -/
def NativeE (V W : Word) (f : List ℕ → List ℕ → ℂ) : Prop :=
  eMat E V W f ∈ (OldTable.flatObj E V).Hom (OldTable.flatObj E W)

variable {E}

/-- The matrix of a function on index lists depends only on its values at valid lists. -/
theorem eMat_congr {V W : Word} {f g : List ℕ → List ℕ → ℂ}
    (h : ∀ o i, Valid E.dim W o → Valid E.dim V i → f o i = g o i) : eMat E V W f = eMat E V W g := by
  ext o i
  exact h _ _ (WordAssign.valid_toList W o) (WordAssign.valid_toList V i)

/-- Native kernels are invariant under changing the kernel off valid assignments. -/
theorem NativeE.congr {V W : Word} {f g : List ℕ → List ℕ → ℂ} (hf : NativeE E V W f)
    (h : ∀ o i, Valid E.dim W o → Valid E.dim V i → f o i = g o i) : NativeE E V W g := by
  unfold NativeE
  rw [← eMat_congr h]
  exact hf

/-- The zero kernel is native. -/
theorem NativeE.zero (V W : Word) : NativeE E V W (fun _ _ => 0) := by
  have e : eMat E V W (fun _ _ => 0) = 0 := by ext o i; rfl
  unfold NativeE
  rw [e]
  exact Submodule.zero_mem _

/-- Native kernels are closed under addition. -/
theorem NativeE.add {V W : Word} {f g : List ℕ → List ℕ → ℂ} (hf : NativeE E V W f) (hg : NativeE E V W g) :
    NativeE E V W (fun o i => f o i + g o i) := by
  have e : eMat E V W (fun o i => f o i + g o i) = eMat E V W f + eMat E V W g := by ext o i; rfl
  unfold NativeE
  rw [e]
  exact Submodule.add_mem _ hf hg

/-- Native kernels are closed under scalar multiplication. -/
theorem NativeE.smul {V W : Word} {f : List ℕ → List ℕ → ℂ} (c : ℂ) (hf : NativeE E V W f) :
    NativeE E V W (fun o i => c * f o i) := by
  have e : eMat E V W (fun o i => c * f o i) = c • eMat E V W f := by ext o i; rfl
  unfold NativeE
  rw [e]
  exact Submodule.smul_mem _ c hf

/-- Native kernels are closed under finite sums. -/
theorem NativeE.sum {V W : Word} {ι : Type} (s : Finset ι) {f : ι → List ℕ → List ℕ → ℂ}
    (hf : ∀ k ∈ s, NativeE E V W (f k)) : NativeE E V W (fun o i => ∑ k ∈ s, f k o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (NativeE.zero V W).congr fun _ _ _ _ => by simp
  | insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))).congr fun o i _ _ => ?_
    rw [Finset.sum_insert ha]

/-- The identity is native. -/
theorem NativeE.id (V : Word) : NativeE E V V (fun o i => if o = i then 1 else 0) := by
  have e : eMat E V V (fun o i => if o = i then 1 else 0) = 1 := by
    ext o i
    simp only [eMat, Matrix.of_apply, Matrix.one_apply]
    by_cases h : o = i
    · rw [ite_eq_left (congrArg _ h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (WordAssign.toList_injective V h'), ite_eq_right h]
  unfold NativeE
  rw [e]
  exact one_mem _

/-- **The composite of native maps is native**: the middle word is summed over its valid index lists. -/
theorem NativeE.comp {U V W : Word} {f g : List ℕ → List ℕ → ℂ} (hf : NativeE E U V f) (hg : NativeE E V W g) :
    NativeE E U W (fun o i => sumOver E.dim V (fun m => g o m * f m i)) := by
  have e : eMat E U W (fun o i => sumOver E.dim V (fun m => g o m * f m i)) = eMat E V W g * eMat E U V f := by
    ext o i
    simp only [eMat, Matrix.of_apply, Matrix.mul_apply]
    exact sumOver_eq_sum_wordAssign E.dim V _
  unfold NativeE
  rw [e]
  exact comp_mem hf hg

/-- **The adjoint of a native map is native.** -/
theorem NativeE.adj (Mi : MirrorData D.residuePalette) {V W : Word} {f : List ℕ → List ℕ → ℂ}
    (hf : NativeE E V W f) : NativeE E W V (fun o i => star (f i o)) := by
  have e : eMat E W V (fun o i => star (f i o)) = (eMat E V W f)ᴴ := by
    ext o i
    rfl
  unfold NativeE
  rw [e]
  exact adjoint_mem Mi hf

/-- **The tensor product of native maps is native** on the concatenated words. -/
theorem NativeE.tensor (Mi : MirrorData D.residuePalette) {V W V' W' : Word} {f g : List ℕ → List ℕ → ℂ}
    (hf : NativeE E V W f) (hg : NativeE E V' W' g) :
    NativeE E (V ++ V') (W ++ W')
      (fun o i => f (o.take W.length) (i.take V.length) * g (o.drop W.length) (i.drop V.length)) := by
  have e : eMat E (V ++ V') (W ++ W')
      (fun o i => f (o.take W.length) (i.take V.length) * g (o.drop W.length) (i.drop V.length)) =
      flatJoin E W W' * (eMat E V W f ⊗ₖ eMat E V' W' g) * (flatJoin E V V')ᴴ := by
    ext o i
    have hB : ∀ j, (flatJoin E V V')ᴴ j i = if assignAppend V V' i = j then 1 else 0 := by
      intro j
      rw [Matrix.conjTranspose_apply, flatJoin_apply]
      split_ifs <;> simp
    rw [Matrix.mul_apply, Fintype.sum_eq_single (assignAppend V V' i)
      (fun j hj => by rw [hB j, ite_eq_right (fun h => hj h.symm), mul_zero]), hB, ite_eq_left rfl, mul_one,
      Matrix.mul_apply, Fintype.sum_eq_single (assignAppend W W' o)
      (fun k hk => by rw [flatJoin_apply, ite_eq_right (fun h => hk h.symm), zero_mul]), flatJoin_apply,
      ite_eq_left rfl, one_mul, Matrix.kroneckerMap_apply]
    simp only [eMat, Matrix.of_apply]
    rw [toList_assignAppend W W' o, toList_assignAppend V V' i,
      List.take_left' (WordAssign.length_toList W _), List.take_left' (WordAssign.length_toList V _),
      List.drop_left' (WordAssign.length_toList W _), List.drop_left' (WordAssign.length_toList V _)]
  unfold NativeE
  rw [e]
  have h1 := tensor_mem hf hg
  have h2 := flatJoin_mem E Mi W W'
  have h3 := adjoint_mem Mi (flatJoin_mem E Mi V V')
  exact comp_mem h3 (comp_mem h1 h2)

/-- **An actual state is a native state** (Lemma 14.20). -/
theorem NativeE.state {V : Word} {e : List ℕ → E.K.K} (h : E.ActualState V e) :
    NativeE E [] V (fun o _ => E.K.complexEmbedding (e o)) := by
  have he : eMat E [] V (fun o _ => E.K.complexEmbedding (e o)) = OldTable.stateVec E V e := rfl
  unfold NativeE
  rw [he, OldTable.mem_unitHom_iff]
  exact Submodule.subset_span ⟨e, h, rfl⟩

/-- **A compressed actual placed map is native** (Theorem 14.1 and Lemma 14.20). -/
theorem NativeE.compress (U V : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    NativeE E U V (fun o i => E.K.complexEmbedding (SymPlGH.Record.Direct.compress E.ι E.fine E.embed U V G.table o i)) :=
  OldTable.compressMat_mem E U V G

/-- **A map is native exactly when its bent state is native** (Section 42). -/
theorem NativeE.bend_iff {V W : Word} {f : List ℕ → List ℕ → ℂ} :
    NativeE E V W f ↔
      NativeE E [] (WordNode.dualWord V ++ W) (fun o _ => f (o.drop V.length) (o.take V.length).reverse) := by
  have e : eMat E [] (WordNode.dualWord V ++ W) (fun o _ => f (o.drop V.length) (o.take V.length).reverse) =
      OldTable.bentVec E V W (eMat E V W f) := by
    ext t u
    simp only [eMat, Matrix.of_apply, OldTable.bentVec]
    have hl : (WordAssign.toList (dim := E.dim) (WordNode.dualWord V) (assignAppend (WordNode.dualWord V) W t).1).length =
        V.length := by
      rw [WordAssign.length_toList]
      simp [WordNode.dualWord]
    rw [toList_assignAppend, List.drop_left' hl, List.take_left' hl, WordAssign.toList_dualEquiv]
  unfold NativeE
  rw [e]
  exact OldTable.mem_hom_iff_bentVec E V W _

/-- **The coordinate cup of an old word is native**: the bent identity. -/
theorem NativeE.cup (V : Word) :
    NativeE E [] (WordNode.dualWord V ++ V)
      (fun o _ => if o.drop V.length = (o.take V.length).reverse then 1 else 0) := by
  have h := (NativeE.bend_iff (E := E) (V := V) (W := V) (f := fun o i => if o = i then (1 : ℂ) else 0)).1
    (NativeE.id V)
  exact h

end SymPlGH.Decision.Even.Exist
