module

public import SymPlGH.Decision.Even.Exist.RemColumns
public import SymPlGH.Decision.Even.Exist.EvenNames

/-!
# The remainders of an even certificate from its names

Section 42 (the letters of a certificate: the names `H_1, …, H_nN`, then the oriented table letters)
and Theorem 42.2 (one name for each class of simple summands of old words, with the tensor unit for zero).

A choice of names for the words of whole letters (`NameChoice`) is a list of minimal native projections of old words,
pairwise inequivalent and inequivalent to the unit, each occurring in a word of whole letters, such that every minimal
native projection of a word of whole letters is equivalent to the unit or to one of them. The names of an even table
give one (`exists_nameChoice`): the classes of `EvenNames` that occur in words of whole letters, without the class of
the unit. A choice of names gives the remainders of the certificate (`NameChoice.remData`): the names first, with the
columns of isometries onto the ranges of their projections, then the oriented whole letters with their coordinate
columns, then empty remainders; they satisfy the laws of the names, of the whole letters and of completeness
(`NameChoice.remData_names`, `NameChoice.remData_letters`, `NameChoice.remData_complete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (wl : ℕ → Word) (n : ℕ)

/-- **A choice of names for the words of whole letters** (Theorem 42.2): minimal native projections `p r` of old words
`Z r`, pairwise inequivalent and inequivalent to the unit, each occurring in a word of whole letters, such that every
minimal native projection of a word of whole letters is equivalent to the unit or to one of them. -/
structure NameChoice where
  nN : ℕ
  Z : Fin nN → Word
  p : ∀ r, Matrix (WordAssign E.dim (Z r)) (WordAssign E.dim (Z r)) ℂ
  minimal : ∀ r, (OldTable.flatObj E (Z r)).IsMinimal (p r)
  distinct : ∀ r r', Equivalent (OldTable.flatObj E (Z r)) (OldTable.flatObj E (Z r')) (p r) (p r') → r = r'
  notUnit : ∀ r, ¬ Equivalent (OldTable.flatObj E []) (OldTable.flatObj E (Z r)) 1 (p r)
  occurs : ∀ r, ∃ W : RemData.WholeWords n, ∃ w : Matrix (OldTable.flatObj E (expandW wl W.1)).X
      (OldTable.flatObj E (Z r)).X ℂ, w ∈ (OldTable.flatObj E (Z r)).Hom (OldTable.flatObj E (expandW wl W.1)) ∧
    wᴴ * w = p r
  complete : ∀ W : RemData.WholeWords n, ∀ e : Matrix (OldTable.flatObj E (expandW wl W.1)).X
      (OldTable.flatObj E (expandW wl W.1)).X ℂ, (OldTable.flatObj E (expandW wl W.1)).IsMinimal e →
    Equivalent (OldTable.flatObj E (expandW wl W.1)) (OldTable.flatObj E []) e 1 ∨
      ∃ r, Equivalent (OldTable.flatObj E (expandW wl W.1)) (OldTable.flatObj E (Z r)) e (p r)

/-- The oriented letter of a remainder after the names. -/
def letterOf (nN r : ℕ) : Letter := ((r - nN) / 2, decide ((r - nN) % 2 = 1))

/-- The letter of the piece remainder of a letter is that letter. -/
theorem letterOf_pieceRem (nN : ℕ) (a : Letter) : letterOf nN (pieceRem nN a) = a := by
  obtain ⟨x, b⟩ := a
  cases b
  · refine Prod.ext ?_ ?_
    · simp only [letterOf, pieceRem, Bool.false_eq_true, ite_false]; omega
    · simp only [letterOf, pieceRem, Bool.false_eq_true, ite_false, decide_eq_false_iff_not]; omega
  · refine Prod.ext ?_ ?_
    · simp only [letterOf, pieceRem, ite_true]; omega
    · simp only [letterOf, pieceRem, ite_true, decide_eq_true_eq]; omega

/-- The piece remainder of every letter is at least the number of names. -/
theorem pieceRem_ge (nN : ℕ) (a : Letter) : nN ≤ pieceRem nN a := by
  unfold pieceRem; split_ifs <;> omega

/-- The remainder of every letter below `n` is below `nN + 2n`. -/
theorem pieceRem_lt {nN : ℕ} (a : Letter) (ha : a.1 < n) : pieceRem nN a < nN + 2 * n := by
  unfold pieceRem; split_ifs <;> omega

namespace NameChoice

variable {E wl n} (NC : NameChoice E wl n)

/-- The host word of a remainder. -/
def host (r : ℕ) : Word :=
  if h : r < NC.nN then NC.Z ⟨r, h⟩ else if r < NC.nN + 2 * n then wholeWord wl (letterOf NC.nN r) else []

/-- The size of a remainder. -/
def sz (r : ℕ) : ℕ :=
  if h : r < NC.nN then isoRank (NC.p ⟨r, h⟩) else if r < NC.nN + 2 * n then wholeDim E.dim wl (letterOf NC.nN r).1
  else 0

/-- The columns of a remainder. -/
def vec (r : ℕ) : List ℕ → ℕ → ℂ :=
  if h : r < NC.nN then rangeCol (NC.Z ⟨r, h⟩) (NC.p ⟨r, h⟩) else if r < NC.nN + 2 * n then
    letterCol E wl (letterOf NC.nN r) else fun _ _ => 0

/-- The host of a name is its old word. -/
theorem host_name {r : ℕ} (h : r < NC.nN) : NC.host r = NC.Z ⟨r, h⟩ := by simp [host, h]
/-- The size of a name is the rank of its projection. -/
theorem sz_name {r : ℕ} (h : r < NC.nN) : NC.sz r = isoRank (NC.p ⟨r, h⟩) := by simp [sz, h]
/-- The column of a name is the range column of its projection. -/
theorem vec_name {r : ℕ} (h : r < NC.nN) : NC.vec r = rangeCol (NC.Z ⟨r, h⟩) (NC.p ⟨r, h⟩) := by simp [vec, h]

/-- The host of a whole letter remainder is the whole word of the letter. -/
theorem host_letter {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : r < NC.nN + 2 * n) :
    NC.host r = wholeWord wl (letterOf NC.nN r) := by simp [host, h₁, h₂]
/-- The size of a letter remainder is the whole dimension of the letter. -/
theorem sz_letter {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : r < NC.nN + 2 * n) :
    NC.sz r = wholeDim E.dim wl (letterOf NC.nN r).1 := by simp [sz, h₁, h₂]
/-- The column of a whole letter remainder is the letter column. -/
theorem vec_letter {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : r < NC.nN + 2 * n) :
    NC.vec r = letterCol E wl (letterOf NC.nN r) := by simp [vec, h₁, h₂]

/-- Past the letters the host is empty. -/
theorem host_out {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : ¬ r < NC.nN + 2 * n) : NC.host r = [] := by
  simp [host, h₁, h₂]
/-- Remainders beyond the names and letters have size zero. -/
theorem sz_out {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : ¬ r < NC.nN + 2 * n) : NC.sz r = 0 := by simp [sz, h₁, h₂]
/-- Past the letters the column is zero. -/
theorem vec_out {r : ℕ} (h₁ : ¬ r < NC.nN) (h₂ : ¬ r < NC.nN + 2 * n) : NC.vec r = fun _ _ => 0 := by
  simp [vec, h₁, h₂]

/-- Every name projection is self-adjoint. -/
theorem p_herm (r : Fin NC.nN) : (NC.p r)ᴴ = NC.p r := (NC.minimal r).proj.herm
/-- Every name projection is idempotent. -/
theorem p_idem (r : Fin NC.nN) : NC.p r * NC.p r = NC.p r := (NC.minimal r).proj.idem

/-- The vector of every remainder is an isometry into its host. -/
theorem isoP (r : ℕ) : IsoP E (NC.host r) (NC.sz r) (NC.vec r) := by
  by_cases h₁ : r < NC.nN
  · rw [NC.host_name h₁, NC.sz_name h₁, NC.vec_name h₁]
    exact rangeCol_iso (NC.p_herm _) (NC.p_idem _)
  · by_cases h₂ : r < NC.nN + 2 * n
    · rw [NC.host_letter h₁ h₂, NC.sz_letter h₁ h₂, NC.vec_letter h₁ h₂]
      exact letterCol_iso _
    · rw [NC.host_out h₁ h₂, NC.sz_out h₁ h₂, NC.vec_out h₁ h₂]
      exact zeroCol_iso _

/-- The vector of every remainder is a projection onto its image in the host. -/
theorem proj_p (r : ℕ) : ProjP E (NC.host r) (NC.sz r) (NC.vec r) := by
  by_cases h₁ : r < NC.nN
  · rw [NC.host_name h₁, NC.sz_name h₁, NC.vec_name h₁]
    unfold ProjP
    rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
    exact (NC.minimal _).proj.mem
  · by_cases h₂ : r < NC.nN + 2 * n
    · rw [NC.host_letter h₁ h₂, NC.sz_letter h₁ h₂, NC.vec_letter h₁ h₂]
      exact letterCol_projP _
    · rw [NC.host_out h₁ h₂, NC.sz_out h₁ h₂, NC.vec_out h₁ h₂]
      exact zeroCol_projP _

/-- **The remainders of the certificate from a choice of names.** -/
def remData : RemData E where
  host := NC.host
  sz := NC.sz
  vec := NC.vec
  iso := NC.isoP
  proj := NC.proj_p

/-- **The names of a choice are the names among its remainders.** -/
theorem remData_names : NC.remData.Names NC.nN := by
  refine ⟨fun r h => ?_, fun r h r' h' => ?_, fun r h => ?_⟩
  · show MinP E (NC.host r) (NC.sz r) (NC.vec r)
    rw [NC.host_name h, NC.sz_name h, NC.vec_name h]
    unfold MinP
    rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
    exact NC.minimal _
  · show EquivP E (NC.host r) (NC.sz r) (NC.vec r) (NC.host r') (NC.sz r') (NC.vec r') → r = r'
    rw [NC.host_name h, NC.sz_name h, NC.vec_name h, NC.host_name h', NC.sz_name h', NC.vec_name h']
    unfold EquivP
    rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _), rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
    intro he
    exact congrArg Fin.val (NC.distinct _ _ he)
  · show ¬ UnitP E (NC.host r) (NC.sz r) (NC.vec r)
    rw [NC.host_name h, NC.sz_name h, NC.vec_name h]
    unfold UnitP
    rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
    exact NC.notUnit _

/-- **The whole letters of a choice are the whole letters among its remainders.** -/
theorem remData_letters : NC.remData.Letters wl NC.nN n := by
  refine ⟨fun x hx b => ?_, fun x hx b => ?_, fun x hx b l j => ?_⟩
  · show NC.host (pieceRem NC.nN (x, b)) = _
    rw [NC.host_letter (by have := pieceRem_ge NC.nN (x, b); omega) (pieceRem_lt n (x, b) hx), letterOf_pieceRem]
  · show NC.sz (pieceRem NC.nN (x, b)) = _
    rw [NC.sz_letter (by have := pieceRem_ge NC.nN (x, b); omega) (pieceRem_lt n (x, b) hx), letterOf_pieceRem]
  · show NC.vec (pieceRem NC.nN (x, b)) l j = _
    rw [NC.vec_letter (by have := pieceRem_ge NC.nN (x, b); omega) (pieceRem_lt n (x, b) hx), letterOf_pieceRem]
    rfl

/-- A minimal projection of a word equivalent to the range projection of columns, as a statement about plain
arguments. -/
def EqvP (Wd : Word) (e : Matrix (OldTable.flatObj E Wd).X (OldTable.flatObj E Wd).X ℂ) (V : Word) (d : ℕ)
    (v : List ℕ → ℕ → ℂ) : Prop :=
  Equivalent (OldTable.flatObj E Wd) (OldTable.flatObj E V) e (colMat E V d v * (colMat E V d v)ᴴ)

/-- The range projection of columns occurs in a word of whole letters, as a statement about plain arguments. -/
def OccP (V : Word) (d : ℕ) (v : List ℕ → ℕ → ℂ) : Prop :=
  ∃ W : RemData.WholeWords n, ∃ w : Matrix (OldTable.flatObj E (expandW wl W.1)).X (OldTable.flatObj E V).X ℂ,
    w ∈ (OldTable.flatObj E V).Hom (OldTable.flatObj E (expandW wl W.1)) ∧
      wᴴ * w = colMat E V d v * (colMat E V d v)ᴴ

/-- **A choice of names is complete for the words of whole letters among its remainders.** -/
theorem remData_complete : NC.remData.Complete wl NC.nN n := by
  refine ⟨fun r h => ?_, fun W e he => ?_⟩
  · have hocc : OccP (E := E) (wl := wl) (n := n) (NC.host r) (NC.sz r) (NC.vec r) := by
      rw [NC.host_name h, NC.sz_name h, NC.vec_name h]
      unfold OccP
      rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
      exact NC.occurs _
    obtain ⟨W, w, hw, hww⟩ := hocc
    have hiso : (colMat E (NC.host r) (NC.sz r) (NC.vec r))ᴴ * colMat E (NC.host r) (NC.sz r) (NC.vec r) = 1 :=
      NC.isoP r
    refine ⟨W, w * colMat E (NC.host r) (NC.sz r) (NC.vec r), comp_mem (NC.remData.inclO_mem r) hw, ?_⟩
    calc (w * colMat E (NC.host r) (NC.sz r) (NC.vec r))ᴴ * (w * colMat E (NC.host r) (NC.sz r) (NC.vec r)) =
        (colMat E (NC.host r) (NC.sz r) (NC.vec r))ᴴ * (wᴴ * w) * colMat E (NC.host r) (NC.sz r) (NC.vec r) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((colMat E (NC.host r) (NC.sz r) (NC.vec r))ᴴ * colMat E (NC.host r) (NC.sz r) (NC.vec r)) *
          ((colMat E (NC.host r) (NC.sz r) (NC.vec r))ᴴ * colMat E (NC.host r) (NC.sz r) (NC.vec r)) := by
          rw [hww]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hiso, Matrix.one_mul]
  · rcases NC.complete W e he with h | ⟨r, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨r.val, r.isLt, ?_⟩
      have heq : EqvP (E := E) (expandW wl W.1) e (NC.host r.val) (NC.sz r.val) (NC.vec r.val) := by
        rw [NC.host_name r.isLt, NC.sz_name r.isLt, NC.vec_name r.isLt]
        unfold EqvP
        rw [rangeCol_proj (NC.p_herm _) (NC.p_idem _)]
        exact hr
      exact heq

end NameChoice

variable {E}

/-- **The names of an even table give a choice of names for the words of whole letters** (Theorem 42.2): the classes
of the names that occur in words of whole letters, without the class of the unit. -/
theorem exists_nameChoice (Mi : MirrorData D.residuePalette) (hEN : EvenNames E) (wl : ℕ → Word) (n : ℕ) :
    Nonempty (NameChoice E wl n) := by
  classical
  obtain ⟨nE, Z, p, hmin, hdist, hcomp⟩ := hEN
  obtain ⟨i₀, h₀⟩ := hcomp [] 1 isMinimal_one_empty
  let Occ : Fin nE → Prop := fun i => ∃ W : RemData.WholeWords n, ∃ e : Matrix (OldTable.flatObj E (expandW wl W.1)).X
      (OldTable.flatObj E (expandW wl W.1)).X ℂ, (OldTable.flatObj E (expandW wl W.1)).IsMinimal e ∧
    Equivalent (OldTable.flatObj E (expandW wl W.1)) (OldTable.flatObj E (Z i)) e (p i)
  let S : Finset (Fin nE) := Finset.univ.filter fun i => i ≠ i₀ ∧ Occ i
  let σ : Fin S.card → Fin nE := fun r => (S.equivFin.symm r).val
  have hσS : ∀ r, σ r ≠ i₀ ∧ Occ (σ r) := fun r => by
    have h := (S.equivFin.symm r).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have hσinj : Function.Injective σ := fun r r' h => S.equivFin.symm.injective (Subtype.ext h)
  have hσsurj : ∀ i, i ≠ i₀ → Occ i → ∃ r, σ r = i := fun i hi ho => by
    have hiS : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, ho⟩
    exact ⟨S.equivFin ⟨i, hiS⟩, by simp only [σ, Equiv.symm_apply_apply]⟩
  refine ⟨⟨S.card, fun r => Z (σ r), fun r => p (σ r), fun r => hmin _, fun r r' h => hσinj (hdist _ _ h),
    fun r h => ?_, fun r => ?_, fun W e he => ?_⟩⟩
  · have h' : Equivalent (OldTable.flatObj E (Z i₀)) (OldTable.flatObj E (Z (σ r))) (p i₀) (p (σ r)) :=
      Equivalent.trans (hmin i₀).proj (hmin _).proj (Equivalent.symm Mi h₀) h
    exact (hσS r).1 (hdist _ _ h').symm
  · obtain ⟨W, e, -, u, hu, -, h₂⟩ := (hσS r).2
    exact ⟨W, uᴴ, adjoint_mem Mi hu, by rw [conjTranspose_conjTranspose]; exact h₂⟩
  · obtain ⟨i, hi⟩ := hcomp _ e he
    by_cases hi0 : i = i₀
    · subst hi0
      exact Or.inl (Equivalent.trans he.proj isMinimal_one_empty.proj hi (Equivalent.symm Mi h₀))
    · obtain ⟨r, rfl⟩ := hσsurj i hi0 ⟨W, e, he, hi⟩
      exact Or.inr ⟨r, hi⟩

end SymPlGH.Decision.Even.Exist
