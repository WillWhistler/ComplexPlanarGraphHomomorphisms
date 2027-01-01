module

public import SymPlGH.Evaluation.Ordinary.Record.LineTables
public import SymPlGH.Evaluation.Ordinary.Record.ClassRoleLaws
public import SymPlGH.Problem.ImaginaryUnitField
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic

/-!
# The record tables of the presented roles

Lemma 17.27 (the compiled diagram in class coordinates) and
Lemma 17.9. Given a dimension `dimC a` for every compiled letter,
class vectors `sv a C` and line vectors `lv a` on these coordinates, the edge matrix `U` and the
weights `wt`, the tables of the compiled expression have one letter per compiled letter and one
coupon per compiled role (`presTables`, `presRoles`). The class coordinates read on these tables
are `presCoords`, orthonormal when the vectors are (`presCoords_orthonormal`). The coupon of a role
is its presented matrix (`presEntryMat`, the matrix `presentedRole` of `ClassRoleLaws`), read in an
exact field `L` through a section `f` of the complex embedding of `L`: the complex reading of the
tables is the presented matrix (`presTables_hmat`), the hypothesis `hmat` of
`ordinaryValueIdentity`, as soon as `f` is a section on the finite set of the entries
(`presEntries`). These entries are algebraic when the vectors, `U` and `wt` are
(`presEntries_algebraic`), so one exact field with a conjugation covers them and any further finite
set of algebraic numbers (`exists_recordField_covering`). The coupon determines the role and every
coupon is the coupon of a role (`presRoles_coupon_roleOf`, `presRoles_roleOf_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open scoped Matrix BigOperators

/-- **An exact field covering finitely many algebraic numbers** (Lemma 17.26, the record field): an
exact field `L` with an embedding of `F` compatible with the complex embeddings, a section of the
complex embedding of `L` on the given numbers, and a field map of `L` reading as complex
conjugation. -/
theorem exists_recordField_covering (F : ExactFieldPresentation) (S : Finset ℂ)
    (alg : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ (L : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] L.K) (f : ℂ → L.K) (conj : L.K →+* L.K),
      (∀ x, L.complexEmbedding (φ x) = F.complexEmbedding x) ∧
      (∀ z ∈ S, L.complexEmbedding (f z) = z) ∧
      ∀ x, L.complexEmbedding (conj x) = star (L.complexEmbedding x) := by
  classical
  have root : ∀ z : ↥S, ∃ r : PlanarCounting.Statement.Qbar,
      SymPlGH.Bridge.qbarComplexEmbedding r = z := fun z =>
    SymPlGH.Statement.qbarEmbed_surjective_on_algebraic _ z (alg z z.2)
  choose r hr using root
  obtain ⟨G, φ, cj, -, hφ, hcj, -, hextra⟩ :=
    F.exists_conjugateFieldWithImaginaryUnit (Finset.univ.image r)
  have reach : ∀ z ∈ S, ∃ a : G.K, G.complexEmbedding a = z := by
    intro z hz
    obtain ⟨a, ha⟩ := hextra (r ⟨z, hz⟩) (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨a, ?_⟩
    change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar a) = z
    rw [ha, hr]
  refine ⟨G, φ, fun z => if h : ∃ a : G.K, G.complexEmbedding a = z then h.choose else 0, cj,
    fun x => ?_, fun z hz => ?_, hcj⟩
  · change SymPlGH.Bridge.qbarComplexEmbedding (G.intoQbar (φ x)) =
      SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar x)
    rw [hφ]
  · have h := reach z hz
    simp only [h, ↓reduceDIte]
    exact h.choose_spec

/-- Finite sums of algebraic numbers are algebraic. -/
theorem sum_fn_mem_algNum {γ α : Type} [Fintype γ] (g : γ → α → ℂ) (a : α) (h : ∀ c, g c a ∈ algNum) :
    (∑ c, g c) a ∈ algNum := by
  rw [Finset.sum_apply]
  exact sum_mem fun c _ => h c

variable (N : ℕ) (W : Type) [Fintype W]

/-- The dimension of a letter of the tables. -/
abbrev presDim (dimC : CompiledLetter N → ℕ) (a : Fin (Fintype.card (CompiledLetter N))) : ℕ :=
  dimC ((compiledLetterIdx N).symm a)

/-- The enumeration of the compiled roles. -/
def presRoleIdx : CompiledRole N W ≃ Fin (Fintype.card (CompiledRole N W)) := Fintype.equivFin _

/-- The coupon signature of the compiled roles with the words `words`. -/
def presSignature (words : W → List (LineLetter N)) :
    CouponSignature (Fintype.card (CompiledLetter N)) where
  coupons := Fintype.card (CompiledRole N W)
  input c := ((presRoleIdx N W).symm c).input.map (compiledLetterIdx N)
  output c := (((presRoleIdx N W).symm c).output words).map (compiledLetterIdx N)

/-- The type of the matrices of the roles over a ring `K`. -/
abbrev PresMats (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N)) (K : Type) :=
  ∀ k : CompiledRole N W, Matrix (WordIdx (presDim N dimC) ((k.output words).map (compiledLetterIdx N)))
    (WordIdx (presDim N dimC) (k.input.map (compiledLetterIdx N))) K

variable {N W}

/-- **The tables of the compiled roles** (Lemma 17.27): one letter per compiled letter, of
dimension `dimC`, one coupon per compiled role with the matrix `mat` of the role, and tags on every
letter resolving the identity. -/
def presTables (L : ExactFieldPresentation) (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N))
    (mat : PresMats N W dimC words L.K) (readers : Fin (Fintype.card (CompiledLetter N)) → ℕ)
    (tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L.K)
    (complete : ∀ a, ∑ i, tag a i = 1) : TypedRecordTables L where
  letters := Fintype.card (CompiledLetter N)
  dim := presDim N dimC
  signature := presSignature N W words
  mat c := mat ((presRoleIdx N W).symm c)
  readers := readers
  tag := tag
  complete := complete

/-- **The roles of the tables**: letters and coupons are the enumerations of the compiled letters
and roles. -/
def presRoles (L : ExactFieldPresentation) (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N))
    (mat : PresMats N W dimC words L.K) (readers : Fin (Fintype.card (CompiledLetter N)) → ℕ)
    (tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L.K)
    (complete : ∀ a, ∑ i, tag a i = 1) :
    CompiledRoles (presTables L dimC words mat readers tag complete) N W where
  words := words
  letter := compiledLetterIdx N
  coupon := presRoleIdx N W
  input_eq k := by simp [presTables, presSignature]
  output_eq k := by simp [presTables, presSignature]
  letter_injective := (compiledLetterIdx N).injective

section Roles

variable (L : ExactFieldPresentation) (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N))
  (mat : PresMats N W dimC words L.K) (readers : Fin (Fintype.card (CompiledLetter N)) → ℕ)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L.K)
  (complete : ∀ a, ∑ i, tag a i = 1)

/-- The role of a coupon. -/
def presRoleOf :
    Fin (presTables L dimC words mat readers tag complete).signature.coupons → CompiledRole N W :=
  (presRoleIdx N W).symm

/-- **Every coupon is the coupon of a role.** -/
theorem presRoles_coupon_roleOf (c : Fin (presTables L dimC words mat readers tag complete).signature.coupons) :
    (presRoles L dimC words mat readers tag complete).coupon (presRoleOf L dimC words mat readers tag complete c) =
      c :=
  (presRoleIdx N W).apply_symm_apply c

/-- **The coupon determines the role.** -/
theorem presRoles_roleOf_coupon (k : CompiledRole N W) :
    presRoleOf L dimC words mat readers tag complete ((presRoles L dimC words mat readers tag complete).coupon k) =
      k :=
  (presRoleIdx N W).symm_apply_apply k

/-- `(presTables L dimC words mat readers tag complete).letters` is nonzero. -/
instance presTables_letters_neZero : NeZero (presTables L dimC words mat readers tag complete).letters :=
  ⟨(Fintype.card_pos_iff.mpr ⟨CompiledLetter.even (N := N)⟩).ne'⟩

/-! ### Class coordinates on the tables -/

variable {n : ℕ} (sv : (a : CompiledLetter N) → Fin n → Fin (dimC a) → ℂ)
  (lv : (a : CompiledLetter N) → Fin (dimC a) → ℂ)

/-- **The class coordinates of the tables**: the class vectors `sv` and the line vectors `lv`,
read at the letters of the tables. -/
def presCoords :
    ClassCoords (presRoles L dimC words mat readers tag complete) (𝕜 := ℂ) (presDim N dimC) n where
  sort a C i := sv ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C i
  line ℓ i := lv ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine ℓ))) i

omit [Fintype W] in
/-- Orthonormality of sort vectors transports along equal letters. -/
theorem orth_of_eq_letter {a' a : CompiledLetter N} (h : a' = a)
    (ha : ∀ C D, ∑ i, star (sv a C i) * sv a D i = if C = D then 1 else 0) (C D : Fin n) :
    ∑ i, star (sv a' C i) * sv a' D i = if C = D then 1 else 0 := by
  subst h; exact ha C D

omit [Fintype W] in
/-- The normalization of line vectors transports along equal letters. -/
theorem norm_of_eq_letter {a' a : CompiledLetter N} (h : a' = a)
    (ha : ∑ i, star (lv a i) * lv a i = 1) : ∑ i, star (lv a' i) * lv a' i = 1 := by
  subst h; exact ha

/-- **The class coordinates are orthonormal** when the class vectors of the sort letters are
orthonormal and the line vectors are unit vectors. -/
theorem presCoords_orthonormal
    (heven : ∀ C D, ∑ i, star (sv .even C i) * sv .even D i = if C = D then 1 else 0)
    (hodd : ∀ o C D, ∑ i, star (sv (.odd o) C i) * sv (.odd o) D i = if C = D then 1 else 0)
    (hline : ∀ r d, ∑ i, star (lv (.line r d) i) * lv (.line r d) i = 1) :
    (presCoords L dimC words mat readers tag complete sv lv).Orthonormal where
  even C D := orth_of_eq_letter dimC sv ((compiledLetterIdx N).symm_apply_apply _) heven C D
  odd o C D := orth_of_eq_letter dimC sv ((compiledLetterIdx N).symm_apply_apply _) (hodd o) C D
  line ℓ := norm_of_eq_letter dimC lv ((compiledLetterIdx N).symm_apply_apply _) (hline ℓ.1 ℓ.2)

end Roles

/-! ### The presented matrices and their entries -/

section Entries

variable (F₀ : ExactFieldPresentation) (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N))
  {n : ℕ} (sv : (a : CompiledLetter N) → Fin n → Fin (dimC a) → ℂ)
  (lv : (a : CompiledLetter N) → Fin (dimC a) → ℂ) (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)

/-- The tables over `F₀` with zero coupons and one trivial tag per letter, which carry the
signature of the roles. -/
abbrev presSkeleton : TypedRecordTables F₀ :=
  presTables F₀ dimC words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => by simp)

/-- **The presented matrix of a role** (`presentedRole` of the class coordinates `sv`, `lv`). -/
def presEntryMat : PresMats N W dimC words ℂ := fun k =>
  presentedRole (presCoords F₀ dimC words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => by simp) sv lv)
    U wt k

open Classical in
/-- The finite set of the entries of the presented matrices. -/
def presEntries : Finset ℂ :=
  Finset.univ.biUnion fun k : CompiledRole N W => Finset.univ.biUnion fun i => Finset.univ.image fun j =>
    presEntryMat F₀ dimC words sv lv U wt k i j

/-- Every entry of a presented role matrix lies in the entry set of the presented tables. -/
theorem mem_presEntries (k : CompiledRole N W) (i j) :
    presEntryMat F₀ dimC words sv lv U wt k i j ∈ presEntries F₀ dimC words sv lv U wt := by
  classical
  unfold presEntries
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩

section Alg

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {dim : Fin T.letters → ℕ} {m : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim m)

omit [Fintype W] in
/-- With algebraic class coordinates, the letter vectors have algebraic entries. -/
theorem letterVec_mem_algNum (hs : ∀ a C i, cc.sort a C i ∈ algNum) (hl : ∀ ℓ i, cc.line ℓ i ∈ algNum)
    (a : CompiledLetter N) (cs : List (Fin m)) (i) : letterVec cc a cs i ∈ algNum := by
  cases a with
  | line r d => exact hl _ _
  | even => cases cs with
    | nil => exact zero_mem _
    | cons C _ => exact hs _ _ _
  | odd o => cases cs with
    | nil => exact zero_mem _
    | cons C _ => exact hs _ _ _

omit [Fintype W] in
/-- With algebraic class coordinates, the class product vectors have algebraic entries. -/
theorem wordVec_mem_algNum (hs : ∀ a C i, cc.sort a C i ∈ algNum) (hl : ∀ ℓ i, cc.line ℓ i ∈ algNum) :
    ∀ (w : List (CompiledLetter N)) (x : List (Fin T.letters)) (cs : List (Fin m)) (i),
      wordVec cc w x cs i ∈ algNum
  | [], [], _, _ => by simp only [wordVec]; exact one_mem _
  | [], _ :: _, _, _ => by simp only [wordVec]; exact zero_mem _
  | _ :: _, [], _, _ => by simp only [wordVec]; exact zero_mem _
  | a :: w, b :: x, cs, i => by
    simp only [wordVec]
    refine mul_mem ?_ (wordVec_mem_algNum hs hl w x _ _)
    split_ifs
    · exact letterVec_mem_algNum cc hs hl _ _ _
    · exact zero_mem _

/-- A sum of ket-bras of algebraic vectors has algebraic entries. -/
theorem ketBra_mem_algNum {ι α β : Type} [Fintype ι] (out : ι → α → ℂ) (inn : ι → β → ℂ)
    (ho : ∀ i a, out i a ∈ algNum) (hi : ∀ i b, inn i b ∈ algNum) (a : α) (b : β) :
    ketBra out inn a b ∈ algNum :=
  sum_mem fun i _ => mul_mem (ho i a) (star_mem_algNum (hi i b))

omit [Fintype W] in
/-- **The entries of a presented matrix are algebraic** when the class coordinates, the edge
matrix and the weights are. -/
theorem presentedRole_mem_algNum (hs : ∀ a C i, cc.sort a C i ∈ algNum) (hl : ∀ ℓ i, cc.line ℓ i ∈ algNum)
    (U : Fin m → Fin m → ℂ) (wt : LineLetter N → Fin m → ℂ)
    (hU : ∀ C D, U C D ∈ algNum) (hwt : ∀ ℓ C, wt ℓ C ∈ algNum) (k : CompiledRole N W) (i j) :
    presentedRole cc U wt k i j ∈ algNum := by
  have hwv : ∀ w cs i, wv cc w cs i ∈ algNum := fun w cs i => wordVec_mem_algNum cc hs hl w _ cs i
  cases k <;> simp only [presentedRole] <;>
    refine ketBra_mem_algNum _ _ (fun _ a => ?_) (fun _ b => ?_) i j
  case root.refine_1 => exact sum_fn_mem_algNum _ a fun _ => hwv _ _ _
  case root.refine_2 => exact one_mem _
  case copy.refine_1 => exact hwv _ _ a
  case copy.refine_2 => exact hwv _ _ b
  case counit.refine_1 => exact one_mem _
  case counit.refine_2 => exact hwv _ _ b
  case split.refine_1 => exact hwv _ _ a
  case split.refine_2 => exact hwv _ _ b
  case cup.refine_1 => exact hwv _ _ a
  case cup.refine_2 => exact hwv _ _ b
  case edge.refine_1 => exact sum_fn_mem_algNum _ a fun _ => mul_mem (hU _ _) (hwv _ _ a)
  case edge.refine_2 => exact hwv _ _ b
  case cap.refine_1 =>
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  case cap.refine_2 => exact hwv _ _ b
  case evenField.refine_1 => exact mul_mem (hwt _ _) (hwv _ _ a)
  case evenField.refine_2 => exact hwv _ _ b
  case oddField.refine_1 => exact mul_mem (hwt _ _) (hwv _ _ a)
  case oddField.refine_2 => exact hwv _ _ b
  case oddLeaf.refine_1 => exact hwt _ _
  case oddLeaf.refine_2 => exact hwv _ _ b
  case exch.refine_1 => exact hwv _ _ a
  case exch.refine_2 => exact hwv _ _ b
  case swap.refine_1 => exact hwv _ _ a
  case swap.refine_2 => exact hwv _ _ b
  case block.refine_1 => exact hwv _ _ a
  case block.refine_2 => exact hwv _ _ b

end Alg

/-- **The entries of the presented matrices are algebraic** when the class vectors, the line
vectors, the edge matrix and the weights are. -/
theorem presEntries_algebraic (hs : ∀ a C i, sv a C i ∈ algNum) (hl : ∀ a i, lv a i ∈ algNum)
    (hU : ∀ C D, U C D ∈ algNum) (hwt : ∀ ℓ C, wt ℓ C ∈ algNum) :
    ∀ z ∈ presEntries F₀ dimC words sv lv U wt, IsAlgebraic ℚ z := by
  classical
  intro z hz
  rw [← mem_algNum]
  simp only [presEntries, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨k, i, j, rfl⟩ := hz
  unfold presEntryMat
  have hs' : ∀ a C i, (presCoords F₀ dimC words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => by simp)
      sv lv).sort a C i ∈ algNum := fun a C i => hs ((compiledLetterIdx N).symm (compiledLetterIdx N a)) C i
  have hl' : ∀ ℓ i, (presCoords F₀ dimC words (fun _ => 0) (fun _ => 1) (fun _ _ => 1) (fun _ => by simp)
      sv lv).line ℓ i ∈ algNum := fun ℓ i =>
    hl ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine ℓ))) i
  exact presentedRole_mem_algNum _ hs' hl' U wt hU hwt k i j

end Entries

/-! ### The tables read through a section of the complex embedding -/

section Section

variable (F₀ L : ExactFieldPresentation) (dimC : CompiledLetter N → ℕ) (words : W → List (LineLetter N))
  {n : ℕ} (sv : (a : CompiledLetter N) → Fin n → Fin (dimC a) → ℂ)
  (lv : (a : CompiledLetter N) → Fin (dimC a) → ℂ) (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)
  (f : ℂ → L.K) (readers : Fin (Fintype.card (CompiledLetter N)) → ℕ)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L.K)
  (complete : ∀ a, ∑ i, tag a i = 1)

section Congr

variable {L₁ L₂ : ExactFieldPresentation} {mat₁ : PresMats N W dimC words L₁.K} {mat₂ : PresMats N W dimC words L₂.K}
  {readers₁ readers₂ : Fin (Fintype.card (CompiledLetter N)) → ℕ}
  {tag₁ : ∀ a, Fin (readers₁ a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L₁.K}
  {tag₂ : ∀ a, Fin (readers₂ a) → Matrix (Fin (presDim N dimC a)) (Fin (presDim N dimC a)) L₂.K}
  {complete₁ : ∀ a, ∑ i, tag₁ a i = 1} {complete₂ : ∀ a, ∑ i, tag₂ a i = 1}

/-- The product vectors of the class coordinates do not depend on the matrices and tags of the
tables. -/
theorem presWordVec_eq : ∀ (w : List (CompiledLetter N)) (x : List (Fin (Fintype.card (CompiledLetter N))))
    (cs : List (Fin n)) (i : WordIdx (presDim N dimC) x),
    wordVec (presCoords L₁ dimC words mat₁ readers₁ tag₁ complete₁ sv lv) w x cs i =
      wordVec (presCoords L₂ dimC words mat₂ readers₂ tag₂ complete₂ sv lv) w x cs i
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: w, b :: x, cs, i => by
    simp only [wordVec]
    rw [presWordVec_eq w x]
    rfl

/-- The presented matrices do not depend on the matrices and tags of the tables. -/
theorem presentedRole_presCoords_eq (k : CompiledRole N W) :
    presentedRole (presCoords L₁ dimC words mat₁ readers₁ tag₁ complete₁ sv lv) U wt k =
      presentedRole (presCoords L₂ dimC words mat₂ readers₂ tag₂ complete₂ sv lv) U wt k := by
  cases k <;> simp only [presentedRole, wv] <;>
  first
  | rfl
  | (congr 1; funext C i; exact presWordVec_eq dimC words sv lv _ _ _ _)

end Congr

/-- The presented matrices read in `L` through `f`. -/
abbrev presMatIn : PresMats N W dimC words L.K := fun k => (presEntryMat F₀ dimC words sv lv U wt k).map f

/-- The presented table of a cast coupon. -/
theorem presTables_cast (k : CompiledRole N W)
    (c : Fin (presTables L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).signature.coupons)
    (h : (presRoleIdx N W).symm c = k)
    (hu : (presTables L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).signature.input c =
      (CompiledRole.input k).map
        (presRoles L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).letter)
    (hv : (presTables L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).signature.output c =
      (CompiledRole.output (presRoles L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).words
        k).map (presRoles L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).letter) :
    Expr.value (presDim N dimC)
        (fun c => ((presTables L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).mat c).map
          L.complexEmbedding)
        (castExpr hu hv (Expr.coupon c)) =
      ((presEntryMat F₀ dimC words sv lv U wt k).map f).map L.complexEmbedding := by
  subst h
  rfl

/-- **The complex reading of the tables is the presented role matrix** (Theorem 17.23, the
hypothesis `hmat` of `ordinaryValueIdentity`), when `f` is a section of the complex embedding on the
entries. -/
theorem presTables_hmat (hf : ∀ z ∈ presEntries F₀ dimC words sv lv U wt, L.complexEmbedding (f z) = z)
    (k : CompiledRole N W) :
    roleValue (fun c => ((presTables L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete).mat
        c).map L.complexEmbedding) k =
      presentedRole (presCoords L dimC words (presMatIn F₀ L dimC words sv lv U wt f) readers tag complete sv lv)
        U wt k := by
  refine (presTables_cast F₀ L dimC words sv lv U wt f readers tag complete k _
    ((presRoleIdx N W).symm_apply_apply k) _ _).trans ?_
  ext i j
  simp only [Matrix.map_apply]
  exact (hf _ (mem_presEntries F₀ dimC words sv lv U wt k i j)).trans
    (congrFun (congrFun (presentedRole_presCoords_eq dimC words sv lv U wt (L₁ := F₀) (L₂ := L)
      (mat₁ := fun _ => 0) (readers₁ := fun _ => 1) (tag₁ := fun _ _ => 1) (complete₁ := fun _ => by simp)
      (mat₂ := presMatIn F₀ L dimC words sv lv U wt f) (tag₂ := tag) (complete₂ := complete) k) i) j)

end Section

end SymPlGH.Evaluation.Ordinary.TypedRecord
