module

public import SymPlGH.Decision.Even.Exist.NamePaths
public import SymPlGH.Decision.Even.Exist.WordFill
public import SymPlGH.Decision.Even.CertCompl

/-!
# The columns of the names of an even certificate

Section 42 (for each name one old word `Z_i` and one of its decomposition columns `v_i : H_i → Z_i`), with the
name roles of a shape (`CertCompl.lean`). A block system laid out in the decomposition lists of a
shape (`BlockSys.Laid`) makes every path of the block system a well-formed path of the shape ending at the same code
(`BlockSys.pathOK_of`). Along such a path the column `v_n` of the shape is the flat read of a native isometry on the
word of remainders of the path (`BlockSys.exists_nameColumn`): one step is `(v ⊗ 1_y) e†`, an isometry since the
block `e` is a coisometry (`BlockSys.vMStep_flat`, `BlockSys.exists_column`). The generator
`Γ_e = (v_n ⊗ 1_y) e† v_k†` of the shape is the flat read of the corresponding native map (`BlockSys.gammaMat_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette)

/-- The flat read of the adjoint left unitor of the unit is the identity of size one. -/
theorem flat_lunit_adj : (Q.family K).flat [.rem 0] [] (lunit (unitObj D.residuePalette))ᴴ = fid 1 := by
  funext i j
  simp only [LetterFamily.flat, fid]
  by_cases h : i < 1 ∧ j < 1
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    have e1 : eszL (Q.family K).sz [] = 1 := eszL_nil _
    have e2 : eszL (Q.family K).sz [ELtr.rem 0] = 1 := by simp [eszL, LetterFamily.sz]
    rw [dite_eq_left ⟨by rw [e1]; exact Nat.one_pos, by rw [e2]; exact Nat.one_pos⟩]
    refine (LetterFamily.lunit_unit_adj_apply _ _).trans ?_
    simp
  · rw [dite_eq_right (by intro h'; apply h; simp [eszL, LetterFamily.sz] at h'; omega)]
    split_ifs with h'
    · exact absurd ⟨by omega, by omega⟩ h
    · rfl

end RemData

namespace BlockSys

variable {Q : RemData E} {K : KindObjs D.residuePalette} {nN n : ℕ} (bs : BlockSys Q K nN n)

/-- **A block system laid out in a shape** (Section 42): the sizes of the remainders are the dimensions of the shape,
the letters of the roles are the `n` whole letters with the dimensions of their remainders, the remainder of an
oriented letter is its piece remainder, and the decomposition list of a name or the unit and a letter lists the codes
of the blocks, with old slots of their sizes holding the flat reads of the blocks. -/
structure Laid (s : Shape) (A : ℕ → FM) (R : EvenRoles) (Pr : PRoles) : Prop where
  dim : ∀ r, Q.sz r = s.dim r
  len : R.letters.length = n
  rem : ∀ y : Letter, y.1 < n → Pr.rem y = pieceRem nN y
  rdim : ∀ y : Letter, y.1 < n → R.dim y.1 = s.dim (pieceRem nN y)
  eblk : ∀ c ≤ nN, ∀ y : Letter, y.1 < n → ∃ slot : Fin (bs.m c y) → ℕ,
    s.eblk c (pieceRem nN y) = List.ofFn (fun k => (bs.code c y k, [0], slot k)) ∧
    ∀ k, slot k < s.mats.length ∧ s.rows (slot k) = dimC s (bs.code c y k) ∧
      s.cols (slot k) = dimC s c * dimC s (pieceRem nN y + 1) ∧
      s.mat A (slot k) = (Q.family K).flat [.rem c, .rem (pieceRem nN y + 1)] [.rem (bs.code c y k)] (bs.e c y k)

variable {s : Shape} {A : ℕ → FM} {R : EvenRoles} {Pr : PRoles}

/-- A block read on the concatenation of the one-letter words of the name and the letter. -/
def eApp (c : ℕ) (y : Letter) (k : Fin (bs.m c y)) : Matrix (wordObj (Q.family K).obj [.rem (bs.code c y k)]).X
    (wordObj (Q.family K).obj ([.rem c] ++ [.rem (pieceRem nN y + 1)])).X ℂ := bs.e c y k

/-- Every block column `eApp c y k` lies among the maps of the family. -/
theorem eApp_mem (c : ℕ) (y : Letter) (k : Fin (bs.m c y)) :
    bs.eApp c y k ∈ (wordObj (Q.family K).obj ([.rem c] ++ [.rem (pieceRem nN y + 1)])).Hom
      (wordObj (Q.family K).obj [.rem (bs.code c y k)]) := bs.mem c y k

/-- Every block column `eApp c y k` in range is a coisometry. -/
theorem eApp_coiso {c : ℕ} (hc : c ≤ nN) {y : Letter} (hy : y.1 < n) (k : Fin (bs.m c y)) :
    bs.eApp c y k * (bs.eApp c y k)ᴴ = 1 := bs.coiso c hc y hy k

/-- Under the layout facts, the code dimension of the remainder of a letter is its role dimension. -/
theorem dimC_letter (hl : bs.Laid s A R Pr) {y : Letter} (hy : y.1 < n) :
    dimC s (pieceRem nN y + 1) = R.dim y.1 := by
  rw [hl.rdim y hy]
  simp [dimC]

/-- Under the layout facts, every step entry in range is the block code with its slot. -/
theorem stepEntry_eq (hl : bs.Laid s A R Pr) {c : ℕ} (hc : c ≤ nN) {y : Letter} (hy : y.1 < n) {k : ℕ}
    (hk : k < bs.m c y) :
    ∃ sl, stepEntry s Pr c (y, k) = (bs.code c y ⟨k, hk⟩, [0], sl) ∧ sl < s.mats.length ∧
      s.rows sl = dimC s (bs.code c y ⟨k, hk⟩) ∧ s.cols sl = dimC s c * dimC s (pieceRem nN y + 1) ∧
      s.mat A sl = (Q.family K).flat [.rem c, .rem (pieceRem nN y + 1)] [.rem (bs.code c y ⟨k, hk⟩)]
        (bs.e c y ⟨k, hk⟩) := by
  obtain ⟨slot, heb, hsl⟩ := hl.eblk c hc y hy
  refine ⟨slot ⟨k, hk⟩, ?_, hsl ⟨k, hk⟩⟩
  simp [stepEntry, hl.rem y hy, heb, hk]

/-- The step of `(y, k)` from `c` is the block code of `(c, y, k)`. -/
theorem step_eq {c : ℕ} {y : Letter} {k : ℕ} (hk : k < bs.m c y) : bs.step c (y, k) = bs.code c y ⟨k, hk⟩ := by
  simp only [step]
  exact dite_eq_left hk

/-- Under the laid blocks, one path check step from a successful state follows the block step. -/
theorem pathStepB_eq (hl : bs.Laid s A R Pr) {c : ℕ} (hc : c ≤ nN) {y : Letter} {k : ℕ} (hy : y.1 < n)
    (hk : k < bs.m c y) : pathStepB s R Pr (c, true) (y, k) = (bs.step c (y, k), true) := by
  obtain ⟨sl, he, hsl, hr, hcl, -⟩ := bs.stepEntry_eq hl hc hy hk
  obtain ⟨slot, heb, -⟩ := hl.eblk c hc y hy
  have hd := bs.dimC_letter hl hy
  have hlen : (s.eblk c (Pr.rem y)).length = bs.m c y := by rw [hl.rem y hy, heb, List.length_ofFn]
  simp only [pathStepB, he, bs.step_eq hk, Prod.mk.injEq, true_and, Bool.and_eq_true, decide_eq_true_eq,
    slotSizeB, hl.len, hlen]
  exact ⟨⟨hy, hk⟩, ⟨hsl, hr⟩, by rw [hcl, hd]⟩

/-- Under the laid blocks, the path check along a valid path follows the block steps and succeeds. -/
theorem foldl_pathStepB (hl : bs.Laid s A R Pr) : ∀ (path : List (Letter × ℕ)) (c : ℕ), c ≤ nN →
    bs.PathOK c path → path.foldl (pathStepB s R Pr) (c, true) = (path.foldl bs.step c, true)
  | [], _, _, _ => rfl
  | (y, k) :: ps, c, hc, ⟨hy, hk, hok⟩ => by
    rw [List.foldl_cons, List.foldl_cons, bs.pathStepB_eq hl hc hy hk]
    exact foldl_pathStepB hl ps _ (bs.step_le _) hok

/-- **A path of the block system is a well-formed path of the shape** ending at the same code (Section 42). -/
theorem pathOK_of (hl : bs.Laid s A R Pr) {path : List (Letter × ℕ)} (hok : bs.PathOK 0 path) :
    pathOK s R Pr path = true ∧ (vState s R Pr path).1 = bs.endCode path := by
  have h := bs.foldl_pathStepB hl path 0 (Nat.zero_le _) hok
  refine ⟨by rw [pathOK, h], ?_⟩
  rw [vState, foldl_vState_fst (s := s) (R := R) (Q := Pr) path (0, 1, [(1, 1, 0)]) (0, true) rfl, h]
  rfl

/-- **One step of a column is the flat read of `(v ⊗ 1_y) e†`** (Section 42). -/
theorem vMStep_flat (hl : bs.Laid s A R Pr) (lay : EvenLayout) {c : ℕ} (hc : c ≤ nN) {y : Letter} (hy : y.1 < n)
    {k : ℕ} (hk : k < bs.m c y) {W₀ : List ELtr}
    (v : Matrix (wordObj (Q.family K).obj W₀).X (wordObj (Q.family K).obj [.rem c]).X ℂ) :
    vMStep s R Pr ((evenAug s lay).mat A) (c, eszL (Q.family K).sz W₀, (Q.family K).flat [.rem c] W₀ v) (y, k) =
      (bs.code c y ⟨k, hk⟩, eszL (Q.family K).sz (W₀ ++ [.rem (pieceRem nN y + 1)]),
        (Q.family K).flat [.rem (bs.code c y ⟨k, hk⟩)] (W₀ ++ [.rem (pieceRem nN y + 1)])
          (((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)])ᴴ *
            (v ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
              (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ)) *
            (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)] * (bs.eApp c y ⟨k, hk⟩)ᴴ)) := by
  obtain ⟨sl, he, hsl, -, -, hmat⟩ := bs.stepEntry_eq hl hc hy hk
  have hdim := hl.dim
  have hd := bs.dimC_letter hl hy
  have hm : (evenAug s lay).mat A sl = (Q.family K).flat [.rem c, .rem (pieceRem nN y + 1)]
      [.rem (bs.code c y ⟨k, hk⟩)] (bs.e c y ⟨k, hk⟩) := by
    rw [evenAug_mat_old s lay A hsl, hmat]
  have h1 : (Q.family K).flat ([.rem c] ++ [.rem (pieceRem nN y + 1)]) (W₀ ++ [.rem (pieceRem nN y + 1)])
      (((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)])ᴴ *
        (v ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
          (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ)) *
        (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)]) =
      fkron (eszL (Q.family K).sz W₀) (eszL (Q.family K).sz [.rem c])
        (eszL (Q.family K).sz [.rem (pieceRem nN y + 1)]) (eszL (Q.family K).sz [.rem (pieceRem nN y + 1)])
        ((Q.family K).flat [.rem c] W₀ v) (fid (eszL (Q.family K).sz [.rem (pieceRem nN y + 1)])) := by
    rw [← (Q.family K).flat_one]
    exact (Q.family K).flat_kron v 1
  have h2 := (Q.family K).flat_conjTranspose (bs.eApp c y ⟨k, hk⟩)
  have h3 := (Q.family K).flat_mul (X := [.rem (bs.code c y ⟨k, hk⟩)])
    (Y := [.rem c] ++ [.rem (pieceRem nN y + 1)]) (Z := W₀ ++ [.rem (pieceRem nN y + 1)])
    (bs.eApp c y ⟨k, hk⟩)ᴴ (((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)])ᴴ *
        (v ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
          (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ)) *
        (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)])
  simp only [vMStep, he]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [eszL_append, Q.eszL_one K hdim, hd]
  · rw [h3, h1]
    rw [h2]
    change _ = fmul _ _ _ _ (fadj _ _ ((Q.family K).flat [.rem c, .rem (pieceRem nN y + 1)]
      [.rem (bs.code c y ⟨k, hk⟩)] (bs.e c y ⟨k, hk⟩)))
    rw [← hm]
    simp only [eszL_append, Q.eszL_one K hdim, hd]

/-- **The columns along a path** (Section 42): from a native isometry `v₀` on a word `W₀`, the columns of the shape
along a path of the block system are the flat reads of native isometries on `W₀` followed by the remainders of the
letters of the path. -/
theorem exists_column (Mi : MirrorData D.residuePalette) (hl : bs.Laid s A R Pr) (lay : EvenLayout) :
    ∀ (path : List (Letter × ℕ)) (c : ℕ) (W₀ : List ELtr)
      (v₀ : Matrix (wordObj (Q.family K).obj W₀).X (wordObj (Q.family K).obj [.rem c]).X ℂ),
      c ≤ nN → bs.PathOK c path → v₀ ∈ (wordObj (Q.family K).obj [.rem c]).Hom (wordObj (Q.family K).obj W₀) →
      v₀ᴴ * v₀ = 1 →
      ∃ v : Matrix (wordObj (Q.family K).obj (W₀ ++ remLtrs ((pathWord path).map (pieceRem nN)))).X
          (wordObj (Q.family K).obj [.rem (path.foldl bs.step c)]).X ℂ,
        v ∈ (wordObj (Q.family K).obj [.rem (path.foldl bs.step c)]).Hom
          (wordObj (Q.family K).obj (W₀ ++ remLtrs ((pathWord path).map (pieceRem nN)))) ∧ vᴴ * v = 1 ∧
        path.foldl (vMStep s R Pr ((evenAug s lay).mat A))
            (c, eszL (Q.family K).sz W₀, (Q.family K).flat [.rem c] W₀ v₀) =
          (path.foldl bs.step c, eszL (Q.family K).sz (W₀ ++ remLtrs ((pathWord path).map (pieceRem nN))),
            (Q.family K).flat [.rem (path.foldl bs.step c)] (W₀ ++ remLtrs ((pathWord path).map (pieceRem nN))) v)
  | [], c, W₀, v₀, _, _, hm, hiso => by
    rw [show W₀ ++ remLtrs ((pathWord []).map (pieceRem nN)) = W₀ from List.append_nil W₀, List.foldl_nil,
      List.foldl_nil]
    exact ⟨v₀, hm, hiso, rfl⟩
  | (y, k) :: ps, c, W₀, v₀, hc, ⟨hy, hk, hok⟩, hm, hiso => by
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Matrix (wordObj (Q.family K).obj (W₀ ++ [.rem (pieceRem nN y + 1)])).X
        (wordObj (Q.family K).obj [.rem (bs.code c y ⟨k, hk⟩)]).X ℂ,
        v₁ = ((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)])ᴴ *
          (v₀ ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ)) *
          (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)] * (bs.eApp c y ⟨k, hk⟩)ᴴ := ⟨_, rfl⟩
    have hm₁ : v₁ ∈ (wordObj (Q.family K).obj [.rem (bs.code c y ⟨k, hk⟩)]).Hom
        (wordObj (Q.family K).obj (W₀ ++ [.rem (pieceRem nN y + 1)])) := by
      rw [hv₁]
      have h1 := adjoint_mem Mi ((Q.family K).splitMat_mem Mi W₀ [.rem (pieceRem nN y + 1)])
      have h2 := tensor_mem hm (one_mem (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]))
      have h3 := (Q.family K).splitMat_mem Mi [.rem c] [.rem (pieceRem nN y + 1)]
      have h4 := adjoint_mem Mi (bs.eApp_mem c y ⟨k, hk⟩)
      exact comp_mem h4 (comp_mem h3 (comp_mem h2 h1))
    have hiso₁ : v₁ᴴ * v₁ = 1 := by
      rw [hv₁]
      calc _ = bs.eApp c y ⟨k, hk⟩ * (((Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)])ᴴ *
            ((v₀ ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
              (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ))ᴴ *
              ((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)] *
                ((Q.family K).splitMat W₀ [.rem (pieceRem nN y + 1)])ᴴ) *
              (v₀ ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
                (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ))) *
            (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)]) * (bs.eApp c y ⟨k, hk⟩)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = bs.eApp c y ⟨k, hk⟩ * (((Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)])ᴴ *
            (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)]) * (bs.eApp c y ⟨k, hk⟩)ᴴ := by
            rw [Q.splitMat_coiso K, Matrix.mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, hiso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
        _ = 1 := by
            rw [show ((Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)])ᴴ *
              (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)] = 1 from Q.splitMat_iso K _ _,
              Matrix.mul_one, bs.eApp_coiso hc hy]
    obtain ⟨v, hv, hvv, hfold⟩ := exists_column Mi hl lay ps (bs.code c y ⟨k, hk⟩)
      (W₀ ++ [.rem (pieceRem nN y + 1)]) v₁ (bs.code_le _ _ _) (by rw [← bs.step_eq hk]; exact hok) hm₁ hiso₁
    have hW : W₀ ++ remLtrs ((pathWord ((y, k) :: ps)).map (pieceRem nN)) =
        (W₀ ++ [.rem (pieceRem nN y + 1)]) ++ remLtrs ((pathWord ps).map (pieceRem nN)) := by
      simp [pathWord, remLtrs]
    rw [hW, List.foldl_cons, List.foldl_cons, bs.step_eq hk]
    refine ⟨v, hv, hvv, ?_⟩
    rw [bs.vMStep_flat hl lay hc hy hk v₀, ← hv₁]
    exact hfold

/-- **The column of a name** (Section 42): along a path of the block system from the unit, the
column of the shape is the
flat read of a native isometry from the name onto the word of remainders of the path. -/
theorem exists_nameColumn (Mi : MirrorData D.residuePalette) (hl : bs.Laid s A R Pr) (lay : EvenLayout)
    {path : List (Letter × ℕ)} (hok : bs.PathOK 0 path) :
    ∃ v : Matrix (wordObj (Q.family K).obj (remLtrs ((pathWord path).map (pieceRem nN)))).X
        (wordObj (Q.family K).obj [.rem (bs.endCode path)]).X ℂ,
      v ∈ (wordObj (Q.family K).obj [.rem (bs.endCode path)]).Hom
        (wordObj (Q.family K).obj (remLtrs ((pathWord path).map (pieceRem nN)))) ∧ vᴴ * v = 1 ∧
      vMat s R Pr ((evenAug s lay).mat A) path = (bs.endCode path,
        eszL (Q.family K).sz (remLtrs ((pathWord path).map (pieceRem nN))),
        (Q.family K).flat [.rem (bs.endCode path)] (remLtrs ((pathWord path).map (pieceRem nN))) v) := by
  have h0m : (lunit (unitObj D.residuePalette))ᴴ ∈ (wordObj (Q.family K).obj [.rem 0]).Hom
      (wordObj (Q.family K).obj []) := adjoint_mem Mi (lunit_mem (unitObj D.residuePalette))
  have h0i : ((lunit (unitObj D.residuePalette))ᴴ)ᴴ * (lunit (unitObj D.residuePalette))ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact lunit_coiso _
  obtain ⟨v, hv, hvv, hfold⟩ := bs.exists_column Mi hl lay path 0 [] _ (Nat.zero_le _) hok h0m h0i
  refine ⟨v, hv, hvv, ?_⟩
  have h0 : ((0 : ℕ), eszL (Q.family K).sz [], (Q.family K).flat [.rem 0] [] (lunit (unitObj D.residuePalette))ᴴ) =
      (0, 1, fid 1) := by
    rw [Q.flat_lunit_adj K]
    rfl
  rw [vMat, ← h0]
  exact hfold

/-- **The isometry law of a column** (Section 42, `v_n† v_n = 1`), read on the flat column. -/
theorem iso_of_column {W : List ELtr} {c : ℕ} (hdim : ∀ r, Q.sz r = s.dim r)
    {v : Matrix (wordObj (Q.family K).obj W).X (wordObj (Q.family K).obj [.rem c]).X ℂ} (hvv : vᴴ * v = 1)
    {i : ℕ} (hi : i < dimC s c) (j : ℕ) :
    fmul (dimC s c) (eszL (Q.family K).sz W) (dimC s c)
      (fadj (eszL (Q.family K).sz W) (dimC s c) ((Q.family K).flat [.rem c] W v))
      ((Q.family K).flat [.rem c] W v) i j = if i = j then 1 else 0 := by
  have h := (Q.family K).flat_mul v vᴴ
  rw [(Q.family K).flat_conjTranspose, hvv, (Q.family K).flat_one, Q.eszL_one K hdim] at h
  rw [← h]
  simp [fid, hi]

end BlockSys

end SymPlGH.Decision.Even.Exist
