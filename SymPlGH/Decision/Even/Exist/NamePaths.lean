module

public import SymPlGH.Decision.Even.Exist.RemColumns

/-!
# Every name of an even certificate has a path

Section 42 (for each name one occurrence in such a reading within the path bound of Theorem 42.2 is chosen, with
`v_i : H_i → Z_i` its inverse decomposition column), with the decompositions of Section 42 read one letter at a time.
A block system of the names gives, for every name `c` and every oriented whole letter `y`, native coisometries from
`H_c y` onto names whose squares sum to the identity (`BlockSys`). A path is a list of letters and blocks, followed
from the unit (`BlockSys.endCode`, `BlockSys.PathOK`).

Every minimal native projection of a word of whole letters is equivalent to the identity of a name reached by a path
along that word (`BlockSys.reach_word`): decompose the word without its last letter by induction, and a minimal
projection of the whole word has a nonzero compression with one block of one of the pieces, so by Schur's lemma it is
equivalent to the target of that block. Since every name occurs in a word of whole letters, every name is reached
(`BlockSys.exists_path`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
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

/-- The split matrix of two letter lists is an isometry. -/
theorem splitMat_iso (X X' : List ELtr) :
    ((Q.family K).splitMat X X')ᴴ * (Q.family K).splitMat X X' = 1 := by
  rw [LetterFamily.splitMat, permMat_conjTranspose, permMat_mul, Equiv.self_trans_symm, permMat_refl]

/-- The split matrix of two letter lists is a coisometry. -/
theorem splitMat_coiso (X X' : List ELtr) :
    (Q.family K).splitMat X X' * ((Q.family K).splitMat X X')ᴴ = 1 := by
  rw [LetterFamily.splitMat, permMat_conjTranspose, permMat_mul, Equiv.symm_trans_self, permMat_refl]

/-- **The identity of a one-letter word of the unit or a name is a minimal native projection.** -/
theorem isMinimal_one_name (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {c : ℕ} (hc : c ≤ nN) :
    (wordObj (Q.family K).obj [ELtr.rem c]).IsMinimal 1 := by
  have hcorner : ∀ x ∈ (wordObj (Q.family K).obj [ELtr.rem c]).Hom (wordObj (Q.family K).obj [ELtr.rem c]),
      ∃ a : ℂ, x = a • 1 := by
    intro x hx
    have hd := deunit_mem Mi hx
    have hsc : ∃ a : ℂ, deunit x = a • 1 := by
      rcases c with _ | r
      · have hs : Subsingleton ((Q.family K).obj (ELtr.rem 0)).X := inferInstanceAs (Subsingleton Unit)
        have a₀ : ((Q.family K).obj (ELtr.rem 0)).X := ()
        refine ⟨deunit x a₀ a₀, Matrix.ext fun a b => ?_⟩
        obtain rfl : a = a₀ := Subsingleton.elim _ _
        obtain rfl : b = a := Subsingleton.elim _ _
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · exact Q.obj_hom_self hN (by omega) hd
    obtain ⟨a, ha⟩ := hsc
    refine ⟨a, ?_⟩
    rw [eq_reunit x, ha, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, runit_coiso]
  have hne : (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem c]).X (wordObj (Q.family K).obj [ELtr.rem c]).X ℂ) ≠ 0 := by
    rcases c with _ | r
    · have : Nonempty (wordObj (Q.family K).obj [ELtr.rem 0]).X := ⟨((), ())⟩
      exact one_ne_zero
    · have hr : r < nN := by omega
      have hpos : 0 < Q.sz r := by
        by_contra h0
        apply (hN.minimal r hr).ne_zero
        ext a b
        have h0' : Q.sz r = 0 := by omega
        simp only [rproj, Matrix.mul_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro j _
        exact absurd (lt_of_lt_of_eq j.isLt h0') (Nat.not_lt_zero _)
      have : Nonempty (wordObj (Q.family K).obj [ELtr.rem (r + 1)]).X := ⟨(⟨0, hpos⟩, ())⟩
      exact one_ne_zero
  refine ⟨⟨one_mem _, Matrix.one_mul 1, conjTranspose_one⟩, hne, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := hcorner x hx
  exact ⟨a, by rw [Matrix.one_mul, Matrix.mul_one, ha]⟩

/-- **Native maps between the one-letter words of two different names vanish.** -/
theorem word_hom_ne (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {c c' : ℕ} (hc : c ≤ nN) (hc' : c' ≤ nN) (hne : c ≠ c')
    {g : Matrix (wordObj (Q.family K).obj [ELtr.rem c']).X (wordObj (Q.family K).obj [ELtr.rem c]).X ℂ}
    (hg : g ∈ (wordObj (Q.family K).obj [ELtr.rem c]).Hom (wordObj (Q.family K).obj [ELtr.rem c'])) : g = 0 := by
  have hd := deunit_mem Mi hg
  have h0 : deunit g = 0 := by
    rcases c with _ | r <;> rcases c' with _ | r'
    · exact absurd rfl hne
    · exact Q.unit_hom_obj Mi hN (by omega) hd
    · exact Q.obj_hom_unit Mi hN (by omega) hd
    · exact Q.obj_hom_ne Mi hN (by omega) (by omega) (fun e => hne (by rw [e])) hd
  rw [eq_reunit g, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- The flat join of two words is a coisometry. -/
theorem flatJoin_coiso (V W : Word) :
    (flatJoin E V W * (flatJoin E V W)ᴴ : Matrix (WordAssign E.dim (V ++ W)) (WordAssign E.dim (V ++ W)) ℂ) = 1 := by
  rw [flatJoin, permMat_conjTranspose, permMat_mul, Equiv.symm_trans_self, permMat_refl]

/-- The inclusion of every letter remainder is a coisometry. -/
theorem incl_coiso_letter {wl : ℕ → Word} {nN n : ℕ} (hL : Q.Letters wl nN n) {y : Letter} (hy : y.1 < n) :
    Q.incl (pieceRem nN y) * (Q.incl (pieceRem nN y))ᴴ = 1 := by
  have hv : Q.vec (pieceRem nN y) = letterCol E wl y := by
    funext l j
    obtain ⟨x, b⟩ := y
    rw [hL.vec x hy b l j]
    rfl
  have key : colMat E (Q.host (pieceRem nN y)) (Q.sz (pieceRem nN y)) (Q.vec (pieceRem nN y)) *
      (colMat E (Q.host (pieceRem nN y)) (Q.sz (pieceRem nN y)) (Q.vec (pieceRem nN y)))ᴴ = 1 := by
    obtain ⟨x, b⟩ := y
    rw [hL.host x hy b, hL.sz x hy b, hv]
    exact letterCol_proj_eq (x, b)
  exact key

/-- **The inclusion of a word of whole letters is unitary.** -/
theorem wincl_coiso {wl : ℕ → Word} {nN n : ℕ} (hL : Q.Letters wl nN n) :
    ∀ W : List Letter, (∀ a ∈ W, a.1 < n) →
      Q.wincl K (W.map (pieceRem nN)) * (Q.wincl K (W.map (pieceRem nN)))ᴴ = 1
  | [], _ => by exact flatUnitMat_coiso (E := E)
  | y :: W, h => by
    have ih := wincl_coiso hL W fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hi := Q.incl_coiso_letter hL (h y List.mem_cons_self)
    show (flatJoin E (Q.host (pieceRem nN y)) (Q.hostW (W.map (pieceRem nN))) *
        (Q.incl (pieceRem nN y) ⊗ₖ Q.wincl K (W.map (pieceRem nN)))) *
      (flatJoin E (Q.host (pieceRem nN y)) (Q.hostW (W.map (pieceRem nN))) *
        (Q.incl (pieceRem nN y) ⊗ₖ Q.wincl K (W.map (pieceRem nN))))ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q.incl (pieceRem nN y) ⊗ₖ Q.wincl K (W.map (pieceRem nN))),
      ← Matrix.mul_kronecker_mul, hi, ih, Matrix.one_kronecker_one, Matrix.one_mul]
    exact flatJoin_coiso _ _

/-- A minimal native projection of the unit object is its identity. -/
theorem unit_minimal_eq_one {f : Matrix (unitObj D.residuePalette).X (unitObj D.residuePalette).X ℂ}
    (hf : (unitObj D.residuePalette).IsMinimal f) : f = 1 := by
  have hs : ∀ a b : (unitObj D.residuePalette).X, a = b := fun a b => Subsingleton.elim a b
  have a₀ : (unitObj D.residuePalette).X := ()
  have hsq : f a₀ a₀ * f a₀ a₀ = f a₀ a₀ := by
    have h := congrFun (congrFun hf.proj.idem a₀) a₀
    have h2 : (f * f) a₀ a₀ = f a₀ a₀ * f a₀ a₀ :=
      (Matrix.mul_apply).trans (Fintype.sum_eq_single a₀ (fun b hb => absurd (hs b a₀) hb))
    exact h2.symm.trans h
  have hne : f a₀ a₀ ≠ 0 := by
    intro h0
    apply hf.ne_zero
    refine Matrix.ext fun a b => ?_
    obtain rfl : a = a₀ := hs _ _
    obtain rfl : b = a := hs _ _
    rw [h0, Matrix.zero_apply]
  have h1 : f a₀ a₀ = 1 := by
    have : f a₀ a₀ * (f a₀ a₀ - 1) = 0 := by rw [mul_sub, mul_one, hsq, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · exact sub_eq_zero.1 h
  refine Matrix.ext fun a b => ?_
  obtain rfl : a = a₀ := hs _ _
  obtain rfl : b = a := hs _ _
  rw [h1, Matrix.one_apply_eq]

end RemData

/-- **A block system of the names** (Section 42): for every name or unit code `c` and every oriented whole letter
`y`, native coisometries from `H_c y` onto names whose squares sum to the identity. -/
structure BlockSys (Q : RemData E) (K : KindObjs D.residuePalette) (nN n : ℕ) where
  m : ℕ → Letter → ℕ
  code : ∀ c y, Fin (m c y) → ℕ
  e : ∀ c y k, Matrix (wordObj (Q.family K).obj [ELtr.rem (code c y k)]).X
    (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (pieceRem nN y + 1)]).X ℂ
  code_le : ∀ c y k, code c y k ≤ nN
  mem : ∀ c y k, e c y k ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (pieceRem nN y + 1)]).Hom
    (wordObj (Q.family K).obj [ELtr.rem (code c y k)])
  sum : ∀ c ≤ nN, ∀ y : Letter, y.1 < n → ∑ k, (e c y k)ᴴ * e c y k = 1
  coiso : ∀ c ≤ nN, ∀ y : Letter, y.1 < n → ∀ k, e c y k * (e c y k)ᴴ = 1

namespace BlockSys

variable {Q : RemData E} {K : KindObjs D.residuePalette} {nN n : ℕ} (bs : BlockSys Q K nN n)

/-- The code reached by one step of a path. -/
def step (c : ℕ) (p : Letter × ℕ) : ℕ := if h : p.2 < bs.m c p.1 then bs.code c p.1 ⟨p.2, h⟩ else 0

/-- The code reached by a path from the unit. -/
def endCode (path : List (Letter × ℕ)) : ℕ := path.foldl bs.step 0

/-- A path is well formed from a code: its letters are whole letters and its blocks exist. -/
def PathOK : ℕ → List (Letter × ℕ) → Prop
  | _, [] => True
  | c, p :: ps => p.1.1 < n ∧ p.2 < bs.m c p.1 ∧ PathOK (bs.step c p) ps

/-- Every step code is at most `nN`. -/
theorem step_le {c : ℕ} (p : Letter × ℕ) : bs.step c p ≤ nN := by
  unfold step
  split_ifs
  · exact bs.code_le _ _ _
  · exact Nat.zero_le _

/-- Every code reached along a path from a code at most `nN` is at most `nN`. -/
theorem foldl_le : ∀ (path : List (Letter × ℕ)) (c : ℕ), c ≤ nN → path.foldl bs.step c ≤ nN
  | [], _, h => h
  | p :: ps, _, _ => foldl_le ps _ (bs.step_le p)

/-- The end code of every path is at most `nN`. -/
theorem endCode_le (path : List (Letter × ℕ)) : bs.endCode path ≤ nN := bs.foldl_le path 0 (Nat.zero_le _)

/-- A path extended by one step is valid exactly when the path is valid and the step is in range at
    its end code. -/
theorem pathOK_append : ∀ (ps : List (Letter × ℕ)) (c : ℕ) (p : Letter × ℕ),
    bs.PathOK c (ps ++ [p]) ↔ bs.PathOK c ps ∧ p.1.1 < n ∧ p.2 < bs.m (ps.foldl bs.step c) p.1
  | [], c, p => by simp [PathOK]
  | p' :: ps, c, p => by
    simp only [List.cons_append, PathOK, List.foldl_cons]
    rw [pathOK_append ps (bs.step c p') p]
    tauto

/-- The end code of an extended path is the step from the end code of the path. -/
theorem endCode_append (ps : List (Letter × ℕ)) (p : Letter × ℕ) :
    bs.endCode (ps ++ [p]) = bs.step (bs.endCode ps) p := by
  simp [endCode, List.foldl_append]

/-- The remainder letters of `W ++ [y]` are those of `W` followed by the remainder of `y`. -/
theorem remLtrs_append_single (W : List Letter) (y : Letter) :
    remLtrs ((W ++ [y]).map (pieceRem nN)) = remLtrs (W.map (pieceRem nN)) ++ [ELtr.rem (pieceRem nN y + 1)] := by
  simp [remLtrs]

/-- The sum of the squares of native maps vanishing on a projection. -/
theorem exists_ne_of_sum {Y : NativeObject D.residuePalette} {m : ℕ} {Z : Fin m → NativeObject D.residuePalette}
    (B : ∀ i, Matrix (Z i).X Y.X ℂ)
    (hB : ∑ i, (B i)ᴴ * B i = 1) {f : Matrix Y.X Y.X ℂ} (hf : f ≠ 0) (hherm : fᴴ = f) (hidem : f * f = f) :
    ∃ i, B i * f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hf
  calc f = fᴴ * 1 * f := by rw [hherm, Matrix.mul_one, hidem]
    _ = ∑ i, (B i * f)ᴴ * (B i * f) := by
        rw [← hB, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 0 := by simp [hall]

/-- If a family of maps satisfies `∑ eₖᴴ eₖ = 1` and `g ≠ 0`, then some `eₖ g` is nonzero. -/
theorem exists_ne_of_sum' {Y W : NativeObject D.residuePalette} {m : ℕ} {Z : Fin m → NativeObject D.residuePalette}
    (e : ∀ k, Matrix (Z k).X Y.X ℂ)
    (he : ∑ k, (e k)ᴴ * e k = 1) {g : Matrix Y.X W.X ℂ} (hg : g ≠ 0) : ∃ k, e k * g ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hg
  calc g = 1 * g := (Matrix.one_mul g).symm
    _ = ∑ k, (e k)ᴴ * (e k * g) := by
        rw [← he, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun k _ => Matrix.mul_assoc _ _ _
    _ = 0 := by simp [hall]

/-- **Every minimal native projection of a word of whole letters is equivalent to the identity of a name reached by a
path** (Section 42): the decomposition of the word without its last letter, refined by the blocks of the last letter. -/
theorem reach_word (Mi : MirrorData D.residuePalette) (hN : Q.Names nN) :
    ∀ W : List Letter, (∀ y ∈ W, y.1 < n) →
      ∀ f : Matrix (wordObj (Q.family K).obj (remLtrs (W.map (pieceRem nN)))).X
        (wordObj (Q.family K).obj (remLtrs (W.map (pieceRem nN)))).X ℂ,
        (wordObj (Q.family K).obj (remLtrs (W.map (pieceRem nN)))).IsMinimal f →
        ∃ path : List (Letter × ℕ), bs.PathOK 0 path ∧
          Equivalent (wordObj (Q.family K).obj (remLtrs (W.map (pieceRem nN))))
            (wordObj (Q.family K).obj [ELtr.rem (bs.endCode path)]) f 1 := by
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _ f hf
    refine ⟨[], trivial, ?_⟩
    have h1 : f = 1 := RemData.unit_minimal_eq_one hf
    subst h1
    exact ⟨runit (unitObj D.residuePalette), runit_mem _, runit_iso _, runit_coiso _⟩
  | append_singleton W' y ih =>
    rw [remLtrs_append_single]
    intro hW f hf
    have hW' : ∀ y' ∈ W', y'.1 < n := fun y' hy' => hW y' (List.mem_append_left _ hy')
    have hy : y.1 < n := hW y (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨m, g, hg, -, hgsum⟩ := exists_decomposition Mi (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN))))
    have hrec : ∀ i, ∃ path : List (Letter × ℕ), bs.PathOK 0 path ∧
        ∃ u : Matrix (wordObj (Q.family K).obj [ELtr.rem (bs.endCode path)]).X
          (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN)))).X ℂ,
          u ∈ (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN)))).Hom
            (wordObj (Q.family K).obj [ELtr.rem (bs.endCode path)]) ∧ uᴴ * u = g i ∧ u * uᴴ = 1 :=
      fun i => ih hW' (g i) (hg i)
    choose π hπ w hw hw1 hw2 using hrec
    obtain ⟨B, hB⟩ : ∃ B : ∀ i, Matrix (wordObj (Q.family K).obj
        [ELtr.rem (bs.endCode (π i)), ELtr.rem (pieceRem nN y + 1)]).X
        (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN)) ++ [ELtr.rem (pieceRem nN y + 1)])).X ℂ,
        ∀ i, B i = ((Q.family K).splitMat [ELtr.rem (bs.endCode (π i))] [ELtr.rem (pieceRem nN y + 1)])ᴴ *
          ((w i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ)) *
          (Q.family K).splitMat (remLtrs (W'.map (pieceRem nN))) [ELtr.rem (pieceRem nN y + 1)] :=
      ⟨_, fun _ => rfl⟩
    have hBmem : ∀ i, B i ∈ (wordObj (Q.family K).obj
        (remLtrs (W'.map (pieceRem nN)) ++ [ELtr.rem (pieceRem nN y + 1)])).Hom
        (wordObj (Q.family K).obj [ELtr.rem (bs.endCode (π i)), ELtr.rem (pieceRem nN y + 1)]) := by
      intro i
      rw [hB i]
      have h1 := (Q.family K).splitMat_mem Mi (remLtrs (W'.map (pieceRem nN))) [ELtr.rem (pieceRem nN y + 1)]
      have h2 := tensor_mem (hw i) (one_mem (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]))
      have h3 := adjoint_mem Mi ((Q.family K).splitMat_mem Mi [ELtr.rem (bs.endCode (π i))]
        [ELtr.rem (pieceRem nN y + 1)])
      exact comp_mem h1 (comp_mem h2 h3)
    have hBsum : ∑ i, (B i)ᴴ * B i = 1 := by
      have hterm : ∀ i, (B i)ᴴ * B i = ((Q.family K).splitMat (remLtrs (W'.map (pieceRem nN)))
          [ELtr.rem (pieceRem nN y + 1)])ᴴ * ((g i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj
            [ELtr.rem (pieceRem nN y + 1)]).X (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ)) *
          (Q.family K).splitMat (remLtrs (W'.map (pieceRem nN))) [ELtr.rem (pieceRem nN y + 1)] := by
        intro i
        rw [hB i]
        have hco : ((Q.family K).splitMat [ELtr.rem (bs.endCode (π i))] [ELtr.rem (pieceRem nN y + 1)] *
            ((Q.family K).splitMat [ELtr.rem (bs.endCode (π i))] [ELtr.rem (pieceRem nN y + 1)])ᴴ :
            Matrix ((wordObj (Q.family K).obj [ELtr.rem (bs.endCode (π i))]).tensor
              (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)])).X
              ((wordObj (Q.family K).obj [ELtr.rem (bs.endCode (π i))]).tensor
              (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)])).X ℂ) = 1 :=
          Q.splitMat_coiso K _ _
        have hww : ((w i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ))ᴴ *
            ((w i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ)) =
            (g i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ) := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hw1,
            Matrix.one_mul]
        calc
          _ = ((Q.family K).splitMat (remLtrs (W'.map (pieceRem nN))) [ELtr.rem (pieceRem nN y + 1)])ᴴ *
              (((w i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
                (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ))ᴴ *
              ((Q.family K).splitMat [ELtr.rem (bs.endCode (π i))] [ELtr.rem (pieceRem nN y + 1)] *
                ((Q.family K).splitMat [ELtr.rem (bs.endCode (π i))] [ELtr.rem (pieceRem nN y + 1)])ᴴ) *
              ((w i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
                (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ))) *
              (Q.family K).splitMat (remLtrs (W'.map (pieceRem nN))) [ELtr.rem (pieceRem nN y + 1)] := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rfl
          _ = _ := by rw [hco, Matrix.mul_one, hww]
      simp only [hterm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hk : ∑ i, (g i) ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
          (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ) =
          (1 : Matrix (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN)))).X
            (wordObj (Q.family K).obj (remLtrs (W'.map (pieceRem nN)))).X ℂ) ⊗ₖ
          (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X
            (wordObj (Q.family K).obj [ELtr.rem (pieceRem nN y + 1)]).X ℂ) := by
        rw [← hgsum]
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [hk, Matrix.one_kronecker_one, Matrix.mul_one]
      exact Q.splitMat_iso K _ _
    obtain ⟨i, hi⟩ := exists_ne_of_sum B hBsum hf.ne_zero hf.proj.herm hf.proj.idem
    have hc := bs.endCode_le (π i)
    obtain ⟨k, hk⟩ := exists_ne_of_sum' (bs.e (bs.endCode (π i)) y) (bs.sum _ hc y hy) hi
    have hT : bs.e (bs.endCode (π i)) y k * B i ∈ (wordObj (Q.family K).obj
        (remLtrs (W'.map (pieceRem nN)) ++ [ELtr.rem (pieceRem nN y + 1)])).Hom
        (wordObj (Q.family K).obj [ELtr.rem (bs.code (bs.endCode (π i)) y k)]) :=
      comp_mem (hBmem i) (bs.mem _ _ _)
    have heq := equivalent_of_ne_zero Mi hf (Q.isMinimal_one_name K Mi hN (bs.code_le _ _ k)) hT
      (by rw [Matrix.one_mul, Matrix.mul_assoc]; exact hk)
    refine ⟨π i ++ [(y, k.val)], ?_, ?_⟩
    · rw [bs.pathOK_append]
      exact ⟨hπ i, hy, k.isLt⟩
    · rw [bs.endCode_append]
      have hstep : bs.step (bs.endCode (π i)) (y, k.val) = bs.code (bs.endCode (π i)) y k := by
        simp only [step, dite_eq_left k.isLt]
      rw [hstep]
      exact heq

/-- **Every name is reached by a path** (Section 42): a name occurs in a word of whole letters, the range of its
occurrence is a minimal native projection of the word, and the name reached along the word by `reach_word` is
equivalent to it, hence equal to it by Schur's lemma. -/
theorem exists_path (Mi : MirrorData D.residuePalette) {wl : ℕ → Word} (hN : Q.Names nN) (hL : Q.Letters wl nN n)
    (hC : Q.Complete wl nN n) {r : ℕ} (hr : r < nN) :
    ∃ path : List (Letter × ℕ), bs.PathOK 0 path ∧ bs.endCode path = r + 1 := by
  obtain ⟨W, hocc⟩ := hC.occurs r hr
  rw [← Q.hostW_letters hL W.1 W.2] at hocc
  obtain ⟨u, hu, hiso⟩ := hocc
  obtain ⟨w, hwdef⟩ : ∃ w : Matrix (OldTable.flatObj E (Q.hostW (W.1.map (pieceRem nN)))).X
      (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN)))).X ℂ, w = Q.wincl K (W.1.map (pieceRem nN)) :=
    ⟨_, rfl⟩
  have hwm : w ∈ (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN)))).Hom
      (OldTable.flatObj E (Q.hostW (W.1.map (pieceRem nN)))) := by
    rw [hwdef]
    exact Q.wincl_mem K Mi _
  have hwc : w * wᴴ = 1 := by
    rw [hwdef]
    exact Q.wincl_coiso K hL W.1 W.2
  -- the occurrence as an isometry from the one-letter word of the name into the word of remainders
  obtain ⟨v, hvdef⟩ : ∃ v : Matrix (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN)))).X
      (wordObj (Q.family K).obj [ELtr.rem (r + 1)]).X ℂ, v = wᴴ * u * (runit (Q.obj r))ᴴ := ⟨_, rfl⟩
  have hv : v ∈ (wordObj (Q.family K).obj [ELtr.rem (r + 1)]).Hom
      (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN)))) := by
    rw [hvdef]
    exact comp_mem (adjoint_mem Mi (runit_mem (Q.obj r))) (comp_mem hu (adjoint_mem Mi hwm))
  have hvv : vᴴ * v = 1 := by
    rw [hvdef]
    calc (wᴴ * u * (runit (Q.obj r))ᴴ)ᴴ * (wᴴ * u * (runit (Q.obj r))ᴴ)
        = runit (Q.obj r) * (uᴴ * (w * wᴴ) * u) * (runit (Q.obj r))ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hwc, Matrix.mul_one, hiso, Matrix.mul_one, runit_coiso]
  have h1min := Q.isMinimal_one_name K Mi hN (show r + 1 ≤ nN by omega)
  -- the range of the occurrence is a minimal native projection
  have he : (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN)))).IsMinimal (v * vᴴ) := by
    refine ⟨⟨comp_mem (adjoint_mem Mi hv) hv, ?_, ?_⟩, ?_, fun x hx => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hvv, Matrix.one_mul]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro h0
      apply h1min.ne_zero
      calc (1 : Matrix (wordObj (Q.family K).obj [ELtr.rem (r + 1)]).X _ ℂ) = (vᴴ * v) * (vᴴ * v) := by
            rw [hvv, Matrix.one_mul]
        _ = vᴴ * (v * vᴴ) * v := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · obtain ⟨a, ha⟩ := h1min.corner (vᴴ * x * v) (comp_mem hv (comp_mem hx (adjoint_mem Mi hv)))
      refine ⟨a, ?_⟩
      rw [Matrix.one_mul, Matrix.mul_one] at ha
      calc v * vᴴ * x * (v * vᴴ) = v * (vᴴ * x * v) * vᴴ := by simp only [Matrix.mul_assoc]
        _ = a • (v * vᴴ) := by rw [ha, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  obtain ⟨path, hok, heq⟩ := bs.reach_word Mi hN W.1 W.2 (v * vᴴ) he
  refine ⟨path, hok, ?_⟩
  have heq' : Equivalent (wordObj (Q.family K).obj (remLtrs (W.1.map (pieceRem nN))))
      (wordObj (Q.family K).obj [ELtr.rem (r + 1)]) (v * vᴴ) 1 :=
    ⟨vᴴ, adjoint_mem Mi hv, by rw [Matrix.conjTranspose_conjTranspose]; rfl,
      by rw [Matrix.conjTranspose_conjTranspose, hvv]⟩
  have hcc := Equivalent.trans (Q.isMinimal_one_name K Mi hN (bs.endCode_le path)).proj h1min.proj
    (Equivalent.symm Mi heq) heq'
  by_contra hne
  obtain ⟨t, ht, ht1, -⟩ := hcc
  have ht0 := Q.word_hom_ne K Mi hN (bs.endCode_le path) (show r + 1 ≤ nN by omega) hne ht
  apply (Q.isMinimal_one_name K Mi hN (bs.endCode_le path)).ne_zero
  rw [← ht1, ht0, Matrix.conjTranspose_zero, Matrix.zero_mul]

end BlockSys

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette)

end RemData

end SymPlGH.Decision.Even.Exist
