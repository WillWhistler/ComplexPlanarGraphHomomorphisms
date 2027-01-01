module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QTestLinks
public import SymPlGH.Evaluation.Ordinary.Record.Q.QValueTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepTemplates
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLabelPrefixLocal
public import SymPlGH.Evaluation.Ordinary.Record.Q.QAtomsLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The labelled evaluations of the tests and of the last step at the local matrices

See Lemmas 17.27 and 17.26.

The labelled tables of the type Q blocks of the forgotten atoms (`qFibreTablesL`) have the fibre law of the labelled
atoms at a pair of tuples, when the blocks vanish off the law (`hsupp`). With the local matrices at the label paths of
the label references (`refLocMat`), the labelled evaluation at an exterior label of the padded blocks is the value
with the local matrices:

* for the decorated closed expression of all the groups (`lvalB_prefix_closed_ref`);
* for the test of the prefix through a group, the prefix followed by its reflected copy, both sides being the squared
  norm of the state of the prefix (`lvalB_test_ref`);
* for the last comparison, the copy of the closed expression at the second tuple followed by the reflected copy at
  the first, both sides being the product of the conjugate value at the first tuple and the value at the second
  (`lvalB_copies_ref`).

The data of a closed expression at an exterior label (`QLabelData`: bit coordinates, matrix and bit parts of the atoms
with the local matrices their twisted Kronecker sums, the sector reads and the offsets of the port slots with the
sector law, the bit parts in the forms of the local tables of their codes, the ribbon form and homogeneity of the coded
atoms) make the Q value of its template its value with the local matrices (`QLabelData.qValueL_eq`). Hence, with the
bit program with offsets at the local tables of the cell, the last test, test and last comparison templates read their
expressions with the blocks of the forgotten atoms (`qReads_testLast`, `qReads_test`, `qReads_cmpLast`), and the empty
first comparison has the Q value one (`qValueL_cmp0`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Values of copies and padded reflections -/

section Generic

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- The value of a copied expression. -/
theorem value_copyAt (b : Bool)
    (M : ∀ x : Bool × A, Matrix (WordIdx dim (out x.2)) (WordIdx dim (inp x.2)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.value dim M (PExpr.copyAt b e) = PExpr.value dim (fun a => M (b, a)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show PExpr.value dim M (PExpr.copyAt b g) * PExpr.value dim M (PExpr.copyAt b f) = _
    rw [value_copyAt b M f, value_copyAt b M g]; rfl
  | _, _, .tensor f g => by
    show (PExpr.value dim M (PExpr.copyAt b f) ⊗ₖ PExpr.value dim M (PExpr.copyAt b g)).submatrix _ _ = _
    rw [value_copyAt b M f, value_copyAt b M g]; rfl

/-- **The copies of a closed expression, the copy `true` followed by the reflected copy `false`,** have the product of
the conjugate value of the copy `false` and the value of the copy `true`. -/
theorem value_copies_closed (σ : K →+* K)
    (M : Bool → ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (E : PExpr A inp out [] []) :
    PExpr.value dim (matR dim σ (fun y : Bool × A => M y.1 y.2))
        (PExpr.comp (PExpr.embedR (PExpr.copyAt true E)) (PExpr.reflectR (PExpr.copyAt false E))) () () =
      σ (PExpr.value dim (M false) E () ()) * PExpr.value dim (M true) E () () := by
  show (PExpr.value dim (matR dim σ _) (PExpr.reflectR (PExpr.copyAt false E)) *
    PExpr.value dim (matR dim σ _) (PExpr.embedR (PExpr.copyAt true E))) () () = _
  rw [value_reflectR, value_embedR, Matrix.mul_apply, value_copyAt, value_copyAt]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  rw [Fintype.sum_unique]

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dB : Fin n → ℕ} (emb : ∀ x, Fin (dim x) → Fin (dB x))

/-- **The reflected blocks of padded blocks are the padded reflected blocks.** -/
theorem matRL_padBlk (σ : K →+* K)
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    matRL σ (padBlk emb blk) = padBlk emb (matRL σ blk) := by
  funext x p q
  rcases x with a | a
  · rfl
  · ext j i
    show σ (padBlk emb blk a q p i j) = padBlk emb (matRL σ blk) (Sum.inr a) p q j i
    simp only [padBlk, matRL, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
    dsimp only [inpR, outR, Sum.elim_inr] at *
    split_ifs <;> simp_all

/-- The block value of a composite is a sum over the middle paths. -/
theorem lvalB_comp {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w) :
    lvalB blk (.comp f g) = lvalB blk g * lvalB blk f := rfl

/-- **The labelled evaluation only reads the blocks at label paths with common end labels**, so masking the blocks off
those pairs keeps it. -/
theorem lvalB_endsMask {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      lvalB (fun a p q => if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then blk a p q else 0) e = lvalB blk e
  | _, _, .atom k => by
    funext x y
    simp only [lvalB]
    split_ifs <;> rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    show lvalB _ g * lvalB _ f = lvalB blk g * lvalB blk f
    rw [lvalB_endsMask blk f, lvalB_endsMask blk g]
  | _, _, .tensor f g => by
    funext x y
    simp only [lvalB, lvalB_endsMask blk f, lvalB_endsMask blk g]

end Generic

/-! ## The labelled tables of the forgotten atoms -/

section Tables

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dim : Fin T.letters → ℕ} {K : Type} [CommRing K] (zz : List (Fin d) × List (Fin d))
  (B : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
    Path J₀ ((withReaders T.signature).output a.1) →
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K)
  (hsupp : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf zz a p ≠ some q → B a p q = 0)

/-- **The labelled tables of the blocks of the forgotten atoms** (Lemma 17.27): the fibre law of the labelled atoms at
a pair of tuples, and the blocks of the forgotten atoms, which vanish off the law. -/
def qFibreTablesL :
    LabelledTables (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) dim K J₀ where
  law a := fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (forgetL a)
  blk a p q := if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then B (forgetL a) p q else 0
  law_left a p q h := (fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p q h).1
  law_right a p q h := (fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p q h).2
  blk_zero a p q h := by
    by_cases he : q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _)
    · simp only [he, and_self, ↓reduceIte]
      exact hsupp (forgetL a) p q he.1 he.2 h
    · simp only [he, ↓reduceIte]

variable (x₀ : J₀) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (cfg : ConfigRule N W)
  {dB : Fin T.letters → ℕ} (emb : ∀ x, Fin (dim x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))

/-- The blocks of the labelled atoms: those of the forgotten atoms. -/
abbrev forgetBlk {dD : Fin T.letters → ℕ}
    (B₁ : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
      Path J₀ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx dD ((withReaders T.signature).output a.1)) (WordIdx dD ((withReaders T.signature).input a.1)) K)
    (c : RefAtomL (withReaders T.signature) (1 + 2 * N)) : Path J₀ ((withReaders T.signature).input c.1) →
      Path J₀ ((withReaders T.signature).output c.1) →
      Matrix (WordIdx dD ((withReaders T.signature).output c.1)) (WordIdx dD ((withReaders T.signature).input c.1)) K :=
  B₁ (forgetL c)

/-- The local matrices of the labelled atoms over the blocks of the forgotten atoms. -/
abbrev qRefMat : ∀ a : RefAtomL (withReaders T.signature) (1 + 2 * N),
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K :=
  refLocMat tagTr lineR x₀ (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp) zz

include hinj in
/-- The block value of the prefix expression is its reference state. -/
theorem lvalB_prefix_state_ref (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (q' : LabelProp.Path J₀ (w.map ρ.letter)) (y : WordIdx dim (w.map ρ.letter)) :
    lvalB (forgetBlk B)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
        (q', y) (atLabel x₀, ()) =
      if q' = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) then
        PExpr.value dim (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) y ()
      else 0 :=
  (lvalB_endsMask (forgetBlk B) _ ▸ qLvalB_prefixExpr_ref ρ roleOf tagTr lineR x₀
    (qFibreTablesL ρ roleOf tagTr lineR zz B hsupp) zz hinj (fun _ _ => rfl) cfg groups j e hb q' y :)

include hinj hemb in
/-- **The decorated closed expression of all the groups** has, at an exterior label, the labelled evaluation of the
padded blocks of the forgotten atoms equal to its value with the local matrices. -/
theorem lvalB_prefix_closed_ref (groups : List (Group N W))
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter)
      (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e⟩) :
    lvalB (forgetBlk (padBlk emb B))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
        (atLabel x₀, ()) (atLabel x₀, ()) =
      PExpr.value dim (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) () () := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], e⟩ := by
    rw [List.take_length]; exact hb
  have h1 := lvalB_padBlk_closed emb hemb (forgetBlk (N := N) B)
    (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) x₀
  refine h1.trans ?_
  rw [lvalB_prefix_state_ref ρ roleOf tagTr lineR zz B hsupp x₀ hinj cfg groups groups.length e hb']
  have hq : (atLabel x₀ : LabelProp.Path J₀ (([] : List (CompiledLetter N)).map ρ.letter)) =
      wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ((layersStateSL ρ cfg ((groups.take groups.length).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
          [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) := by
    funext i
    obtain ⟨_ | k, hk⟩ := i
    · simp [atLabel, wiresPath_apply]
    · simp at hk
  simp only [hq, ite_true]

include hinj hemb in
/-- **The test of the prefix through some groups** (Lemma 17.26: closing against the mirror): the labelled
evaluation at an exterior label of the padded reflected blocks of the forgotten atoms is the value with the reflected
local matrices, both the squared norm of the state of the prefix. -/
theorem lvalB_test_ref (σ : K →+* K) (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    lvalB (matRL σ (forgetBlk (padBlk emb B)))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ e) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
            (prefixExpr ρ e) 0 0)))
        (atLabel x₀, ()) (atLabel x₀, ()) =
      PExpr.value dim (matR dim σ (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀))
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
          (prefixExpr ρ e) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups)
            (prefixExpr ρ e) 0 0))) () () := by
  set P := decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0 with hP
  have hpad : matRL σ (forgetBlk (N := N) (padBlk emb B)) = padBlk emb (matRL σ (forgetBlk (N := N) B)) :=
    matRL_padBlk emb σ (forgetBlk (N := N) B)
  rw [hpad, lvalB_padBlk_closed emb hemb, value_testR]
  rw [lvalB_comp, lvalB_reflectR, lvalB_embedR, Matrix.mul_apply, Fintype.sum_prod_type]
  have hS := lvalB_prefix_state_ref ρ roleOf tagTr lineR zz B hsupp x₀ hinj cfg groups j e hb
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
    ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
      [codeLab unitTrCode] 0).2.2.1.map (refLab zz)))]
  · refine Finset.sum_congr rfl fun y _ => ?_
    erw [hS _ y]
    simp only [ite_true]
    rfl
  · intro q _ hq
    refine Finset.sum_eq_zero fun y _ => ?_
    erw [hS q y]
    simp [hq]
  · intro h; exact absurd (Finset.mem_univ _) h

include hinj hemb in
/-- **The last comparison** (Lemma 17.26): the copy of the decorated closed expression at the second
tuple followed by the reflected copy at the first, over the padded reflected blocks of the forgotten atoms at the
two tuples, reads at an exterior label the value with the reflected local matrices of the two copies. -/
theorem lvalB_copies_ref (σ : K →+* K) (zz' : List (Fin d) × List (Fin d))
    (B' : ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
      Path J₀ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K)
    (hsupp' : ∀ a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf zz' a p ≠ some q → B' a p q = 0)
    (groups : List (Group N W))
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter)
      (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e⟩) :
    lvalB (matRL σ (fun c : Bool × RefAtomL (withReaders T.signature) (1 + 2 * N) =>
        padBlk emb (cond c.1 B' B) (forgetL c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
            (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0))))
        (atLabel x₀, ()) (atLabel x₀, ()) =
      PExpr.value dim (matR dim σ (fun c : Bool × RefAtomL (withReaders T.signature) (1 + 2 * N) =>
          cond c.1 (qRefMat ρ roleOf tagTr lineR zz' B' hsupp' x₀ c.2)
            (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀ c.2)))
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ cfg groups)
          (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ cfg groups)
            (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)))) () () := by
  have h1 := lvalB_copies_closed σ (fun c => forgetBlk (N := N) (padBlk emb (cond c B' B)))
    (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) x₀
  refine h1.trans ?_
  rw [value_copies_closed σ (fun c a => cond c (qRefMat ρ roleOf tagTr lineR zz' B' hsupp' x₀ a)
    (qRefMat ρ roleOf tagTr lineR zz B hsupp x₀ a))]
  simp only [Bool.cond_false, Bool.cond_true]
  rw [lvalB_prefix_closed_ref ρ roleOf tagTr lineR zz B hsupp x₀ hinj cfg emb hemb groups e hb,
    lvalB_prefix_closed_ref ρ roleOf tagTr lineR zz' B' hsupp' x₀ hinj cfg emb hemb groups e hb]

end Tables

/-! ## The data of an exterior label -/

section LabelData

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : PlanarCounting.Statement.ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) {Oc : Type} (ocOf : A → Oc)
  (tabQ : Oc → QLocal) (offF : Oc → List (Option (Fin 2))) (pinF : Oc → Option (Fin 2)) (χF : Oc → List (ZMod 2))
  (ι : L.K)

open Classical in
/-- **The data of a closed expression at an exterior label** (Lemma 17.27 Q): the bit coordinates, the
matrix parts and bit parts of the atoms of the expression with their local matrices the sums of Kronecker products over
the twist, the sector reads of the matrix parts and the offsets of the port slots of the atoms (the offsets of their
codes) with the sector law, the fixed twists of the atoms (those of their codes) with their law, the bit parts in the
forms of the local tables of their codes, the data of the closed paths at the lists `χF` of the codes with an
occurrence fixing the twist on every open path, and the ribbon form and homogeneity of the coded atoms; all read on the
atoms that occur in the expression (`AtomsOf`, the expression lifted to them by `PExpr.liftAtoms`). -/
structure QLabelData (j : Fin nJ) (z : List (Fin D) × List (Fin D)) (e : PExpr A inp out [] []) {dim : Fin n → ℕ}
    (mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K) where
  μ : Fin n → ℕ
  bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)
  sp : ∀ x, Fin (dim x) ≃ Fin (strandDim (d := sd) sc x) × Fin (μ x)
  M₀ : ∀ a : AtomsOf e, Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) sc) (out a.1)) (WordIdx (strandDim (d := sd) sc) (inp a.1)) L.K
  Bt : ∀ a : AtomsOf e, Fin 2 → Matrix (WordIdx μ (out a.1)) (WordIdx μ (inp a.1)) L.K
  hmat : ∀ a : AtomsOf e, mat a.1 = ∑ τ, krW sp (M₀ a τ) (Bt a τ)
  rd : ∀ x, Fin (strandDim (d := sd) sc x) → Fin (nb x) → Fin 2
  offL : AtomsOf e → List (Option (Fin 2))
  hoff : ∀ a : AtomsOf e, offF (ocOf a.1) = offL a
  hlaw : SecLaw nb rd offL M₀
  hB : ∀ a : AtomsOf e, QLocalForm nb bx ι (Bt a) (tabQ (ocOf a.1))
  Xd : QXPathData nb (PExpr.liftAtoms e) offL (qBitTableOf tabQ fun a : AtomsOf e => ocOf a.1)
    (fun k => χF (ocOf (PExpr.atomOf (PExpr.liftAtoms e) k).1))
  pinL : AtomsOf e → Option (Fin 2)
  hpin : ∀ a : AtomsOf e, pinF (ocOf a.1) = pinL a
  hpl : PinLaw pinL M₀
  hopen : ∀ p, ¬ Xd.closed p → ∃ k f, xPathOf nb (PExpr.liftAtoms e) offL k = p ∧
    pinL (PExpr.atomOf (PExpr.liftAtoms e) k) = some f
  hR : AtomForm par sc (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ)
    (qAtomProg (fun a : AtomsOf e => atomQ a.1) (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter Tab)
  hH : ∀ a : AtomsOf e, ∀ (c : Fin 4), ∀ tb ∈ atomQ a.1,
    MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter [c]
      (tb.1, (tb.2, 0))))

variable {Ob : Type} (ob : BitEncoding Ob) {ocOf' : A → Ob}
  (offF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → List (Option (Fin 2)))
  (pinF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → Option (Fin 2)) (χF' : Ob → List (ZMod 2))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Ob) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (tabQ' : Fin nJ → List (Fin D) × List (Fin D) → Ob → QLocal)

/-- **The Q value of the template of a closed expression at an exterior label is its value with the local matrices**
(Lemma 17.27, Clifford summands), from the data of the label, when the bit program computes the bit computation with
offsets at the tables of the substitution: the expression over its atoms has the template and the value of the
expression. -/
theorem QLabelData.qValueL_eq
    (hbitP : ∀ j z sk, qBitL.run ((j, z), sk) =
      qBitShiftRun L ι (offF' (j, z)) (pinF' (j, z)) (effTab χF' (tabQ' j z)) sk)
    (hι : ι ^ 2 = -1) {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
    {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K}
    (Dt : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf' (tabQ' j z) (offF' (j, z)) (pinF' (j, z)) χF' ι j z e
      mat) :
    qValueL codeLetter L par Tab (qSkelBits ob) tabP qBitL j z (qTemplateOf nb sc atomQ ocOf' e) =
      PExpr.value dim mat e () () := by
  have hA := qLocalAgrees_of Dt.Bt Dt.hB
  have h := qValueL_of_skelShift nb codeLetter L par Tab ob tabP sc (fun a : AtomsOf e => atomQ a.1)
    (fun a : AtomsOf e => ocOf' a.1) ι offF' pinF' qBitL
    (fun j z => effTab χF' (tabQ' j z)) hbitP j z (PExpr.liftAtoms e) hι Dt.sp Dt.M₀
    Dt.Bt (fun a => mat a.1) Dt.hmat Dt.rd Dt.offL Dt.hoff Dt.hlaw Dt.pinL Dt.hpin Dt.hpl (qLocalPhaseOf Dt.Bt Dt.hB)
    (qLocalPhaseOf_rows Dt.Bt Dt.hB) (qLocalPhaseOf_att Dt.Bt Dt.hB) (qLocalPhaseOf_phase Dt.Bt Dt.hB) Dt.Xd Dt.hopen
    Dt.hR Dt.hH
    (qShiftAgrees_effTab χF' hA) (fun cs k => localKappa_effTab χF' hA (PExpr.liftAtoms e) cs k)
  rw [qTemplateOf_liftIn (D := D) nb sc atomQ ocOf' e, value_liftIn] at h
  exact h

/-- The labelled Q value is determined by the bit programs, the square root of `-1` and the tables. -/
theorem QLabelData.qValueL_eq_of
    (hbitP : ∀ j z sk, qBitL.run ((j, z), sk) =
      qBitShiftRun L ι (offF' (j, z)) (pinF' (j, z)) (effTab χF' (tabQ' j z)) sk)
    (hι : ι ^ 2 = -1) {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
    {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K} {tq : Ob → QLocal} (htab : tabQ' j z = tq)
    (Dt : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf' tq (offF' (j, z)) (pinF' (j, z)) χF' ι j z e mat) :
    qValueL codeLetter L par Tab (qSkelBits ob) tabP qBitL j z (qTemplateOf nb sc atomQ ocOf' e) =
      PExpr.value dim mat e () () := by
  subst htab
  exact Dt.qValueL_eq nb codeLetter L par Tab tabP sc atomQ ι ob offF' pinF' χF' qBitL tabQ' hbitP hι

end LabelData

/-! ## The reads of the printed templates -/

section Printed

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1) (cfg : ConfigRule N W)

/-- **The bit program of the printed templates**: the bit program with offsets at the tables of the substitution of
the cell, with the lists `χK` of the ports on the paths, and the offsets of the codes. -/
abbrev qBitQOf :
    Program ((Fin nJ × (List (Fin D) × List (Fin D))) ×
      QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits) :=
  qBitShiftCtxP (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
    (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (qTbl2Program eJ (tagSteps tagTr) (codeTrOf lineR) qCellF χK) offQ pinQ L ιq

/-- **The offsets of the codes at an exterior label and tags.** -/
abbrev qOffAt (j : Fin nJ) (z : List (Fin D) × List (Fin D)) :
    QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (Option (Fin 2)) :=
  fun o => offQ.run ((j, z), o)

/-- **The fixed twists of the codes at an exterior label and tags.** -/
abbrev qPinAt (j : Fin nJ) (z : List (Fin D) × List (Fin D)) :
    QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Option (Fin 2) :=
  fun o => pinQ.run ((j, z), o)

/-- **The bit program of the printed templates computes the bit computation with offsets** at the tables of the
substitution of the exterior label it enumerates. -/
theorem qBitQOf_run (j : Fin nJ) (z : List (Fin D) × List (Fin D))
    (sk : QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) :
    (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq).run ((j, z), sk) =
      qBitShiftRun L ιq (qOffAt offQ j z) (qPinAt pinQ j z) (effTab (fun o => χK o.1 o.2.1)
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z)) sk := by
  rw [qBitShiftCtxProgram_run]
  exact congrArg (fun t => qBitShiftRun L ιq (qOffAt offQ j z) (qPinAt pinQ j z) t sk)
    (funext fun os => qTbl2Program_run eJ (tagSteps tagTr) (codeTrOf lineR) qCellF χK j z os)

include hMo in
/-- The local matrices of forgotten atoms are the forgotten blocks. -/
theorem mo_forget (t : Fin kt → Fin D) :
    (fun c : RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo t (forgetL c)) =
      forgetBlk (N := N) (padBlk emb (Bf t)) := by
  rw [hMo]

include hMo in
/-- The local matrices of selected atoms at a selected configuration. -/
theorem mo_cond (a b : Fin kt → Fin D) :
    (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) => Mo (cond c.1 b a) (forgetL c.2)) =
      fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
        forgetBlk (N := N) (padBlk emb (cond c.1 (Bf b) (Bf a))) c.2 := by
  funext ⟨bb, c⟩
  cases bb <;> simp [hMo, forgetBlk]

/-- **The data of the empty expression at an exterior label**: no atoms, no occurrences. -/
def qLabelDataEmpty (j : Fin nJ) (z : List (Fin D) × List (Fin D))
    (tq : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → QLocal)
    (ofs : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (Option (Fin 2)))
    (pF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Option (Fin 2))
    (cF : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → List (ZMod 2)) :
    QLabelData nb codeLetter L par Tab tabQ s (inp := (Empty.elim : Empty → List (Fin Tb.letters)))
      (out := (Empty.elim : Empty → List (Fin Tb.letters))) (fun c => qAtomQC qT (Empty.elim c : QCode _ Tb.letters _))
      (Empty.elim : Empty → QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) tq ofs pF cF ιq j z
      (PExpr.id []) (dim := fun x => strandDim (d := sdT) s x * 2 ^ nb x) (fun c => c.elim) where
  μ x := 2 ^ nb x
  bx x := Fintype.equivOfCardEq (by simp [ZMod.card])
  sp x := finProdFinEquiv.symm
  M₀ c := c.1.elim
  Bt c := c.1.elim
  hmat c := c.1.elim
  rd _ _ _ := 0
  offL c := c.1.elim
  hoff c := c.1.elim
  hlaw c := c.1.elim
  hB c := c.1.elim
  Xd :=
    { closed := fun _ => True
      h := fun p => (p.out : Empty).elim
      hh := fun p => (p.out : Empty).elim
      hlen := fun k => (k : Empty).elim
      hshift := fun k => (k : Empty).elim
      hEff := fun k => (k : Empty).elim
      hquad := fun k => (k : Empty).elim
      hker := fun p => (p.out : Empty).elim }
  pinL c := c.1.elim
  hpin c := c.1.elim
  hpl c := c.1.elim
  hopen p := (p.out : Empty).elim
  hR := ⟨fun aw => aw.1.1.elim, fun aw => aw.1.1.elim, fun aw => aw.1.1.elim⟩
  hH c := c.1.elim

include hs hι in
/-- **The empty first comparison has the Q value one** at every exterior label (the hypothesis `hcmp0` of
`qCapLinks_printed`). -/
theorem qValueL_cmp0 (z : List (Fin D) × List (Fin D)) (i : Fin nJ) :
    qValueL codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) i z (qTmpl ρ s nb qT []) =
      1 := by
  rw [qCmp0_eq ρ s nb hs qT (A := Empty) (inp := Empty.elim) (out := Empty.elim) Empty.elim
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩]
  rw [QLabelData.qValueL_eq (qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq)
    (tabQ' := fun j z => qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF (eJ.symm j) z)
    (offF' := fun jz o => offQ.run (jz, o)) (pinF' := fun jz o => pinQ.run (jz, o)) (χF' := fun o => χK o.1 o.2.1)
    (hbitP := qBitQOf_run tagTr lineR eJ qCellF offQ pinQ χK ιq) (hι := hι)
    (Dt := qLabelDataEmpty codeLetter par Tab s nb qT tabQ ιq i z _ (qOffAt offQ i z) (qPinAt pinQ i z)
      (fun o => χK o.1 o.2.1))]
  rfl

end Printed

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
