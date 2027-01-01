module

public import SymPlGH.Decision.Compile.Bal.SymPass

/-!
# Symbolic readings of the tested maps

Lemma 43.2: the maps tested by the word lemma — the transitions `T_{iU,l}` through
a block of `e_{il}` (`trans`), the maps `b 1_l` read as maps of normal words (`bHat`, `bTest`), the
prefixed maps (`pre`), the pairs `b'(b 1_{B'})` (`pair`), the adjoints `b*` (`star'`), the conjugated
symmetric maps `c_{W,l}(f 1_l)c_{U,l}^*` (`qmap`), the terms `(b 1_V)(1_i s)` (`term`) and the encodings
`E_{iU;X}` (`enc`) — have symbolic readings built along their definitions (`Shape.strans`, ...),
and in a model each evaluates to the reading of the map (`Model.eval_strans`, ...).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The symbolic `b ρ⁻¹ : R_i B → R_j 1`. -/
def sbHat (li lB lj : List ℕ) (Bm : SM) : SM := s.scomp (li ++ lB) lj (lj ++ [0]) (s.sruI Ms lj) Bm

/-- The symbolic transition `T^x_{iU,l}`: `Pl` the passage of `U` through the letter, `Xm` the
block. -/
def strans (li lU lL lk lV : List ℕ) (Pl Xm : SM) : SM :=
  s.scomp ((li ++ lU) ++ lL) (li ++ (lU ++ lL)) (lk ++ (lV ++ lU))
    (s.scomp (li ++ (lU ++ lL)) (li ++ (lL ++ lU)) (lk ++ (lV ++ lU))
      (s.scomp (li ++ (lL ++ lU)) ((li ++ lL) ++ lU) (lk ++ (lV ++ lU))
        (s.scomp ((li ++ lL) ++ lU) ((lk ++ lV) ++ lU) (lk ++ (lV ++ lU))
          (s.sA Ms lk lV lU)
          (s.swr Ms (li ++ lL) (lk ++ lV) lU Xm))
        (s.sAI Ms li lL lU))
      (s.swl Ms li (lU ++ lL) (lL ++ lU) Pl))
    (s.sA Ms li lU lL)

/-- The symbolic test `T_{j1,l}(b 1_l)T_{iB,l}^*` at two blocks. -/
def sbTest (li lB lj lL xk xV yk yV : List ℕ) (PlB Pl0 Bm Xm Ym : SM) : SM :=
  s.scomp (xk ++ (xV ++ lB)) ((li ++ lB) ++ lL) (yk ++ (yV ++ [0]))
    (s.scomp ((li ++ lB) ++ lL) ((lj ++ [0]) ++ lL) (yk ++ (yV ++ [0]))
      (s.strans Ms lj [0] lL yk yV Pl0 Ym)
      (s.swr Ms (li ++ lB) (lj ++ [0]) lL (s.sbHat Ms li lB lj Bm)))
    (s.sadj ((li ++ lB) ++ lL) (xk ++ (xV ++ lB)) (s.strans Ms li lB lL xk xV PlB Xm))

/-- The symbolic prefixed map `pre x y g`. -/
def spre (li lm lm' lU lW xk xV yk yV : List ℕ) (Xm Ym Gm : SM) : SM :=
  s.scomp (xk ++ (xV ++ lU)) ((xk ++ xV) ++ lU) (yk ++ (yV ++ lW))
    (s.scomp ((xk ++ xV) ++ lU) ((li ++ lm) ++ lU) (yk ++ (yV ++ lW))
      (s.scomp ((li ++ lm) ++ lU) (li ++ (lm ++ lU)) (yk ++ (yV ++ lW))
        (s.scomp (li ++ (lm ++ lU)) (li ++ (lm' ++ lW)) (yk ++ (yV ++ lW))
          (s.scomp (li ++ (lm' ++ lW)) ((li ++ lm') ++ lW) (yk ++ (yV ++ lW))
            (s.scomp ((li ++ lm') ++ lW) ((yk ++ yV) ++ lW) (yk ++ (yV ++ lW))
              (s.sA Ms yk yV lW)
              (s.swr Ms (li ++ lm') (yk ++ yV) lW Ym))
            (s.sAI Ms li lm' lW))
          (s.swl Ms li (lm ++ lU) (lm' ++ lW) Gm))
        (s.sA Ms li lm lU))
      (s.swr Ms (xk ++ xV) (li ++ lm) lU (s.sadj (li ++ lm) (xk ++ xV) Xm)))
    (s.sAI Ms xk xV lU)

/-- The symbolic pair `b'(b 1_{B'})ρ⁻¹`. -/
def spair (li lB lB' lj lk : List ℕ) (Bm Bm' : SM) : SM :=
  s.scomp (li ++ (lB ++ lB')) ((li ++ lB) ++ lB') (lk ++ [0])
    (s.scomp ((li ++ lB) ++ lB') (lj ++ lB') (lk ++ [0])
      (s.scomp (lj ++ lB') lk (lk ++ [0]) (s.sruI Ms lk) Bm')
      (s.swr Ms (li ++ lB) lj lB' Bm))
    (s.sAI Ms li lB lB')

/-- The symbolic adjoint `b*` read from `R_j 1`. -/
def sstar (li lB lj : List ℕ) (Bm : SM) : SM :=
  s.scomp (lj ++ [0]) lj (li ++ lB) (s.sadj (li ++ lB) lj Bm) (s.sru Ms lj)

/-- The symbolic conjugated map `c_{W,l}(f 1_l)c_{U,l}^*`. -/
def sqmap (lL lU lW : List ℕ) (PU PW F : SM) : SM :=
  s.scomp (lL ++ lU) (lU ++ lL) (lL ++ lW)
    (s.scomp (lU ++ lL) (lW ++ lL) (lL ++ lW) PW (s.swr Ms lU lW lL F))
    (s.sadj (lU ++ lL) (lL ++ lU) PU)

/-- The symbolic term `(b 1_V)(1_i s)`. -/
def sterm (li lU lB lV lj : List ℕ) (Bm Sm : SM) : SM :=
  s.scomp (li ++ lU) (li ++ (lB ++ lV)) (lj ++ lV)
    (s.scomp (li ++ (lB ++ lV)) ((li ++ lB) ++ lV) (lj ++ lV)
      (s.swr Ms (li ++ lB) lj lV Bm) (s.sAI Ms li lB lV))
    (s.swl Ms li lU (lB ++ lV) Sm)

/-- The flat code list of `R_i`. -/
def rl (i : Option s.Rem) : List ℕ := [s.rcode i]

/-- **The symbolic encoding blocks** `E_{iU;Y}` Lemma 43.2. -/
def senc : Word (s.Sym ⊕ s.Rem) → Option s.Rem → Word s.Sym → List (Option s.Rem × Word s.Sym × SM)
  | .empty, i, U => [(i, U, s.sru Ms (s.rl i ++ s.sl U))]
  | .letter (.inl a), i, U =>
    [(i, .tensor (.letter a) U, s.scomp ((s.rl i ++ s.sl U) ++ [s.gc (.inl a)])
      (s.rl i ++ (s.sl U ++ [s.gc (.inl a)])) (s.rl i ++ ([s.gc (.inl a)] ++ s.sl U))
      (s.swl Ms (s.rl i) (s.sl U ++ [s.gc (.inl a)]) ([s.gc (.inl a)] ++ s.sl U) (s.spl Ms U (.inl a)))
      (s.sA Ms (s.rl i) (s.sl U) [s.gc (.inl a)]))]
  | .letter (.inr l), i, U => (s.eblk (s.ocode i) l.val).map fun x =>
    (s.odec x.1, .tensor (s.canonS x.2.1) U,
      s.strans Ms (s.rl i) (s.sl U) [s.gc (.inr l)] (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1))
        (s.spl Ms U (.inr l)) (Ms x.2.2))
  | .tensor Y₁ Y₂, i, U => (senc Y₁ i U).flatMap fun p => (senc Y₂ p.1 p.2.1).map fun q =>
    (q.1, q.2.1, s.scomp ((s.rl i ++ s.sl U) ++ (s.gl' Y₁ ++ s.gl' Y₂))
      (((s.rl i ++ s.sl U) ++ s.gl' Y₁) ++ s.gl' Y₂) (s.rl q.1 ++ s.sl q.2.1)
      (s.scomp (((s.rl i ++ s.sl U) ++ s.gl' Y₁) ++ s.gl' Y₂) ((s.rl p.1 ++ s.sl p.2.1) ++ s.gl' Y₂)
        (s.rl q.1 ++ s.sl q.2.1) q.2.2
        (s.swr Ms ((s.rl i ++ s.sl U) ++ s.gl' Y₁) (s.rl p.1 ++ s.sl p.2.1) (s.gl' Y₂) p.2.2))
      (s.sAI Ms (s.rl i ++ s.sl U) (s.gl' Y₁) (s.gl' Y₂)))

end Shape

/-- The letter list of every optional remainder is nonempty. -/
theorem Shape.rl_ne (s : Shape) (i : Option s.Rem) : s.rl i ≠ [] := by simp [Shape.rl]

/-- The letter list of every optional remainder is inner. -/
theorem Shape.inner_rl {s : Shape} (i : Option s.Rem) : s.Inner (s.rl i) :=
  Shape.inner_singleton.2 (Shape.rcode_le i)

macro_rules
  | `(tactic| inner_codes) => `(tactic| ((try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil,
      Shape.inner_singleton, Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode,
      Shape.gc_le_ncode, Shape.inner_sl, Shape.inner_gl, Shape.inner_rl, Nat.zero_le, and_self, and_true,
      true_and] at *) <;>
      (try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil, Shape.inner_singleton,
        Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode, Shape.gc_le_ncode,
        Shape.inner_sl, Shape.inner_gl, Shape.inner_rl, Nat.zero_le, and_self, and_true, true_and, *]) <;> done))

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- The normal word at a remainder and a symmetric word has the remainder's letter list followed by
    the word's. -/
theorem ol_normal (i : Option s.Rem) (U : Word s.Sym) :
    M.r.ol (normal M.R M.D i U) = s.rl i ++ s.sl U := by
  rw [M.r.ol_tensor, M.ol_rem, M.ol_real]; rfl


/-- The symbolic form of the map `b̂` evaluates to its reading, given a symbolic reading of `b`. -/
theorem eval_sbHat (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i j : Option s.Rem} {B : Word s.Sym}
    {b : rem M.R i ⊗ real M.D B ⟶ rem M.R j} {Bm : SM} (hB : SM.eval y Bm = M.r.read b) :
    SM.eval y (s.sbHat Ms (s.rl i) (s.sl B) (s.rl j) Bm) = M.r.read (bHat b) := by
  rw [Shape.sbHat, bHat]
  exact M.eval_scomp (M.ol_normal i B) (M.ol_rem j) (by rw [M.r.ol_tensor, M.ol_rem, M.ol_unit]; rfl)
    hB (M.eval_sruI hM (M.ol_rem j) (s.rl_ne j))

/-- Letter lists of objects built from words. -/
macro "olt" : tactic => `(tactic| (simp only [FlatCat.ol_tensor, Model.ol_rem, Model.ol_real,
  Model.ol_greal, Model.ol_unit, Model.ol_gl, Model.ol_D, Model.ol_R, Model.ol_normal] <;> try rfl))

/-- The symbolic transition evaluates to the reading of the transition of the block. -/
theorem eval_strans (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) {i : Option s.Rem}
    {l : s.Rem} (U : Word s.Sym) (x : Block M.R M.D (rem M.R i ⊗ gl M.R M.D (.inr l))) {Xm : SM}
    (hX : SM.eval y Xm = M.r.read x.2.2) :
    SM.eval y (s.strans Ms (s.rl i) (s.sl U) [s.gc (.inr l)] (s.rl x.1) (s.sl x.2.1)
      (s.spl Ms U (.inr l)) Xm) = M.r.read (Words.trans Dt.P U x) := by
  rw [Shape.strans, Words.trans]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sA hM (M.ol_rem i) (M.ol_real U) (M.ol_gl _) (s.rl_ne i)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swl hM (M.ol_rem i) (by olt) (by olt) (s.rl_ne i) (M.eval_spl hM hS U (.inr l))) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_rem i) (M.ol_gl _) (M.ol_real U) (s.rl_ne i)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (by olt) (M.ol_real U) (by simp [Shape.rl]) (s.sl_ne U) hX) ?_
  exact M.eval_sA hM (M.ol_rem _) (M.ol_real _) (M.ol_real U) (s.rl_ne _)

/-- In matching data, the symbolic test of a map `b` evaluates to the reading of the test map. -/
theorem eval_sbTest (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) {i j : Option s.Rem}
    {l : s.Rem} {B : Word s.Sym} (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j)
    (x : Block M.R M.D (rem M.R i ⊗ gl M.R M.D (.inr l)))
    (x' : Block M.R M.D (rem M.R j ⊗ gl M.R M.D (.inr l))) {Bm Xm Ym : SM}
    (hB : SM.eval y Bm = M.r.read b) (hX : SM.eval y Xm = M.r.read x.2.2)
    (hY : SM.eval y Ym = M.r.read x'.2.2) :
    SM.eval y (s.sbTest Ms (s.rl i) (s.sl B) (s.rl j) [s.gc (.inr l)] (s.rl x.1) (s.sl x.2.1)
      (s.rl x'.1) (s.sl x'.2.1) (s.spl Ms B (.inr l)) (s.spl Ms .empty (.inr l)) Bm Xm Ym) =
      M.r.read (bTest (d := M.d) Dt.P b x x') := by
  rw [Shape.sbTest, bTest]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sadj (by olt) (by olt) (M.eval_strans hM hS B x hX)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (by olt) (M.ol_gl _) (by simp [Shape.rl]) (by simp)
      (M.eval_sbHat hM hB)) ?_
  exact M.eval_strans hM hS .empty x' hY

/-- The symbolic prefix term of two blocks evaluates to the reading of the prefix map. -/
theorem eval_spre (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i : Option s.Rem} {m m' : s.Rem}
    {U W : Word s.Sym} (x : Block M.R M.D (rem M.R i ⊗ gl M.R M.D (.inr m)))
    (x' : Block M.R M.D (rem M.R i ⊗ gl M.R M.D (.inr m')))
    (g : gl M.R M.D (.inr m) ⊗ real M.D U ⟶ gl M.R M.D (.inr m') ⊗ real M.D W) {Xm Ym Gm : SM}
    (hX : SM.eval y Xm = M.r.read x.2.2) (hY : SM.eval y Ym = M.r.read x'.2.2)
    (hG : SM.eval y Gm = M.r.read g) :
    SM.eval y (s.spre Ms (s.rl i) [s.gc (.inr m)] [s.gc (.inr m')] (s.sl U) (s.sl W) (s.rl x.1)
      (s.sl x.2.1) (s.rl x'.1) (s.sl x'.2.1) Xm Ym Gm) = M.r.read (pre (d := M.d) x x' g) := by
  rw [Shape.spre, pre]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_rem _) (M.ol_real _) (M.ol_real U) (s.rl_ne _)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (by olt) (M.ol_real U) (by simp [Shape.rl]) (s.sl_ne U)
      (M.eval_sadj (by olt) (by olt) hX)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sA hM (M.ol_rem i) (M.ol_gl _) (M.ol_real U) (s.rl_ne i)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swl hM (M.ol_rem i) (by olt) (by olt) (s.rl_ne i) hG) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_rem i) (M.ol_gl _) (M.ol_real W) (s.rl_ne i)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (by olt) (M.ol_real W) (by simp [Shape.rl]) (s.sl_ne W) hY) ?_
  exact M.eval_sA hM (M.ol_rem _) (M.ol_real _) (M.ol_real W) (s.rl_ne _)

/-- The symbolic pair term `b'(b 1)` evaluates to the reading of the pair map. -/
theorem eval_spair (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i j k : Option s.Rem} {B B' : Word s.Sym}
    (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j) (b' : rem M.R j ⊗ real M.D B' ⟶ rem M.R k)
    {Bm Bm' : SM} (hB : SM.eval y Bm = M.r.read b) (hB' : SM.eval y Bm' = M.r.read b') :
    SM.eval y (s.spair Ms (s.rl i) (s.sl B) (s.sl B') (s.rl j) (s.rl k) Bm Bm') =
      M.r.read (pair b b') := by
  rw [Shape.spair, pair]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_rem i) (M.ol_real B) (M.ol_real B') (s.rl_ne i)) ?_
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (M.ol_rem j) (M.ol_real B') (s.rl_ne j) (s.sl_ne B') hB) ?_
  exact M.eval_scomp (by olt) (M.ol_rem k) (by olt) hB' (M.eval_sruI hM (M.ol_rem k) (s.rl_ne k))

/-- The symbolic adjoint term `b*` evaluates to the reading of the adjoint map. -/
theorem eval_sstar (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i j : Option s.Rem} {B : Word s.Sym}
    (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j) {Bm : SM} (hB : SM.eval y Bm = M.r.read b) :
    SM.eval y (s.sstar Ms (s.rl i) (s.sl B) (s.rl j) Bm) = M.r.read (star' (d := M.d) b) := by
  rw [Shape.sstar, star']
  exact M.eval_scomp (by olt) (M.ol_rem j) (by olt) (M.eval_sru hM (M.ol_rem j) (s.rl_ne j))
    (M.eval_sadj (by olt) (M.ol_rem j) hB)

/-- In matching data, the symbolic query map evaluates to the reading of the query map. -/
theorem eval_sqmap (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (l : s.Rem)
    {U W : Word s.Sym} (f : real M.D U ⟶ real M.D W) {F : SM} (hF : SM.eval y F = M.r.read f) :
    SM.eval y (s.sqmap Ms [s.gc (.inr l)] (s.sl U) (s.sl W) (s.spl Ms U (.inr l))
      (s.spl Ms W (.inr l)) F) = M.r.read (qmap (d := M.d) Dt.P l f) := by
  rw [Shape.sqmap, qmap]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sadj (by olt) (by olt) (M.eval_spl hM hS U (.inr l))) ?_
  exact M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (M.ol_real U) (M.ol_real W) (M.ol_gl _) (s.sl_ne W) (by simp) hF)
    (M.eval_spl hM hS W (.inr l))

/-- The symbolic term of `H` built from `b` and `σ` evaluates to the reading of that term. -/
theorem eval_sterm (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {i j : Option s.Rem} {B U V : Word s.Sym}
    (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j) (σ : real M.D U ⟶ real M.D B ⊗ real M.D V)
    {Bm Sm : SM} (hB : SM.eval y Bm = M.r.read b) (hσ : SM.eval y Sm = M.r.read σ) :
    SM.eval y (s.sterm Ms (s.rl i) (s.sl U) (s.sl B) (s.sl V) (s.rl j) Bm Sm) =
      M.r.read (term b σ) := by
  rw [Shape.sterm, term]
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swl hM (M.ol_rem i) (M.ol_real U) (by olt) (s.rl_ne i) hσ) ?_
  exact M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_rem i) (M.ol_real B) (M.ol_real V) (s.rl_ne i))
    (M.eval_swr hM (by olt) (M.ol_rem j) (M.ol_real V) (s.rl_ne j) (s.sl_ne V) hB)

/-- A block of an encoding and a symbolic block agree. -/
def BRel {X : M.C} (y : ℕ → ℝ) (q : Block M.R M.D X) (p : Option s.Rem × Word s.Sym × SM) : Prop :=
  q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ SM.eval y p.2.2 = M.r.read q.2.2

/-- The symbolic encoding of the empty word matches the encoding blocks. -/
theorem senc_empty (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (i : Option s.Rem) (U : Word s.Sym) :
    List.Forall₂ (M.BRel y) (enc Dt.P Dt.E .empty i U) (s.senc Ms .empty i U) := by
  refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ List.Forall₂.nil
  exact M.eval_sru hM (M.ol_normal i U) (by simp [Shape.rl])

/-- The symbolic encoding of a symmetric letter matches the encoding blocks. -/
theorem senc_inl (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (a : s.Sym)
    (i : Option s.Rem) (U : Word s.Sym) :
    List.Forall₂ (M.BRel y) (enc Dt.P Dt.E (.letter (.inl a)) i U) (s.senc Ms (.letter (.inl a)) i U) := by
  refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ List.Forall₂.nil
  exact M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sA hM (M.ol_rem i) (M.ol_real U) (M.ol_gl _) (s.rl_ne i))
    (M.eval_swl hM (M.ol_rem i) (by olt) (by olt) (s.rl_ne i) (M.eval_spl hM hS U (.inl a)))

/-- The symbolic encoding of a remainder letter matches the encoding blocks. -/
theorem senc_inr (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (l : s.Rem)
    (i : Option s.Rem) (U : Word s.Sym) :
    List.Forall₂ (M.BRel y) (enc Dt.P Dt.E (.letter (.inr l)) i U) (s.senc Ms (.letter (.inr l)) i U) := by
  rw [enc, Shape.senc]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (hS.blocks i l).imp fun {x} {e} hxe => ?_
  obtain ⟨k, V, φ⟩ := x
  obtain ⟨h1, h2, h3⟩ := hxe
  dsimp only at h1 h2 h3 ⊢
  subst h1 h2
  refine ⟨rfl, rfl, ?_⟩
  exact M.eval_strans hM hS U ⟨_, _, φ⟩ (by rw [hM]; exact h3.symm)

/-- The symbolic encoding of a tensor word matches the encoding blocks when it does for the second
    factor. -/
theorem senc_step (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (i : Option s.Rem) (U : Word s.Sym)
    (Y₁ Y₂ : Word (s.Sym ⊕ s.Rem))
    (p : Block M.R M.D (normal M.R M.D i U ⊗ real (gl M.R M.D) Y₁)) (r : Option s.Rem × Word s.Sym × SM)
    (hpr : M.BRel y p r)
    (ih : List.Forall₂ (M.BRel y) (enc Dt.P Dt.E Y₂ p.1 p.2.1) (s.senc Ms Y₂ p.1 p.2.1)) :
    List.Forall₂ (M.BRel y)
      ((enc Dt.P Dt.E Y₂ p.1 p.2.1).map fun q => (⟨q.1, q.2.1, (α_ _ _ _).inv ≫ p.2.2 ▷ _ ≫ q.2.2⟩ :
        Block M.R M.D (normal M.R M.D i U ⊗ real (gl M.R M.D) (.tensor Y₁ Y₂))))
      ((s.senc Ms Y₂ r.1 r.2.1).map fun q => (q.1, q.2.1,
        s.scomp ((s.rl i ++ s.sl U) ++ (s.gl' Y₁ ++ s.gl' Y₂))
          (((s.rl i ++ s.sl U) ++ s.gl' Y₁) ++ s.gl' Y₂) (s.rl q.1 ++ s.sl q.2.1)
          (s.scomp (((s.rl i ++ s.sl U) ++ s.gl' Y₁) ++ s.gl' Y₂) ((s.rl r.1 ++ s.sl r.2.1) ++ s.gl' Y₂)
            (s.rl q.1 ++ s.sl q.2.1) q.2.2
            (s.swr Ms ((s.rl i ++ s.sl U) ++ s.gl' Y₁) (s.rl r.1 ++ s.sl r.2.1) (s.gl' Y₂) r.2.2))
          (s.sAI Ms (s.rl i ++ s.sl U) (s.gl' Y₁) (s.gl' Y₂)))) := by
  obtain ⟨k, V, f⟩ := p
  obtain ⟨k', V', F⟩ := r
  obtain ⟨h1, h2, h3⟩ := hpr
  dsimp only at h1 h2 h3 ih ⊢
  subst h1 h2
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine ih.imp fun {q} {r'} hqr => ⟨hqr.1, hqr.2.1, ?_⟩
  obtain ⟨e1, e2, e3⟩ := hqr
  obtain ⟨k'', V'', g⟩ := q
  obtain ⟨k₃, V₃, G⟩ := r'
  dsimp only at e1 e2 e3 ⊢
  subst e1 e2
  refine M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_sAI hM (M.ol_normal i U) (M.ol_greal Y₁) (M.ol_greal Y₂) (by simp [Shape.rl])) ?_
  exact M.eval_scomp (by olt) (by olt) (by olt)
    (M.eval_swr hM (by olt) (M.ol_normal _ _) (M.ol_greal Y₂) (by simp [Shape.rl]) (s.gl_ne Y₂) h3) e3

/-- **The symbolic encodings evaluate to the encodings** (Lemma 43.2, the transitions
`E_{iU;X}`). -/
theorem eval_senc (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) :
    ∀ (Y : Word (s.Sym ⊕ s.Rem)) (i : Option s.Rem) (U : Word s.Sym),
      List.Forall₂ (M.BRel y) (enc Dt.P Dt.E Y i U) (s.senc Ms Y i U)
  | .empty, i, U => M.senc_empty hM (Dt := Dt) i U
  | .letter (.inl a), i, U => M.senc_inl hM hS a i U
  | .letter (.inr l), i, U => M.senc_inr hM hS l i U
  | .tensor Y₁ Y₂, i, U => List.rel_flatMap (eval_senc hM hS Y₁ i U) fun p r hpr =>
      M.senc_step hM i U Y₁ Y₂ p r hpr (eval_senc hM hS Y₂ p.1 p.2.1)

end Model

end SymPlGH.Decision.Compile.Bal
