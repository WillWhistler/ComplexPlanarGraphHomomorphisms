module

public import SymPlGH.Decision.Compile.Bal.ListTok

/-!
# The check families on data

See Section 14. Each family of checks of a shape that quantifies over
remainders, symmetric letters or encoding blocks, or tests listed memberships between words, is
restated on data: remainders and letters by their numbers, words by token lists, encoding blocks by
the forward pass on data (`Prog.sencTT`), passages through words by folds over their tokens. The
restatements are equal to the families (`pairsT_eq`, `adjsT_eq`, `remT_eq`, `rangeT_eq`, `pfxT_eq`,
`slideT_eq`, `passT_eq`, `catSlideT_eq`, `ctxT_eq`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile
open SymPlGH.Decision.RealTest

/-- A flat map over `finRange n` equals the flat map over `range n` of a function agreeing on the
    values. -/
theorem flatMap_finRange {β : Type} {n : ℕ} (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ l (hl : l < n), f ⟨l, hl⟩ = g l) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have e : f = fun l => g l.val := funext fun l => h l.val l.isLt
  subst e
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- A map over `finRange n` equals the map over `range n` of a function agreeing on the values. -/
theorem map_finRange {β : Type} {n : ℕ} (f : Fin n → β) (g : ℕ → β)
    (h : ∀ l (hl : l < n), f ⟨l, hl⟩ = g l) : (List.finRange n).map f = (List.range n).map g := by
  have e : f = fun l => g l.val := funext fun l => h l.val l.isLt
  subst e
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The canonical symmetric word of a normalized list followed by the codes `0` and `1` is the
    canonical word tensored with the empty word. -/
theorem canonS_tensor_empty (u : List ℕ) :
    s.canonS (Prog.nrm s u ++ [0] ++ [1]) = .tensor (s.canonS u) .empty := by
  rw [show Prog.nrm s u ++ [0] ++ [1] = Prog.nrm s u ++ Prog.nrm s [0] ++ [1] from rfl, Prog.canonS_cat]
  rfl

/-- The symbolic passage of the empty word through a letter is the numbered passage at the
    reference code. -/
theorem spl_empty (L : s.Sym ⊕ s.Rem) : s.spl s.mvar .empty L = Prog.splN' s [0] (s.gidx L) :=
  Prog.spl_canonS s [0] L

/-- The code `l + 1` decodes to the remainder letter of index `l`. -/
theorem odec_succ {l : ℕ} (hl : l < s.nrem) : s.odec (l + 1) = some ⟨l, hl⟩ := by
  simp [odec, hl]

/-! ### Memberships of the listed maps -/

/-- The pair tests on data. -/
def pairsT : List RFormula :=
  s.bmaps.flatMap fun b => s.bmaps.flatMap fun b' =>
    if s.bok b ∧ s.bok b' ∧ b.2.1 = b'.1 then
      [s.lmemT Ms b.1 (Prog.nrm s b.2.2.1 ++ Prog.nrm s b'.2.2.1 ++ [1]) b'.2.1 [0]
        (s.spair Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.sl (s.canonS b'.2.2.1))
          (s.rl (s.odec b.2.1)) (s.rl (s.odec b'.2.1)) (Ms b.2.2.2) (Ms b'.2.2.2))]
    else []

/-- The token form of the pair checks is their formula form. -/
theorem pairsT_eq : s.pairsT Ms = s.pairsF Ms := by
  unfold pairsT pairsF
  refine List.flatMap_congr fun b _ => List.flatMap_congr fun b' _ => ?_
  split_ifs
  · rw [lmemT_eq, Prog.canonS_cat, canonS_zero]
  · rfl

/-- The adjoint tests on data. -/
def adjsT : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then
    [s.lmemT Ms b.2.1 [0] b.1 b.2.2.1
      (s.sstar Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2))]
    else []

/-- The token form of the adjoint checks is their formula form. -/
theorem adjsT_eq : s.adjsT Ms = s.adjsF Ms := by
  unfold adjsT adjsF
  refine List.flatMap_congr fun b _ => ?_
  split_ifs
  · rw [lmemT_eq, canonS_zero]
  · rfl

/-! ### Tests of the decompositions -/

/-- One remainder test on data. -/
def remOneT (b : ℕ × ℕ × List ℕ × ℕ) (l : ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemT s.mvar x.1 (Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]) x'.1 (Prog.nrm s x'.2.1 ++ [0] ++ [1])
    (s.sbTest s.mvar (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1))
      [s.nsym + l + 1] (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1))
      (s.sl (s.canonS x'.2.1)) (Prog.splN' s b.2.2.1 (s.nsym + l))
      (Prog.splN' s [0] (s.nsym + l)) (s.mvar b.2.2.2) (s.mvar x.2.2) (s.mvar x'.2.2))

/-- The remainder check at a remainder letter is its token form at the index of the letter. -/
theorem remOne_eq (b : ℕ × ℕ × List ℕ × ℕ) (l : s.Rem) (x x' : ℕ × List ℕ × ℕ) :
    s.remOne s.mvar b l x x' = s.remOneT b l.val x x' := by
  rw [remOneT, lmemT_eq, Prog.canonS_cat, canonS_tensor_empty, remOne, spl_empty, Prog.spl_canonS]
  rfl

/-- The remainder tests on data. -/
def remT : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then (List.range s.nrem).flatMap fun l =>
    (s.eblk b.1 l).flatMap fun x => (s.eblk b.2.1 l).map fun x' => s.remOneT b l x x'
    else []

/-- The token form of the remainder checks is their formula form. -/
theorem remT_eq : s.remT = s.remF s.mvar := by
  unfold remT remF
  refine List.flatMap_congr fun b _ => ?_
  split_ifs
  · refine (flatMap_finRange _ _ fun l hl => ?_).symm
    simp only [remOne_eq]
  · rfl

/-- One range test on data. -/
def rangeOneT (k m : ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemT Ms x.1 x.2.1 x'.1 x'.2.1
    (s.scomp (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) [s.rcodeN k, s.nsym + m + 1]
      (s.rl (s.odec x'.1) ++ s.sl (s.canonS x'.2.1)) (Ms x'.2.2)
      (s.sadj [s.rcodeN k, s.nsym + m + 1] (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) (Ms x.2.2)))

/-- The range tests on data. -/
def rangeT : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => (List.range s.nrem).flatMap fun m =>
    (s.eblk k m).flatMap fun x => (s.eblk k m).map fun x' => s.rangeOneT Ms k m x x'

/-- The token form of the range checks is their formula form. -/
theorem rangeT_eq : s.rangeT Ms = s.rangeF Ms := by
  unfold rangeT rangeF
  refine List.flatMap_congr fun k _ => (flatMap_finRange _ _ fun m hm => ?_).symm
  simp only [rangeOne, rangeOneT, lmemT_eq]

/-- One prefix test on data. -/
def pfxOneT (k : ℕ) (b : ℕ × ℕ × List ℕ × ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemT Ms x.1 (Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]) x'.1 (Prog.nrm s x'.2.1 ++ [0] ++ [1])
    (s.spre Ms [s.rcodeN k] (s.rl (s.odec b.1)) (s.rl (s.odec b.2.1)) (s.sl (s.canonS b.2.2.1)) [0]
      (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1)) (s.sl (s.canonS x'.2.1))
      (Ms x.2.2) (Ms x'.2.2)
      (s.sbHat Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2)))

/-- The prefix tests on data. -/
def pfxT : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then
      (s.eblk k (b.1 - 1)).flatMap fun x => (s.eblk k (b.2.1 - 1)).map fun x' => s.pfxOneT Ms k b x x'
    else []

/-- The token form of the prefix checks is their formula form. -/
theorem pfxT_eq : s.pfxT Ms = s.pfxF Ms := by
  unfold pfxT pfxF
  refine List.flatMap_congr fun k _ => List.flatMap_congr fun b _ => ?_
  split_ifs
  · simp only [pfxOne, pfxOneT, lmemT_eq, Prog.canonS_cat, canonS_tensor_empty]
  · rfl

/-! ### Slides and passages -/

/-- The slide test with the passages and the word of the listed map as parameters. -/
def slideG (a : ℕ) (lm lm' : List ℕ) (Pl Pl' : SM) (lB : List ℕ) (PB : SM) (k : ℕ) : RFormula :=
  s.eqAt ([a + 1] ++ (lm ++ lB)) (lm' ++ [a + 1])
    (s.scomp ([a + 1] ++ (lm ++ lB)) ([a + 1] ++ lm') (lm' ++ [a + 1])
      Pl' (s.swl Ms [a + 1] (lm ++ lB) lm' (Ms k)))
    (s.scomp ([a + 1] ++ (lm ++ lB)) (([a + 1] ++ lm) ++ lB) (lm' ++ [a + 1])
      (s.scomp (([a + 1] ++ lm) ++ lB) ((lm ++ [a + 1]) ++ lB) (lm' ++ [a + 1])
        (s.scomp ((lm ++ [a + 1]) ++ lB) (lm ++ ([a + 1] ++ lB)) (lm' ++ [a + 1])
          (s.scomp (lm ++ ([a + 1] ++ lB)) (lm ++ (lB ++ [a + 1])) (lm' ++ [a + 1])
            (s.scomp (lm ++ (lB ++ [a + 1])) ((lm ++ lB) ++ [a + 1]) (lm' ++ [a + 1])
              (s.swr Ms (lm ++ lB) lm' [a + 1] (Ms k))
              (s.sAI Ms lm lB [a + 1]))
            (s.swl Ms lm ([a + 1] ++ lB) (lB ++ [a + 1]) PB))
          (s.sA Ms lm [a + 1] lB))
        (s.swr Ms ([a + 1] ++ lm) (lm ++ [a + 1]) lB Pl))
      (s.sAI Ms [a + 1] lm lB))

/-- The slide formula of a symmetric letter is the general slide formula at its passage matrices. -/
theorem slideAt_eq (a : s.Sym) (lm lm' : List ℕ) (l l' : ℕ) (B : Word s.Sym) (k : ℕ) :
    s.slideAt Ms a lm lm' l l' B k = s.slideG Ms a.val lm lm' (Ms (s.passIdx a.val l))
      (Ms (s.passIdx a.val l')) (s.sl B) (s.spassS Ms (.letter a) B) k := rfl

/-- The passage of the letter number `a` through the symmetric word of a token list. -/
def spassW (a : ℕ) (u : List ℕ) : SM :=
  (Prog.wcata (([0] : List ℕ), Prog.spass0 s Ms [a + 1]) (Prog.spassSLeaf s Ms a)
    (Prog.spassSNd s Ms [a + 1]) (decW u)).2

/-- The symbolic passage of a letter through a canonical symmetric word is its numbered passage
    through the code list. -/
theorem spassS_canonS (a : s.Sym) (u : List ℕ) :
    s.spassS Ms (.letter a) (s.canonS u) = s.spassW Ms a.val u :=
  congrArg Prod.snd (Prog.spassS_wdec s Ms a (decW u))

/-- One slide test on data. -/
def slideOneT (a : ℕ) (b : ℕ × ℕ × List ℕ × ℕ) : RFormula :=
  s.slideG Ms a (s.rl (s.odec b.1)) (s.rl (s.odec b.2.1)) (Ms (s.passIdx a (b.1 - 1)))
    (Ms (s.passIdx a (b.2.1 - 1))) (s.sl (s.canonS b.2.2.1)) (s.spassW Ms a b.2.2.1) b.2.2.2

/-- The slide tests on data. -/
def slideT : List RFormula :=
  (List.range s.nsym).flatMap fun a => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then [s.slideOneT Ms a b] else []

/-- The token form of the slide checks is their formula form. -/
theorem slideT_eq : s.slideT Ms = s.slideF Ms := by
  unfold slideT slideF
  refine (flatMap_finRange _ _ fun a ha => List.flatMap_congr fun b _ => ?_).symm
  split_ifs
  · rw [slideOne, slideAt_eq, spassS_canonS]; rfl
  · rfl

/-- The passage tests on data. -/
def passT : List RFormula :=
  (List.range s.nrem).flatMap fun l => s.allSym.map fun g =>
    s.lmemT s.mvar (l + 1) g.1 (l + 1) g.2.1
      (s.sqmap s.mvar [s.nsym + l + 1] (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1))
        (Prog.splN' s g.1 (s.nsym + l)) (Prog.splN' s g.2.1 (s.nsym + l)) (s.mvar g.2.2))

/-- The token form of the passage checks is their formula form. -/
theorem passT_eq : s.passT = s.passF s.mvar := by
  unfold passT passF
  refine (flatMap_finRange _ _ fun l hl => List.map_congr_left fun g _ => ?_).symm
  rw [lmemT_eq, odec_succ s hl, Prog.spl_canonS, Prog.spl_canonS]
  rfl

/-- The slide test of a generator of the whole category with the passages as parameters. -/
def catSlideG (a : ℕ) (lX lY : List ℕ) (PY PX : SM) (k : ℕ) : RFormula :=
  s.eqAt ([a + 1] ++ lX) (lY ++ [a + 1])
    (s.scomp ([a + 1] ++ lX) ([a + 1] ++ lY) (lY ++ [a + 1]) PY (s.swl Ms [a + 1] lX lY (Ms k)))
    (s.scomp ([a + 1] ++ lX) (lX ++ [a + 1]) (lY ++ [a + 1]) (s.swr Ms lX lY [a + 1] (Ms k)) PX)

/-- The passage of the letter number `a` through the right-nested word of a flat code list. -/
def spassG (a : ℕ) (l : List ℕ) : SM := (l.foldr (Prog.spassCStep s Ms a) ([], Prog.spass0 s Ms [a + 1])).2

/-- The slide tests of the generators of the whole category on data. -/
def catSlideT : List RFormula :=
  s.catGens.flatMap fun g => (List.range s.nsym).map fun a =>
    s.catSlideG Ms a (s.gl' (s.canonG g.1)) (s.gl' (s.canonG g.2.1)) (s.spassG Ms a g.2.1) (s.spassG Ms a g.1) g.2.2

/-- The token form of the category slide checks is their formula form. -/
theorem catSlideT_eq : s.catSlideT Ms = s.catSlideF Ms := by
  unfold catSlideT catSlideF
  refine List.flatMap_congr fun g _ => (map_finRange _ _ fun a ha => ?_).symm
  first | rw [catSlideOne, catSlideG, Prog.spass_canonG, Prog.spass_canonG] | (rw [catSlideOne]; dsimp only; rw [catSlideG, Prog.spass_canonG, Prog.spass_canonG])
  rfl

/-! ### Context tests -/

/-- One context test on data. -/
def ctxOneT (k : ℕ) (g : List ℕ × List ℕ × ℕ) (p p' : Prog.TB) : RFormula :=
  s.lmemT s.mvar p.1 p.2.1 p'.1 p'.2.1
    (s.scomp (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1))
      (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1))
      (s.scomp ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1)) ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.2.1))
        (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1)) p'.2.2
        (s.swl s.mvar (s.rl (s.odec k) ++ [0]) (s.gl' (s.canonG g.1)) (s.gl' (s.canonG g.2.1)) (s.mvar g.2.2)))
      (s.sadj ((s.rl (s.odec k) ++ [0]) ++ s.gl' (s.canonG g.1)) (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) p.2.2))

/-- The context tests on data, at the remainders that encodings reach. -/
def ctxT : List RFormula :=
  s.catGens.flatMap fun g => (List.range (s.nrem + 1)).flatMap fun k =>
    cond (s.startB k) ((Prog.sencTT s g.1 [(k, [0], [])]).flatMap fun p =>
      (Prog.sencTT s g.2.1 [(k, [0], [])]).map fun p' => s.ctxOneT k g p p') []

/-- The token form of the context checks is their formula form. -/
theorem ctxT_eq : s.ctxT = s.ctxF s.mvar := by
  unfold ctxT ctxF
  refine List.flatMap_congr fun g _ => List.flatMap_congr fun k _ => ?_
  congr 1
  rw [Prog.senc_canonG_tok, Prog.senc_canonG_tok, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun p' _ => ?_
  rw [Function.comp_apply, ctxOneT, lmemT_eq]
  rfl

end Shape

end SymPlGH.Decision.Compile.Bal
