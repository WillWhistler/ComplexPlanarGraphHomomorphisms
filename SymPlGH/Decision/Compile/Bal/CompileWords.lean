module

public import SymPlGH.Decision.Compile.Bal.CompileBlocks

/-!
# The slides, passages and contexts as formulas

Lemma 43.2, the slide and appending tests: the slides of the symmetric letters through the listed maps
`b` (`SlideTests`) and through the generators of the whole category (`SlideWord`), the passage tests
`c_{W,l}(f 1_l)c_{U,l}^* ∈ H` for the symmetric generators (`PassageTests`) and the context tests of
the generators (`ContextTest`). In a model whose flat matrices are the values of the symbolic matrices
and pass the map tests, each is a finite list of formulas (`Shape.slideF`, `Shape.passF`,
`Shape.catSlideF`, `Shape.ctxF` and `Model.slides_iff`, `Model.passages_iff`, `Model.catSlides_iff`,
`Model.contexts_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The symbolic passage of a symmetric word through the remainder `R_l`, `l` a number. -/
def splN (U : Word s.Sym) (l : ℕ) : SM := s.scab Ms [s.nsym + l + 1] (fun b => Ms (s.passIdx b l)) U

/-- The slide of the symmetric letter `a` through a map `R_m B → R_{m'}` with code lists `lm`,
`lm'`, remainder numbers `l`, `l'`, word `B` and matrix `k`. -/
def slideAt (a : s.Sym) (lm lm' : List ℕ) (l l' : ℕ) (B : Word s.Sym) (k : ℕ) : RFormula :=
  s.eqAt ([a.val + 1] ++ (lm ++ s.sl B)) (lm' ++ [a.val + 1])
    (s.scomp ([a.val + 1] ++ (lm ++ s.sl B)) ([a.val + 1] ++ lm') (lm' ++ [a.val + 1])
      (s.splN Ms (.letter a) l') (s.swl Ms [a.val + 1] (lm ++ s.sl B) lm' (Ms k)))
    (s.scomp ([a.val + 1] ++ (lm ++ s.sl B)) (([a.val + 1] ++ lm) ++ s.sl B) (lm' ++ [a.val + 1])
      (s.scomp (([a.val + 1] ++ lm) ++ s.sl B) ((lm ++ [a.val + 1]) ++ s.sl B) (lm' ++ [a.val + 1])
        (s.scomp ((lm ++ [a.val + 1]) ++ s.sl B) (lm ++ ([a.val + 1] ++ s.sl B)) (lm' ++ [a.val + 1])
          (s.scomp (lm ++ ([a.val + 1] ++ s.sl B)) (lm ++ (s.sl B ++ [a.val + 1])) (lm' ++ [a.val + 1])
            (s.scomp (lm ++ (s.sl B ++ [a.val + 1])) ((lm ++ s.sl B) ++ [a.val + 1]) (lm' ++ [a.val + 1])
              (s.swr Ms (lm ++ s.sl B) lm' [a.val + 1] (Ms k))
              (s.sAI Ms lm (s.sl B) [a.val + 1]))
            (s.swl Ms lm ([a.val + 1] ++ s.sl B) (s.sl B ++ [a.val + 1]) (s.spassS Ms (.letter a) B)))
          (s.sA Ms lm [a.val + 1] (s.sl B)))
        (s.swr Ms ([a.val + 1] ++ lm) (lm ++ [a.val + 1]) (s.sl B) (s.splN Ms (.letter a) l)))
      (s.sAI Ms [a.val + 1] lm (s.sl B)))

/-- The slide of the symmetric letter `a` through the listed map `b`. -/
def slideOne (a : s.Sym) (b : ℕ × ℕ × List ℕ × ℕ) : RFormula :=
  s.slideAt Ms a (s.rl (s.odec b.1)) (s.rl (s.odec b.2.1)) (b.1 - 1) (b.2.1 - 1) (s.canonS b.2.2.1) b.2.2.2

/-- The formulas of the slides through the listed maps between nontrivial remainders. -/
def slideF : List RFormula :=
  (List.finRange s.nsym).flatMap fun a => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then [s.slideOne Ms a b] else []

/-- The formulas of the passage tests. -/
def passF : List RFormula :=
  (List.finRange s.nrem).flatMap fun l => s.allSym.map fun g =>
    s.lmemF Ms (some l) (s.canonS g.1) (some l) (s.canonS g.2.1)
      (s.sqmap Ms [s.gc (.inr l)] (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1))
        (s.spl Ms (s.canonS g.1) (.inr l)) (s.spl Ms (s.canonS g.2.1) (.inr l)) (Ms g.2.2))

/-- The slide of the symmetric letter `a` through the generator `g`. -/
def catSlideOne (a : s.Sym) (g : List ℕ × List ℕ × ℕ) : RFormula :=
  let lX := s.gl' (s.canonG g.1)
  let lY := s.gl' (s.canonG g.2.1)
  s.eqAt ([a.val + 1] ++ lX) (lY ++ [a.val + 1])
    (s.scomp ([a.val + 1] ++ lX) ([a.val + 1] ++ lY) (lY ++ [a.val + 1])
      (s.spass Ms (.letter a) (s.canonG g.2.1)) (s.swl Ms [a.val + 1] lX lY (Ms g.2.2)))
    (s.scomp ([a.val + 1] ++ lX) (lX ++ [a.val + 1]) (lY ++ [a.val + 1])
      (s.swr Ms lX lY [a.val + 1] (Ms g.2.2)) (s.spass Ms (.letter a) (s.canonG g.1)))

/-- The formulas of the slides through the generators. -/
def catSlideF : List RFormula :=
  s.catGens.flatMap fun g => (List.finRange s.nsym).map fun a => s.catSlideOne Ms a g

/-- The context test of the generator `g` at two encoding blocks. -/
def ctxOne (i : Option s.Rem) (g : List ℕ × List ℕ × ℕ) (q q' : Option s.Rem × Word s.Sym × SM) :
    RFormula :=
  let lN := s.rl i ++ [0]
  let lX := s.gl' (s.canonG g.1)
  let lY := s.gl' (s.canonG g.2.1)
  s.lmemF Ms q.1 q.2.1 q'.1 q'.2.1
    (s.scomp (s.rl q.1 ++ s.sl q.2.1) (lN ++ lX) (s.rl q'.1 ++ s.sl q'.2.1)
      (s.scomp (lN ++ lX) (lN ++ lY) (s.rl q'.1 ++ s.sl q'.2.1) q'.2.2 (s.swl Ms lN lX lY (Ms g.2.2)))
      (s.sadj (lN ++ lX) (s.rl q.1 ++ s.sl q.2.1) q.2.2))

/-- **The remainder codes that encodings reach**: the unit code `0` and the target code of a block of
some decomposition `e_{c l}` (Lemma 43.2: the encodings from the unit only pass through these
remainders). -/
def startB (k : ℕ) : Bool :=
  decide (k = 0) || !((List.range (s.nrem + 1)).all fun c => (List.range s.nrem).all fun l =>
    (s.eblk c l).all fun x => !decide (x.1 = k))

/-- The formulas of the context tests, at the remainders that encodings reach. -/
def ctxF : List RFormula :=
  s.catGens.flatMap fun g => (List.range (s.nrem + 1)).flatMap fun k =>
    cond (s.startB k) ((s.senc Ms (s.canonG g.1) (s.odec k) .empty).flatMap fun q =>
      (s.senc Ms (s.canonG g.2.1) (s.odec k) .empty).map fun q' => s.ctxOne Ms (s.odec k) g q q') []

end Shape

/-- Statements matched along a pointwise relation hold for all members of one list exactly when
    they hold for all members of the other. -/
alias forall₂_forall_iff := SymPlGH.Decision.Compile.Bal.forall₂_forall_iff'

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- The slide condition for a map whose reading is stored at `k` holds exactly when its slide
    formula holds. -/
theorem slideAt_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (a : s.Sym)
    {m m' : s.Rem} {B : Word s.Sym} (f : rem M.R (some m) ⊗ real M.D B ⟶ rem M.R (some m')) {k : ℕ}
    (hb : SM.eval y (Ms k) = M.r.read f) :
    SlideFor Dt.P (.letter a) f ↔ (s.slideAt Ms a (s.rl (some m)) (s.rl (some m')) m.val m'.val B k).Holds y := by
  have hW : M.r.ol (M.D a) = [a.val + 1] := M.ol_D a
  have hm : M.r.ol (M.R m) = s.rl (some m) := M.ol_R m
  have hm' : M.r.ol (M.R m') = s.rl (some m') := M.ol_R m'
  have hB : M.r.ol (real M.D B) = s.sl B := M.ol_real B
  have L1 : SM.eval y (s.swl Ms [a.val + 1] (s.rl (some m) ++ s.sl B) (s.rl (some m')) (Ms k)) =
      M.r.read (M.D a ◁ f) :=
    M.eval_swl hM hW (by rw [M.r.ol_tensor, hm, hB]) hm' (by simp) hb
  have L2 : SM.eval y (s.splN Ms (.letter a) m'.val) = M.r.read (Dt.P.passLetter (.letter a) (.inr m')) :=
    M.eval_spl hM hS (.letter a) (.inr m')
  have L3 : SM.eval y (s.splN Ms (.letter a) m.val) = M.r.read (Dt.P.passLetter (.letter a) (.inr m)) :=
    M.eval_spl hM hS (.letter a) (.inr m)
  have L4 := M.eval_spassS hM hS (.letter a) B
  have LHS : SM.eval y (s.scomp ([a.val + 1] ++ (s.rl (some m) ++ s.sl B)) ([a.val + 1] ++ s.rl (some m'))
      (s.rl (some m') ++ [a.val + 1]) (s.splN Ms (.letter a) m'.val)
        (s.swl Ms [a.val + 1] (s.rl (some m) ++ s.sl B) (s.rl (some m')) (Ms k))) =
      M.r.read (M.D a ◁ f ≫ Dt.P.passLetter (.letter a) (.inr m')) :=
    M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
      (by rw [M.r.ol_tensor, hW, hm']) (by rw [M.r.ol_tensor, hW, hm']) L1 L2
  have R1 := M.eval_sAI hM hW hm hB (by simp)
  have R2 : SM.eval y (s.swr Ms ([a.val + 1] ++ s.rl (some m)) (s.rl (some m) ++ [a.val + 1]) (s.sl B)
      (s.splN Ms (.letter a) m.val)) = M.r.read (Dt.P.passLetter (.letter a) (.inr m) ▷ real M.D B) :=
    M.eval_swr hM (by rw [M.r.ol_tensor, hW, hm]) (by rw [M.r.ol_tensor, hW, hm]) hB (by simp [Shape.rl])
      (s.sl_ne B) L3
  have R3 := M.eval_sA hM hm hW hB (by simp [Shape.rl])
  have R4 : SM.eval y (s.swl Ms (s.rl (some m)) ([a.val + 1] ++ s.sl B) (s.sl B ++ [a.val + 1])
      (s.spassS Ms (.letter a) B)) = M.r.read (M.R m ◁ passSym Dt.P (.letter a) B) :=
    M.eval_swl hM hm (by rw [M.r.ol_tensor, hW, hB]) (by rw [M.r.ol_tensor, hW, hB]) (by simp [Shape.rl]) L4
  have R5 := M.eval_sAI hM hm hB hW (by simp [Shape.rl])
  have R6 : SM.eval y (s.swr Ms (s.rl (some m) ++ s.sl B) (s.rl (some m')) [a.val + 1] (Ms k)) =
      M.r.read (f ▷ M.D a) :=
    M.eval_swr hM (by rw [M.r.ol_tensor, hm, hB]) hm' hW (by simp [Shape.rl]) (by simp) hb
  unfold Shape.slideAt
  refine M.eq_iff_holds (X := M.D a ⊗ (M.R m ⊗ real M.D B)) (Y := M.R m' ⊗ M.D a)
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB]) (by rw [M.r.ol_tensor, hW, hm']) LHS ?_
  refine M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB]) (by rw [M.r.ol_tensor, hW, hm']) R1 ?_
  refine M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB]) (by rw [M.r.ol_tensor, hW, hm']) R2 ?_
  refine M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB]) (by rw [M.r.ol_tensor, hW, hm']) R3 ?_
  refine M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB]) (by rw [M.r.ol_tensor, hW, hm']) R4 ?_
  exact M.eval_scomp (by rw [M.r.ol_tensor, M.r.ol_tensor, hW, hm, hB])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hm, hB, hW]) (by rw [M.r.ol_tensor, hW, hm']) R5 R6

variable {Dt : M.WData}

/-- **The slides through the listed maps are formulas.** -/
theorem slides_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hD : Dt.Matches) :
    SlideTests Dt.P Dt.bs ↔ ∀ φ ∈ s.slideF Ms, φ.Holds y := by
  have key : ∀ (a : s.Sym) {m m' : s.Rem} (x : Dt.bs.idx (some m) (some m')) (eb : ℕ × ℕ × List ℕ × ℕ)
      (hi : eb.1 = s.ocode (some m)) (hj : eb.2.1 = s.ocode (some m'))
      (hbw : Dt.bs.word x = s.canonS eb.2.2.1) (hbr : M.r.read (Dt.bs.map x) = s.mat A eb.2.2.2),
      SlideFor Dt.P (.letter a) (Dt.bs.map x) ↔ (s.slideOne Ms a eb).Holds y := by
    intro a m m' x eb hi hj hbw hbr
    have e₁ : eb.1 - 1 = m.val := by rw [hi]; simp [Shape.ocode]
    have e₂ : eb.2.1 - 1 = m'.val := by rw [hj]; simp [Shape.ocode]
    have e : s.slideOne Ms a eb =
        s.slideAt Ms a (s.rl (some m)) (s.rl (some m')) m.val m'.val (Dt.bs.word x) eb.2.2.2 := by
      rw [Shape.slideOne, e₁, e₂, hi, hj, s.odec_ocode, s.odec_ocode, hbw]
    rw [e]
    exact M.slideAt_iff hM hD a (Dt.bs.map x) (by rw [hM, hbr])
  simp only [SlideTests, Shape.slideF, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro h φ ⟨a, eb, hb, hφ⟩
    split_ifs at hφ with hc
    · simp only [List.mem_singleton] at hφ
      subst hφ
      have hb' := (bok_iff _).1 hc.1
      have hi : eb.1 = s.ocode (some ⟨eb.1 - 1, by omega⟩) := by simp only [Shape.ocode]; omega
      have hj : eb.2.1 = s.ocode (some ⟨eb.2.1 - 1, by omega⟩) := by simp only [Shape.ocode]; omega
      obtain ⟨x, hbw, hbr⟩ := hD.bs_from eb hb _ _ hi hj
      exact (key a x eb hi hj hbw hbr).1 (h a x)
    · simp at hφ
  · intro h a m m' x
    obtain ⟨eb, hb, h1, h2, hbw, hbr⟩ := hD.bs_to x
    refine (key a x eb h1 h2 hbw hbr).2 (h _ ⟨a, eb, hb, ?_⟩)
    rw [ite_of ⟨bok_of h1 h2, by rw [h1]; simp [Shape.ocode], by rw [h2]; simp [Shape.ocode]⟩]
    exact List.mem_singleton_self _

/-- The membership condition for the passed map of a listed generator holds exactly when its
    formula holds. -/
theorem passOne_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches)
    (l : s.Rem) (g : List ℕ × List ℕ × ℕ)
    (f : real M.D (s.canonS g.1) ⟶ real M.D (s.canonS g.2.1)) (hf : M.r.read f = s.mat A g.2.2) :
    M.LMem (some l) (s.canonS g.1) (some l) (s.canonS g.2.1) (qmap (d := M.d) Dt.P l f) ↔
      (s.lmemF Ms (some l) (s.canonS g.1) (some l) (s.canonS g.2.1)
        (s.sqmap Ms [s.gc (.inr l)] (s.sl (s.canonS g.1)) (s.sl (s.canonS g.2.1))
          (s.spl Ms (s.canonS g.1) (.inr l)) (s.spl Ms (s.canonS g.2.1) (.inr l)) (Ms g.2.2))).Holds y :=
  M.lmem_iff_holds hM hS (M.eval_sqmap hM hD l _ (by rw [hM, hf]))

/-- **The passage tests are formulas.** -/
theorem passages_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ (l : s.Rem) (U V : Word s.Sym), ∀ g ∈ Dt.gens U V,
      M.LMem (some l) U (some l) V (qmap (d := M.d) Dt.P l g)) ↔ ∀ φ ∈ s.passF Ms, φ.Holds y := by
  simp only [Shape.passF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro h φ ⟨l, g, hg, rfl⟩
    obtain ⟨f, hf⟩ := (hS.symGen g hg).2.2
    exact (M.passOne_iff hM hS hD l g f hf).1
      (h l _ _ f ((hD.gens _ _ _).2 ⟨g, hg, rfl, rfl, hf⟩))
  · intro h l U V f hf
    obtain ⟨g, hg, hU, hV, hfr⟩ := (hD.gens _ _ _).1 hf
    subst hU hV
    exact (M.passOne_iff hM hS hD l g f hfr).2 (h _ ⟨l, g, hg, rfl⟩)

/-- The slide condition for a listed category generator holds exactly when its formula holds. -/
theorem catSlideOne_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hD : Dt.Matches) (a : s.Sym)
    (g : List ℕ × List ℕ × ℕ)
    (f : real (gl M.R M.D) (s.canonG g.1) ⟶ real (gl M.R M.D) (s.canonG g.2.1))
    (hfr : M.r.read f = s.mat A g.2.2) :
    SlideWord Dt.P (.letter a) f ↔ (s.catSlideOne Ms a g).Holds y := by
  have hf : SM.eval y (Ms g.2.2) = M.r.read f := by rw [hM, hfr]
  have hW : M.r.ol (M.D a) = [a.val + 1] := M.ol_D a
  have hX := M.ol_greal (s.canonG g.1)
  have hY := M.ol_greal (s.canonG g.2.1)
  have P1 := M.eval_spass hM hD (.letter a) (s.canonG g.1)
  have P2 := M.eval_spass hM hD (.letter a) (s.canonG g.2.1)
  unfold Shape.catSlideOne
  refine M.eq_iff_holds (X := M.D a ⊗ real (gl M.R M.D) (s.canonG g.1))
    (Y := real (gl M.R M.D) (s.canonG g.2.1) ⊗ M.D a) (by rw [M.r.ol_tensor, hW, hX])
    (by rw [M.r.ol_tensor, hW, hY]) ?_ ?_
  · exact M.eval_scomp (by rw [M.r.ol_tensor, hW, hX]) (by rw [M.r.ol_tensor, hW, hY])
      (by rw [M.r.ol_tensor, hW, hY]) (M.eval_swl hM hW hX hY (by simp) hf) P2
  · exact M.eval_scomp (by rw [M.r.ol_tensor, hW, hX]) (by rw [M.r.ol_tensor, hW, hX])
      (by rw [M.r.ol_tensor, hW, hY]) P1 (M.eval_swr hM hX hY hW (s.gl_ne _) (by simp) hf)

/-- **The slides through the generators are formulas.** -/
theorem catSlides_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y, ∀ a, SlideWord Dt.P (.letter a) g) ↔
      ∀ φ ∈ s.catSlideF Ms, φ.Holds y := by
  simp only [Shape.catSlideF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro h φ ⟨g, hg, a, rfl⟩
    obtain ⟨f, hf⟩ := (hS.catGen g hg).2.2
    exact (M.catSlideOne_iff hM hD a g f hf).1 (h _ _ f ((hD.G _ _ _).2 ⟨g, hg, rfl, rfl, hf⟩) a)
  · intro h X Y f hf a
    obtain ⟨g, hg, hX, hY, hfr⟩ := (hD.G _ _ _).1 hf
    subst hX hY
    exact (M.catSlideOne_iff hM hD a g f hfr).2 (h _ ⟨g, hg, a, rfl⟩)

/-- The membership condition for a listed generator in the context of two related blocks holds
    exactly when its context formula holds. -/
theorem ctxOne_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (i : Option s.Rem)
    (g : List ℕ × List ℕ × ℕ)
    (f : real (gl M.R M.D) (s.canonG g.1) ⟶ real (gl M.R M.D) (s.canonG g.2.1))
    (hfr : M.r.read f = s.mat A g.2.2)
    (q : Block M.R M.D (normal M.R M.D i .empty ⊗ real (gl M.R M.D) (s.canonG g.1)))
    (q' : Block M.R M.D (normal M.R M.D i .empty ⊗ real (gl M.R M.D) (s.canonG g.2.1)))
    (p p' : Option s.Rem × Word s.Sym × SM) (hq : M.BRel y q p) (hq' : M.BRel y q' p') :
    M.LMem q.1 q.2.1 q'.1 q'.2.1 (M.d.adjoint q.2.2 ≫ normal M.R M.D i .empty ◁ f ≫ q'.2.2) ↔
      (s.ctxOne Ms i g p p').Holds y := by
  obtain ⟨k, V, φ⟩ := q
  obtain ⟨k', V', Φ⟩ := p
  obtain ⟨k₂, V₂, φ₂⟩ := q'
  obtain ⟨k₃, V₃, Φ₂⟩ := p'
  obtain ⟨e₁, e₂, e₃⟩ := hq
  obtain ⟨f₁, f₂, f₃⟩ := hq'
  dsimp only at e₁ e₂ e₃ f₁ f₂ f₃ ⊢
  subst e₁ e₂ f₁ f₂
  have hf : SM.eval y (Ms g.2.2) = M.r.read f := by rw [hM, hfr]
  have hN : M.r.ol (normal M.R M.D i .empty) = s.rl i ++ [0] := M.ol_normal i .empty
  have hX := M.ol_greal (s.canonG g.1)
  have hY := M.ol_greal (s.canonG g.2.1)
  refine M.lmem_iff_holds hM hS ?_
  refine M.eval_scomp (M.ol_normal _ _) (by rw [M.r.ol_tensor, hN, hX]) (M.ol_normal _ _)
    (M.eval_sadj (by rw [M.r.ol_tensor, hN, hX]) (M.ol_normal _ _) e₃) ?_
  exact M.eval_scomp (by rw [M.r.ol_tensor, hN, hX]) (by rw [M.r.ol_tensor, hN, hY]) (M.ol_normal _ _)
    (M.eval_swl hM hN hX hY (by simp [Shape.rl]) hf) f₃

/-- A code is a start code exactly when it is zero or the first code of a listed block. -/
theorem startB_iff (k : ℕ) : s.startB k = true ↔
    k = 0 ∨ ∃ c < s.nrem + 1, ∃ l < s.nrem, ∃ x ∈ s.eblk c l, x.1 = k := by
  simp [Shape.startB, List.all_eq_true]

/-- If two lists are related entrywise, every member of the first is related to some member of the
    second. -/
theorem exists_rel_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁, ∃ y ∈ l₂, R x y
  | _, _, .nil, _, hx => absurd hx List.not_mem_nil
  | _, _, .cons hxy h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hr⟩ := exists_rel_of_forall₂ h x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- **The reached remainders are the starts of the context tests**: a remainder is reached by the
decompositions of data read from the shape exactly when its code passes `Shape.startB`. -/
theorem reached_iff_startB (hD : Dt.Matches) (i : Option s.Rem) :
    Reached Dt.E i ↔ s.startB (s.ocode i) = true := by
  rw [startB_iff]
  constructor
  · rintro (rfl | ⟨j, l, x, hx, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨e, he, hxe, -⟩ := exists_rel_of_forall₂ (hD.blocks j l) x hx
      rw [hxe]
      unfold Shape.odec
      split_ifs with h0 h1
      · exact Or.inl rfl
      · refine Or.inr ⟨s.ocode j, Nat.lt_succ_of_le (s.ocode_le j), l.val, l.isLt, e, he, ?_⟩
        show e.1 = e.1 - 1 + 1
        omega
      · exact Or.inl rfl
  · rintro (h0 | ⟨c, hc, l, hl, e, he, hek⟩)
    · left
      cases i with
      | none => rfl
      | some l => simp [Shape.ocode] at h0
    · right
      have hc' : c ≤ s.nrem := Nat.lt_succ_iff.1 hc
      have hb := hD.blocks (s.odec c) ⟨l, hl⟩
      rw [s.ocode_odec hc'] at hb
      obtain ⟨x, hx, hxe, -⟩ := exists_rel_of_forall₂ hb.flip e he
      refine ⟨s.odec c, ⟨l, hl⟩, x, hx, ?_⟩
      rw [hxe, hek, s.odec_ocode]

/-- A statement for all reached remainder positions is the statement for all start codes below
    `nrem + 1`. -/
theorem forall_reached_iff {P : Option s.Rem → Prop} {Q : ℕ → Prop} {T : Option s.Rem → Prop}
    (hr : ∀ i, T i ↔ s.startB (s.ocode i) = true) (h : ∀ i, P i ↔ Q (s.ocode i)) :
    (∀ i, T i → P i) ↔ ∀ k ∈ List.range (s.nrem + 1), s.startB k = true → Q k := by
  constructor
  · intro hP k hk hs
    have hk' : k ≤ s.nrem := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
    rw [← s.ocode_odec hk'] at hs ⊢
    exact (h _).1 (hP _ ((hr _).2 hs))
  · intro hQ i hi
    exact (h i).2 (hQ _ (List.mem_range.2 (Nat.lt_succ_of_le (s.ocode_le i))) ((hr i).1 hi))

/-- **The context tests are formulas.** -/
theorem contexts_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y, ∀ (i : Option s.Rem), Reached Dt.E i →
      ∀ q₀ ∈ enc Dt.P Dt.E X i .empty, ∀ q₀' ∈ enc Dt.P Dt.E Y i .empty,
        M.LMem q₀.1 q₀.2.1 q₀'.1 q₀'.2.1 (M.d.adjoint q₀.2.2 ≫ normal M.R M.D i .empty ◁ g ≫ q₀'.2.2)) ↔
      ∀ φ ∈ s.ctxF Ms, φ.Holds y := by
  have key : ∀ g ∈ s.catGens, ∀ (f : real (gl M.R M.D) (s.canonG g.1) ⟶ real (gl M.R M.D) (s.canonG g.2.1)),
      M.r.read f = s.mat A g.2.2 → ((∀ (i : Option s.Rem), Reached Dt.E i →
      ∀ q₀ ∈ enc Dt.P Dt.E (s.canonG g.1) i .empty, ∀ q₀' ∈ enc Dt.P Dt.E (s.canonG g.2.1) i .empty,
        M.LMem q₀.1 q₀.2.1 q₀'.1 q₀'.2.1 (M.d.adjoint q₀.2.2 ≫ normal M.R M.D i .empty ◁ f ≫ q₀'.2.2)) ↔
      ∀ k ∈ List.range (s.nrem + 1), s.startB k = true → ∀ p ∈ s.senc Ms (s.canonG g.1) (s.odec k) .empty,
        ∀ p' ∈ s.senc Ms (s.canonG g.2.1) (s.odec k) .empty, (s.ctxOne Ms (s.odec k) g p p').Holds y) := by
    intro g _ f hfr
    refine forall_reached_iff (Q := fun k => ∀ p ∈ s.senc Ms (s.canonG g.1) (s.odec k) .empty,
        ∀ p' ∈ s.senc Ms (s.canonG g.2.1) (s.odec k) .empty, (s.ctxOne Ms (s.odec k) g p p').Holds y)
      (M.reached_iff_startB hD) fun i => ?_
    rw [s.odec_ocode]
    refine forall₂_forall_iff (M.eval_senc hM hD _ i .empty) fun q p hqp => ?_
    exact forall₂_forall_iff (M.eval_senc hM hD _ i .empty) fun q' p' hqp' =>
      M.ctxOne_iff hM hS i g f hfr q q' p p' hqp hqp'
  constructor
  · intro h φ hφ
    simp only [Shape.ctxF, List.mem_flatMap] at hφ
    obtain ⟨g, hg, k, hk, hφ⟩ := hφ
    cases hst : s.startB k
    · rw [hst] at hφ; simp at hφ
    · rw [hst] at hφ
      simp only [Bool.cond_true, List.mem_flatMap, List.mem_map] at hφ
      obtain ⟨p, hp, p', hp', rfl⟩ := hφ
      obtain ⟨f, hf⟩ := (hS.catGen g hg).2.2
      exact (key g hg f hf).1 (h _ _ f ((hD.G _ _ _).2 ⟨g, hg, rfl, rfl, hf⟩)) k hk hst p hp p' hp'
  · intro h X Y f hf
    obtain ⟨g, hg, hX, hY, hfr⟩ := (hD.G _ _ _).1 hf
    subst hX hY
    refine (key g hg f hfr).2 fun k hk hst p hp p' hp' => h _ ?_
    simp only [Shape.ctxF, List.mem_flatMap]
    refine ⟨g, hg, k, hk, ?_⟩
    rw [hst]
    simp only [Bool.cond_true, List.mem_flatMap, List.mem_map]
    exact ⟨p, hp, p', hp', rfl⟩

end Model

end SymPlGH.Decision.Compile.Bal
