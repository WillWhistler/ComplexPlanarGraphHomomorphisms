module

public import SymPlGH.Decision.Compile.Bal.Action
public import SymPlGH.Decision.Compile.Bal.ProgList
public import SymPlGH.Decision.Compile.Bal.ProgFam1

/-!
# The checks of the symmetry

Lemma 43.1: the symmetric letters are `D, D̄` with two conjugate cups `1 → D D̄, D̄ D`, their adjoint caps,
and unitary swaps on ordered letter pairs; the checks are both snakes, involutivity, the three-letter braid
equations, that the swap carries one cup to the other, and the sliding of each letter through each tensor, cup
and cap by the swaps. With no symmetric letters there is nothing to check.

A shape with two symmetric letters lists the cups as its first two symmetric generators,
`s : 1 → D D̄` and `r : 1 → D̄ D` (`D` the letter `0`, `D̄` the letter `1`); the caps are their
adjoints and the swaps are the swap generators `Shape.swapGens`. The checks are identities between
diagram expressions (`Shape.symPairs`, as token lists):

* both snakes, `(λ⁻¹)(s ▷ D)(α)(D ◁ r*)(ρ) = 1_D` and `(λ⁻¹)(r ▷ D̄)(α)(D̄ ◁ s*)(ρ) = 1_D̄`;
* the swap carries `s` to `r`: `s ≫ c_{D,D̄} = r`;
* for all letters `a, b`: `c_{a,b}* = c_{b,a}` and `c_{a,b} ≫ c_{b,a} = 1`;
* for every symmetric generator `g : X → Y` (cups and swaps included, so this contains the braid
  equations) and every letter `a`: `(a ◁ g) ≫ p_{a,Y} = p_{a,X} ≫ (g ▷ a)`, where the passage
  `p_{a,Y}` of `a` through `Y` is cabled from the swaps along the bracketing of `Y` (`passTok`).

Slides through the adjoints of generators follow from these by unitarity. Each identity is one
formula on the symbolic values of the two sides (`Shape.symOne`); `Shape.SymChecks A` says that
these formulas hold at every symbolic reading of the flat matrices `A`, and the formulas at one
reading are equivalent to it (`Shape.symF_iff`), since the symbolic value of a diagram evaluates
to a function of the values of the matrices only (`Shape.oevS_stv_congr`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile SymPlGH.Decision.Spaces

/-! ### Diagram tokens -/

namespace Tok

/-- Word tokens as diagram tokens. -/
def w (u : List ℕ) : List ℕ := u.map (2 * ·)
/-- The identity of a word. -/
def idt (u : List ℕ) : List ℕ := w u ++ [1]
/-- The composite `f ≫ g`. -/
def comp (f g : List ℕ) : List ℕ := f ++ g ++ [3]
/-- The tensor product. -/
def tens (f g : List ℕ) : List ℕ := f ++ g ++ [5]
/-- The adjoint. -/
def adj (f : List ℕ) : List ℕ := f ++ [7]
/-- The associator `(U V) W → U (V W)`. -/
def assoc (u v x : List ℕ) : List ℕ := w u ++ w v ++ w x ++ [9]
/-- The inverse associator. -/
def assocI (u v x : List ℕ) : List ℕ := w u ++ w v ++ w x ++ [11]
/-- The inverse left unitor `U → 1 U`. -/
def luI (u : List ℕ) : List ℕ := w u ++ [15]
/-- The right unitor `U 1 → U`. -/
def ru (u : List ℕ) : List ℕ := w u ++ [17]
/-- The symmetric generator `k`. -/
def gen (k : ℕ) : List ℕ := [2 * (k + 10) + 1]

end Tok

/-! ### Passages of a letter through a word -/

/-- The passage of the letter `a` through the empty word: `ρ ≫ λ⁻¹`. -/
def pE (a : ℕ) : List ℕ := Tok.comp (Tok.ru [a + 2]) (Tok.luI [a + 2])

/-- The passage through a letter: the swap `c_{a,c}` (index `g0 + 2a + c` among the symmetric
generators), or the passage through the empty word for a letter number that is not symmetric. -/
def pL (p : ℕ × ℕ) (c : ℕ) : List ℕ × List ℕ :=
  ([c + 2], if c < 2 then Tok.gen (p.2 + 2 * p.1 + c) else pE p.1)

/-- The passage through a product, cabled from the passages through the factors. -/
def pN (p : ℕ × ℕ) (x y : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (x.1 ++ y.1 ++ [1],
    Tok.comp (Tok.assocI [p.1 + 2] x.1 y.1) (Tok.comp (Tok.tens x.2 (Tok.idt y.1))
      (Tok.comp (Tok.assoc x.1 [p.1 + 2] y.1) (Tok.comp (Tok.tens (Tok.idt x.1) y.2)
        (Tok.assocI x.1 y.1 [p.1 + 2])))))

/-- **The passage `p_{a,Y}`** of the letter `a` through the word with tokens `u`, the swaps
starting at the index `g0`. -/
def passTok (a g0 : ℕ) (u : List ℕ) : List ℕ :=
  (Prog.wcata (([0] : List ℕ), pE a) (pL (a, g0)) (pN (a, g0)) (decW u)).2

/-! ### The identities -/

/-- The index of the swap `c_{a,b}`. -/
def swI (g0 a b : ℕ) : ℕ := g0 + 2 * a + b

/-- The first snake, `(λ⁻¹)(s ▷ D)(α)(D ◁ r*)(ρ) = 1_D`. -/
def snake1 : List ℕ × List ℕ :=
  (Tok.comp (Tok.luI [2]) (Tok.comp (Tok.tens (Tok.gen 0) (Tok.idt [2])) (Tok.comp (Tok.assoc [2] [3] [2])
    (Tok.comp (Tok.tens (Tok.idt [2]) (Tok.adj (Tok.gen 1))) (Tok.ru [2])))), Tok.idt [2])

/-- The second snake, `(λ⁻¹)(r ▷ D̄)(α)(D̄ ◁ s*)(ρ) = 1_D̄`. -/
def snake2 : List ℕ × List ℕ :=
  (Tok.comp (Tok.luI [3]) (Tok.comp (Tok.tens (Tok.gen 1) (Tok.idt [3])) (Tok.comp (Tok.assoc [3] [2] [3])
    (Tok.comp (Tok.tens (Tok.idt [3]) (Tok.adj (Tok.gen 0))) (Tok.ru [3])))), Tok.idt [3])

/-- The swap carries the cup `s` to the cup `r`. -/
def exchPair (g0 : ℕ) : List ℕ × List ℕ := (Tok.comp (Tok.gen 0) (Tok.gen (swI g0 0 1)), Tok.gen 1)

/-- The adjoint and the inverse of the swap `c_{a,b}` are `c_{b,a}`. -/
def swapPairs (g0 a b : ℕ) : List (List ℕ × List ℕ) :=
  [(Tok.adj (Tok.gen (swI g0 a b)), Tok.gen (swI g0 b a)),
   (Tok.comp (Tok.gen (swI g0 a b)) (Tok.gen (swI g0 b a)), Tok.idt [a + 2, b + 2, 1])]

/-- The snakes, the exchange of the cups and the swap identities. -/
def fixedPairs (g0 : ℕ) : List (List ℕ × List ℕ) :=
  [snake1, snake2, exchPair g0] ++
    (List.range 2).flatMap fun a => (List.range 2).flatMap fun b => swapPairs g0 a b

/-- The slide of the letter `a` through the generator `k` with words `g.1 → g.2.1`. -/
def slidePair (g0 k a : ℕ) (g : List ℕ × List ℕ × ℕ) : List ℕ × List ℕ :=
  (Tok.comp (Tok.tens (Tok.idt [a + 2]) (Tok.gen k)) (passTok a g0 g.2.1),
    Tok.comp (passTok a g0 g.1) (Tok.tens (Tok.gen k) (Tok.idt [a + 2])))

/-- All identities, for the swaps starting at `g0` and the symmetric generators `gens`. -/
def symPairsOf (g0 : ℕ) (gens : List (List ℕ × List ℕ × ℕ)) : List (List ℕ × List ℕ) :=
  fixedPairs g0 ++ (List.range gens.length).flatMap fun k =>
    (List.range 2).map fun a => slidePair g0 k a (gens.getD k ([], [], 0))

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- **The identities of the symmetry** of a shape. -/
def symPairs : List (List ℕ × List ℕ) := symPairsOf s.symGens.length s.allSym

/-- The formula comparing two typed symbolic values: both are present, between the same words,
and agree in the box. -/
def eqOne : Option (EW × EW × SM) → Option (EW × EW × SM) → RFormula
  | some (U, V, S), some (U', V', T) =>
      if U.1 = U'.1 ∧ V.1 = V'.1 then eqF (s.csz V.2) (s.csz U.2) S T else .ff
  | _, _ => .ff

/-- The formula of one identity: both sides are well typed between the same words and their
symbolic values agree in the box. -/
def symOne (q : List ℕ × List ℕ) : RFormula := s.eqOne (s.stvTok Ms q.1) (s.stvTok Ms q.2)

/-- **The formulas of the checks of the symmetry**: none without symmetric letters; with the two
letters `D, D̄` and the two cups listed first, one formula per identity; otherwise false. -/
def symF : List RFormula :=
  if s.nsym = 0 then [] else
    if s.nsym = 2 ∧ 2 ≤ s.symGens.length then s.symPairs.map (s.symOne Ms) else [.ff]

/-- **The checks of the symmetry** hold for the flat matrices `A`. -/
def SymChecks (A : ℕ → FM) : Prop :=
  ∀ (y : ℕ → ℝ) (Ms : ℕ → SM), (∀ k, SM.eval y (Ms k) = s.mat A k) → ∀ φ ∈ s.symF Ms, φ.Holds y

end Shape

/-! ### The symbolic values depend only on the values of the matrices -/

/-- Evaluated typed symbolic values. -/
def oevS {α : Type} (y : ℕ → ℝ) (o : Option (α × α × SM)) : Option (α × α × FM) :=
  o.map fun r => (r.1, r.2.1, SM.eval y r.2.2)

namespace Shape

variable {s : Shape} {y y' : ℕ → ℝ} {Ms Ms' : ℕ → SM}

/-- Evaluating an encoded optional symmetric term is the evaluation of the term with its words
    encoded. -/
theorem oevS_map_encE (y : ℕ → ℝ) (o : Option (Word s.Sym × Word s.Sym × SM)) :
    oevS y (o.map s.encE) = (oevS y o).map fun r =>
      ((encW (wN r.1), s.sl r.1), (encW (wN r.2.1), s.sl r.2.1), r.2.2) := by
  rcases o with _ | r <;> rfl

/-- The equality formula of two optional values depends only on their evaluations. -/
theorem eqOne_congr {o1 o2 o1' o2' : Option (EW × EW × SM)} (h1 : oevS y o1 = oevS y' o1')
    (h2 : oevS y o2 = oevS y' o2') : (s.eqOne o1 o2).Holds y ↔ (s.eqOne o1' o2').Holds y' := by
  rcases o1 with _ | ⟨U, V, S⟩ <;> rcases o1' with _ | ⟨U₁, V₁, S₁⟩ <;>
    simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at h1
  · rcases o2 with _ | ⟨U', V', T⟩ <;> rcases o2' with _ | ⟨U'', V'', T'⟩ <;> exact Iff.rfl
  · obtain ⟨rfl, rfl, hS⟩ := h1
    rcases o2 with _ | ⟨U', V', T⟩ <;> rcases o2' with _ | ⟨U'', V'', T'⟩ <;>
      simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at h2
    · exact Iff.rfl
    · obtain ⟨rfl, rfl, hT⟩ := h2
      simp only [eqOne]
      split_ifs
      · rw [holds_eqF, holds_eqF, hS, hT]
      · exact Iff.rfl

section Congr

variable (hM : ∀ k, SM.eval y (Ms k) = SM.eval y' (Ms' k))
include hM

/-- The symbolic left action evaluates the same under assignments that agree on the stored
    matrices. -/
theorem eval_sL1_congr (c i : ℕ) : SM.eval y (s.sL1 Ms c i) = SM.eval y' (s.sL1 Ms' c i) := by
  simp only [sL1, eval_boxS, hM]

/-- The symbolic right action evaluates the same under assignments that agree on the stored
    matrices. -/
theorem eval_sR1_congr (c i : ℕ) : SM.eval y (s.sR1 Ms c i) = SM.eval y' (s.sR1 Ms' c i) := by
  simp only [sR1, eval_boxS, hM]

/-- The symbolic left action on lists evaluates the same under such assignments. -/
theorem eval_sLl_congr (i : ℕ) : ∀ l : List ℕ, SM.eval y (s.sLl Ms l i) = SM.eval y' (s.sLl Ms' l i)
  | [] => by simp only [sLl, eval_nil]
  | [c] => eval_sL1_congr hM c i
  | c :: d :: l => by simp only [sLl, eval_kronS, eval_idS, eval_sL1_congr hM c i]

/-- The symbolic right action on lists evaluates the same under such assignments. -/
theorem eval_sRl_congr (i : ℕ) : ∀ l : List ℕ, SM.eval y (s.sRl Ms l i) = SM.eval y' (s.sRl Ms' l i)
  | [] => by simp only [sRl, eval_nil]
  | [c] => eval_sR1_congr hM c i
  | c :: d :: l => by simp only [sRl, eval_kronS, eval_idS, eval_sRl_congr i (d :: l)]

/-- The symbolic projection evaluates the same under such assignments. -/
theorem eval_sP_congr : ∀ l : List ℕ, SM.eval y (s.sP Ms l) = SM.eval y' (s.sP Ms' l)
  | [] => by simp only [sP, eval_idS]
  | [c] => by simp only [sP, eval_idS]
  | c :: d :: l => by
    simp only [sP, eval_sumS, List.map_map, Function.comp_def, eval_kronS, eval_mulS, eval_idS,
      eval_sR1_congr hM, eval_sLl_congr hM, eval_sP_congr (d :: l)]

/-- The symbolic left action map evaluates the same under such assignments. -/
theorem eval_sAL_congr (l : List ℕ) : SM.eval y (s.sAL Ms l) = SM.eval y' (s.sAL Ms' l) := by
  have h : ∀ i, SM.eval y (mulS (s.csz l) (s.csz l) (s.csz l) (s.sLl Ms l i) (s.sP Ms l)) =
      SM.eval y' (mulS (s.csz l) (s.csz l) (s.csz l) (s.sLl Ms' l i) (s.sP Ms' l)) := fun i => by
    simp only [eval_mulS, eval_sLl_congr hM, eval_sP_congr hM]
  simp only [sAL, eval_tab]
  funext m j
  exact congrArg (fbox _ _ · m j) (funext fun m => funext fun j => congrFun (congrFun (h _) m) _)

/-- The symbolic right action map evaluates the same under such assignments. -/
theorem eval_sAR_congr (l : List ℕ) : SM.eval y (s.sAR Ms l) = SM.eval y' (s.sAR Ms' l) := by
  have h : ∀ i, SM.eval y (mulS (s.csz l) (s.csz l) (s.csz l) (s.sRl Ms l i) (s.sP Ms l)) =
      SM.eval y' (mulS (s.csz l) (s.csz l) (s.csz l) (s.sRl Ms' l i) (s.sP Ms' l)) := fun i => by
    simp only [eval_mulS, eval_sRl_congr hM, eval_sP_congr hM]
  simp only [sAR, eval_tab]
  funext m j
  exact congrArg (fbox _ _ · m j) (funext fun m => funext fun j => congrFun (congrFun (h _) m) _)

/-- The symbolic tensor product evaluates the same under such assignments when its factors do. -/
theorem eval_stens_congr (lX lY lX' lY' : List ℕ) {F F' G G' : SM} (hF : SM.eval y F = SM.eval y' F')
    (hG : SM.eval y G = SM.eval y' G') :
    SM.eval y (s.stens Ms lX lY lX' lY' F G) = SM.eval y' (s.stens Ms' lX lY lX' lY' F' G') := by
  simp only [stens, eval_mulS, eval_kronS, eval_sP_congr hM, hF, hG]

/-- The symbolic left unitor evaluates the same under such assignments. -/
theorem eval_slu_congr (l : List ℕ) : SM.eval y (s.slu Ms l) = SM.eval y' (s.slu Ms' l) := by
  simp only [slu, eval_mulS, eval_sAL_congr hM, eval_sP_congr hM]

/-- The symbolic right unitor evaluates the same under such assignments. -/
theorem eval_sru_congr (l : List ℕ) : SM.eval y (s.sru Ms l) = SM.eval y' (s.sru Ms' l) := by
  simp only [sru, eval_mulS, eval_sAR_congr hM, eval_sP_congr hM]

/-- **The evaluated symbolic value of a diagram depends only on the values of the matrices.** -/
theorem oevS_stv_congr : ∀ t : UTm, oevS y (s.stv Ms t) = oevS y' (s.stv Ms' t)
  | .id W => by simp [stv, oevS, eval_sP_congr hM]
  | .comp f g => by
    have hf := oevS_stv_congr f
    have hg := oevS_stv_congr g
    simp only [stv]
    rcases e1 : s.stv Ms f with _ | ⟨U, V, F⟩ <;> rcases e2 : s.stv Ms' f with _ | ⟨U₂, V₂, F₂⟩ <;>
      rw [e1, e2] at hf <;> simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hf
    · rcases s.stv Ms g with _ | ⟨V', W, G⟩ <;> rcases s.stv Ms' g with _ | ⟨V'', W', G'⟩ <;> rfl
    · obtain ⟨rfl, rfl, hF⟩ := hf
      rcases e3 : s.stv Ms g with _ | ⟨V', W, G⟩ <;> rcases e4 : s.stv Ms' g with _ | ⟨V'', W', G'⟩ <;>
        rw [e3, e4] at hg <;> simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨rfl, rfl, hG⟩ := hg
        simp only [oevS]
        split_ifs
        · simp [scomp, eval_mulS, hF, hG]
        · rfl
  | .tensor f g => by
    have hf := oevS_stv_congr f
    have hg := oevS_stv_congr g
    simp only [stv]
    rcases e1 : s.stv Ms f with _ | ⟨U, V, F⟩ <;> rcases e2 : s.stv Ms' f with _ | ⟨U₂, V₂, F₂⟩ <;>
      rw [e1, e2] at hf <;> simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hf
    · rcases s.stv Ms g with _ | ⟨V', W, G⟩ <;> rcases s.stv Ms' g with _ | ⟨V'', W', G'⟩ <;> rfl
    · obtain ⟨rfl, rfl, hF⟩ := hf
      rcases e3 : s.stv Ms g with _ | ⟨V', W, G⟩ <;> rcases e4 : s.stv Ms' g with _ | ⟨V'', W', G'⟩ <;>
        rw [e3, e4] at hg <;> simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨rfl, rfl, hG⟩ := hg
        simp [oevS, eval_stens_congr hM _ _ _ _ hF hG]
  | .adj f => by
    have hf := oevS_stv_congr f
    simp only [stv]
    rcases e1 : s.stv Ms f with _ | ⟨U, V, F⟩ <;> rcases e2 : s.stv Ms' f with _ | ⟨U₂, V₂, F₂⟩ <;>
      rw [e1, e2] at hf <;> simp only [oevS, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hf
    · rfl
    · obtain ⟨rfl, rfl, hF⟩ := hf
      simp [oevS, sadj, eval_adjS, hF]
  | .assoc U V W => by simp [stv, oevS, sA, eval_sP_congr hM]
  | .assocI U V W => by simp [stv, oevS, sAI, sA, sadj, eval_adjS, eval_sP_congr hM]
  | .lu U => by simp [stv, oevS, eval_slu_congr hM]
  | .luI U => by simp [stv, oevS, sluI, sadj, eval_adjS, eval_slu_congr hM]
  | .ru U => by simp [stv, oevS, eval_sru_congr hM]
  | .ruI U => by simp [stv, oevS, sruI, sadj, eval_adjS, eval_sru_congr hM]
  | .gen k => by
    simp only [stv]
    split_ifs <;> simp [oevS, hM]

/-- Encoding optional values keeps their evaluations equal. -/
theorem oevS_map_encE_congr {o o' : Option (Word s.Sym × Word s.Sym × SM)} (h : oevS y o = oevS y' o') :
    oevS y (o.map s.encE) = oevS y' (o'.map s.encE) := by
  rw [oevS_map_encE, oevS_map_encE, h]

/-- The symbolic value of a token list evaluates the same under such assignments. -/
theorem oevS_stvTok_congr (t : List ℕ) : oevS y (s.stvTok Ms t) = oevS y' (s.stvTok Ms' t) := by
  rw [stvTok_eq, stvTok_eq]
  generalize decT t = o
  rcases o with _ | u
  · rw [Option.bind_none, Option.bind_none]; rfl
  · rw [Option.bind_some, Option.bind_some]
    exact oevS_map_encE_congr hM (oevS_stv_congr (s := s) hM u)

/-- The symmetry formula of a pair holds under one such assignment exactly when under the other. -/
theorem symOne_congr (q : List ℕ × List ℕ) : (s.symOne Ms q).Holds y ↔ (s.symOne Ms' q).Holds y' := by
  unfold symOne
  have k1 := oevS_stvTok_congr (s := s) hM q.1
  have k2 := oevS_stvTok_congr (s := s) hM q.2
  revert k1 k2
  generalize s.stvTok Ms q.1 = o1
  generalize s.stvTok Ms' q.1 = o1'
  generalize s.stvTok Ms q.2 = o2
  generalize s.stvTok Ms' q.2 = o2'
  intro k1 k2
  exact eqOne_congr k1 k2

end Congr

/-- **The formulas of the symmetry at one reading are the checks.** -/
theorem symF_iff {A : ℕ → FM} (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) :
    (∀ φ ∈ s.symF Ms, φ.Holds y) ↔ s.SymChecks A := by
  constructor
  · intro h y' Ms' hM' φ hφ
    unfold symF at hφ h
    split_ifs at hφ h with h0 h2
    · simp at hφ
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
      exact (symOne_congr (fun k => (hM k).trans (hM' k).symm) q).1 (h _ (List.mem_map.2 ⟨q, hq, rfl⟩))
    · exact (h _ (List.mem_singleton.2 rfl)).elim
  · intro h
    exact h y Ms hM

end Shape

end SymPlGH.Decision.Compile.Bal

/-! ### Computability -/

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

/-- The function `Tok.w` is primitive recursive. -/
theorem tokW_primrec : Primrec Tok.w :=
  (Primrec.list_map Primrec.id (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq
    fun _ => rfl

/-- The function `Tok.comp` is primitive recursive. -/
theorem tokComp_primrec : Primrec₂ Tok.comp :=
  (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [3])).to₂.of_eq
    fun _ _ => rfl

/-- The function `Tok.tens` is primitive recursive. -/
theorem tokTens_primrec : Primrec₂ Tok.tens :=
  (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [5])).to₂.of_eq
    fun _ _ => rfl

/-- The function `Tok.idt` is primitive recursive. -/
theorem tokIdt_primrec : Primrec Tok.idt :=
  (Primrec.list_append.comp tokW_primrec (Primrec.const [1])).of_eq fun _ => rfl

/-- The function `Tok.gen` is primitive recursive. -/
theorem tokGen_primrec : Primrec Tok.gen :=
  (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 10)))) (Primrec.const [])).of_eq fun _ => rfl

/-- `Tok.w` is primitive recursive as a function of the tuple of its arguments. -/
theorem tokAssoc_primrec (z : ℕ) : Primrec fun x : List ℕ × List ℕ × List ℕ =>
    Tok.w x.1 ++ Tok.w x.2.1 ++ Tok.w x.2.2 ++ [z] :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (tokW_primrec.comp Primrec.fst) (tokW_primrec.comp (Primrec.fst.comp Primrec.snd)))
    (tokW_primrec.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const [z])

/-- The map `a ↦ [a + 2]` is primitive recursive. -/
theorem letter_primrec : Primrec fun a : ℕ => [a + 2] :=
  Primrec.list_cons.comp (Primrec.succ.comp Primrec.succ) (Primrec.const [])

/-- The function `pE` is primitive recursive. -/
theorem pE_primrec : Primrec pE :=
  (tokComp_primrec.comp
    ((Primrec.list_append.comp (tokW_primrec.comp letter_primrec) (Primrec.const [17])))
    ((Primrec.list_append.comp (tokW_primrec.comp letter_primrec) (Primrec.const [15])))).of_eq
    fun _ => rfl

/-- `pL` is primitive recursive as a function of the tuple of its arguments. -/
theorem pL_primrec : Primrec fun x : (ℕ × ℕ) × ℕ => pL x.1 x.2 := by
  refine (Primrec.pair (letter_primrec.comp Primrec.snd)
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2))
      (tokGen_primrec.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))) Primrec.snd))
      (pE_primrec.comp (Primrec.fst.comp Primrec.fst)))).of_eq fun _ => rfl

/-- `pN` is primitive recursive as a function of the tuple of its arguments. -/
theorem pN_primrec : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
    pN x.1 x.2.1 x.2.2 := by
  have a2 : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) => [x.1.1 + 2] :=
    letter_primrec.comp (Primrec.fst.comp Primrec.fst)
  have x1 : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have x2 : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) => x.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have y1 : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have y2 : Primrec fun x : (ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)) => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have aI := tokAssoc_primrec 11
  have aH := tokAssoc_primrec 9
  refine (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp x1 y1) (Primrec.const [1]))
    (tokComp_primrec.comp (aI.comp (Primrec.pair a2 (Primrec.pair x1 y1)))
      (tokComp_primrec.comp (tokTens_primrec.comp x2 (tokIdt_primrec.comp y1))
        (tokComp_primrec.comp (aH.comp (Primrec.pair x1 (Primrec.pair a2 y1)))
          (tokComp_primrec.comp (tokTens_primrec.comp (tokIdt_primrec.comp x1) y2)
            (aI.comp (Primrec.pair x1 (Primrec.pair y1 a2)))))))).of_eq fun _ => rfl

/-- **The passages are computable.** -/
theorem passTok_computable : Computable fun x : (ℕ × ℕ) × List ℕ => passTok x.1.1 x.1.2 x.2 := by
  have h := acata_computable (P := .prod .nat .nat) (B := .prod (.list .nat) (.list .nat))
    (fun p => (([0] : List ℕ), pE p.1))
    (Primrec.pair (Primrec.const [0]) (pE_primrec.comp Primrec.fst)).to_comp
    (fun x => pL x.1 x.2) pL_primrec.to_comp
    (fun x => pN x.1 x.2.1 x.2.2) pN_primrec.to_comp
  exact (Computable.snd.comp h).of_eq fun _ => rfl

/-- `swapPairs` is primitive recursive as a function of the tuple of its arguments. -/
theorem swapPairs_primrec : Primrec fun x : ℕ × ℕ × ℕ => swapPairs x.1 x.2.1 x.2.2 := by
  have sw : ∀ (f g : ℕ × ℕ × ℕ → ℕ), Primrec f → Primrec g →
      Primrec fun x : ℕ × ℕ × ℕ => Tok.gen (swI x.1 (f x) (g x)) := fun f g hf hg =>
    tokGen_primrec.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) hf)) hg)
  have ha : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.list_cons.comp (Primrec.pair
      (Primrec.list_append.comp (sw _ _ ha hb) (Primrec.const [7])) (sw _ _ hb ha))
    (Primrec.list_cons.comp (Primrec.pair (tokComp_primrec.comp (sw _ _ ha hb) (sw _ _ hb ha))
      (tokIdt_primrec.comp (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.succ.comp ha))
        (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.succ.comp hb)) (Primrec.const [1])))))
      (Primrec.const []))

/-- The function `fixedPairs` is primitive recursive. -/
theorem fixedPairs_primrec : Primrec fixedPairs := by
  have mid : Primrec fun x : ℕ × ℕ => (List.range 2).flatMap fun b => swapPairs x.1 x.2 b :=
    Primrec.list_flatMap (Primrec.const _)
      ((swapPairs_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)
  have outer : Primrec fun g0 : ℕ => (List.range 2).flatMap fun a =>
      (List.range 2).flatMap fun b => swapPairs g0 a b :=
    Primrec.list_flatMap (Primrec.const _) mid.to₂
  have ex : Primrec exchPair :=
    Primrec.pair (tokComp_primrec.comp (Primrec.const (Tok.gen 0))
      (tokGen_primrec.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 0))
        (Primrec.const 1)))) (Primrec.const (Tok.gen 1))
  exact Primrec.list_append.comp (Primrec.list_cons.comp (Primrec.const snake1)
    (Primrec.list_cons.comp (Primrec.const snake2) (Primrec.list_cons.comp ex (Primrec.const []))))
    outer

/-- The slide arguments: swap index, generator index, letter, generator. -/
abbrev SArg := ℕ × ℕ × ℕ × (List ℕ × List ℕ × ℕ)

/-- `passTok` is computable in its arguments. -/
theorem passArg_computable (f : SArg → List ℕ) (hf : Computable f) :
    Computable fun x : SArg => passTok x.2.2.1 x.1 (f x) := by
  have hp : Computable fun x : SArg => ((x.2.2.1, x.1), f x) :=
    Computable.pair (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
      Computable.fst) hf
  have h := Computable.comp (f := fun y : (ℕ × ℕ) × List ℕ => passTok y.1.1 y.1.2 y.2)
    (g := fun x : SArg => ((x.2.2.1, x.1), f x)) passTok_computable hp
  exact h

/-- `Tok.idt` is computable as a function of the tuple of its arguments. -/
theorem idA_computable : Computable fun x : SArg => Tok.idt [x.2.2.1 + 2] :=
  (tokIdt_primrec.comp letter_primrec).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))

/-- `Tok.gen` is computable as a function of the tuple of its arguments. -/
theorem genK_computable : Computable fun x : SArg => Tok.gen x.2.1 :=
  tokGen_primrec.to_comp.comp (Computable.fst.comp Computable.snd)

/-- `Tok.comp` is computable as a function of the tuple of its arguments. -/
theorem slideL_computable : Computable fun x : SArg =>
    Tok.comp (Tok.tens (Tok.idt [x.2.2.1 + 2]) (Tok.gen x.2.1)) (passTok x.2.2.1 x.1 x.2.2.2.2.1) :=
  tokComp_primrec.to_comp.comp (tokTens_primrec.to_comp.comp idA_computable genK_computable)
    (passArg_computable (fun x => x.2.2.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))

/-- `Tok.comp` is computable as a function of the tuple of its arguments. -/
theorem slideR_computable : Computable fun x : SArg =>
    Tok.comp (passTok x.2.2.1 x.1 x.2.2.2.1) (Tok.tens (Tok.gen x.2.1) (Tok.idt [x.2.2.1 + 2])) :=
  tokComp_primrec.to_comp.comp
    (passArg_computable (fun x => x.2.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (tokTens_primrec.to_comp.comp genK_computable idA_computable)

/-- `slidePair` is computable as a function of the tuple of its arguments. -/
theorem slidePair_computable : Computable fun x : SArg => slidePair x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  Computable.pair slideL_computable slideR_computable

/-- The language type of pairs of number lists. -/
abbrev pairT : Ty := .prod (.list .nat) (.list .nat)

/-- `symPairsOf` as a program. -/
def symPairsP : Expr [.prod .nat (.list genT)] (.list pairT) :=
  append (.prim (σ := .nat) (τ := .list pairT) fixedPairs fixedPairs_primrec (fst v0))
    (flatMap (range (length (snd v0))) (map (range (.const 2))
      (.comp (σ := .prod .nat (.prod .nat (.prod .nat genT))) (τ := pairT)
        (fun x => slidePair x.1 x.2.1 x.2.2.1 x.2.2.2) slidePair_computable
        (.pair (fst v2) (.pair v1 (.pair v0 (getD (snd v2) v1 ([], [], 0))))))))

/-- The program `symPairsP` evaluates to `symPairsOf x.1 x.2`. -/
theorem eval_symPairsP (x : (Ty.prod .nat (.list genT)).denote) :
    symPairsP.eval (x, ()) = symPairsOf x.1 x.2 := by
  simp only [symPairsP, symPairsOf, eval_append, eval_flatMap, eval_map, eval_range, eval_length,
    eval_snd, eval_v0, eval_const]
  rfl

/-- The pairs of the symmetry checks are computable. -/
theorem symPairsOf_computable : TComputable (.prod .nat (.list genT)) (.list pairT)
    fun x => symPairsOf x.1 x.2 :=
  tcomp_of symPairsP rfl _ eval_symPairsP

/-- The code of the formula of one identity. -/
def symOneP : Expr [.prod shapeT pairT] (.list tokenT) :=
  .optCase (stvTokE (fst v0) (fst (snd v0))) (.const RFormula.ff.code)
    (.optCase (stvTokE (fst v1) (snd (snd v1))) (.const RFormula.ff.code)
      (.cond (and (tokEqE (fst (fst v1)) (fst (fst v0))) (tokEqE (fst (fst (snd v1))) (fst (fst (snd v0)))))
        (eqCodeE (cszE (fst v2) (snd (fst (snd v1)))) (cszE (fst v2) (snd (fst v1)))
          (snd (snd v1)) (snd (snd v0)))
        (.const RFormula.ff.code)))

/-- The program `symOneP` evaluates to `(Shape.symOne x.1 (Shape.mvar x.1) x.2).code`. -/
theorem eval_symOneP (x : (Ty.prod shapeT pairT).denote) :
    symOneP.eval (x, ()) = (Shape.symOne x.1 (Shape.mvar x.1) x.2).code := by
  obtain ⟨S, q⟩ := x
  rcases h1 : Shape.stvTok S (Shape.mvar S) q.1 with _ | ⟨U, V, F⟩ <;>
    rcases h2 : Shape.stvTok S (Shape.mvar S) q.2 with _ | ⟨U', V', G⟩ <;>
    simp only [symOneP, Shape.symOne, Shape.eqOne, eval_optCase, eval_stvTokE, eval_fst, eval_snd,
      eval_v0, eval_v1, eval_v2, eval_const, h1, h2, eval_cond, eval_and, eval_tokEqE, eval_eqCodeE,
      eval_cszE]
  by_cases h : U.1 = U'.1 ∧ V.1 = V'.1
  · rw [ite_of h]; simp [h.1, h.2]
  · rw [ite_of_not h]
    by_cases h1 : U.1 = U'.1
    · have h2 : ¬ V.1 = V'.1 := fun h2 => h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- The codes of the symmetry formulas are computable. -/
theorem symOne_computable : TComputable (.prod shapeT pairT) (.list tokenT)
    fun x => (Shape.symOne x.1 (Shape.mvar x.1) x.2).code :=
  tcomp_of symOneP rfl _ eval_symOneP

/-- The codes of `Shape.symF`. -/
def symP : Expr [shapeT] famT :=
  .cond (natEq (nsymE v0) (.const 0)) nil
    (.cond (and (natEq (nsymE v0) (.const 2)) (natLeB (.const 2) (length (symGensE v0))))
      (map (.comp (σ := .prod .nat (.list genT)) (τ := .list pairT) _ symPairsOf_computable
          (.pair (length (symGensE v0)) (allSymBE v0)))
        (.comp (σ := .prod shapeT pairT) (τ := .list tokenT) _ symOne_computable (.pair v1 v0)))
      (.const [RFormula.ff.code]))

/-- The program `symP` evaluates to `(s.symF s.mvar).map RFormula.code`. -/
theorem eval_symP (s : Shape) : symP.eval (s, ()) = (s.symF s.mvar).map RFormula.code := by
  simp only [symP, Shape.symF]
  by_cases h0 : s.nsym = 0
  · simp [h0]
  · by_cases h2 : s.nsym = 2 ∧ 2 ≤ s.symGens.length
    · simp [h2, Shape.symPairs]
    · by_cases ha : s.nsym = 2
      · have hb : ¬ 2 ≤ s.symGens.length := fun hb => h2 ⟨ha, hb⟩
        simp [ha, hb]
      · simp [h0, ha]

/-- **The codes of the checks of the symmetry are computable.** -/
theorem symC_computable : TComputable shapeT famT fun s => (Shape.symF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of symP rfl _ eval_symP

end SymPlGH.Decision.Compile.Bal.Prog
