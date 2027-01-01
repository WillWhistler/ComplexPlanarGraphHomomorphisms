module

public import SymPlGH.Decision.Compile.Bal.CompileSlots

/-!
# The tests on the maps `b` as formulas

Lemma 43.2: the tests that every pair `b'(b 1_{B'})` and every adjoint `b*` lies in
`H`. In a model whose flat matrices are the values of the symbolic matrices and whose matrices pass
the map tests, a listed membership is one membership formula of the symbolic readings
(`Model.lmem_iff_holds`), and the tests on pairs and adjoints are finite lists of formulas
(`Shape.pairsF`, `Model.pairs_iff`, `Shape.adjsF`, `Model.adjoints_iff`).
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

/-- Listed membership of a symbolic map `R_i U → R_j V`. -/
def lmemF (i : Option s.Rem) (U : Word s.Sym) (j : Option s.Rem) (V : Word s.Sym) (S : SM) : RFormula :=
  s.memAt (s.rl i ++ s.sl U) (s.rl j ++ s.sl V) S (s.shterms Ms i j U V)

/-- The formulas of the tested pairs. -/
def pairsF : List RFormula :=
  s.bmaps.flatMap fun b => s.bmaps.flatMap fun b' =>
    if s.bok b ∧ s.bok b' ∧ b.2.1 = b'.1 then
      [s.lmemF Ms (s.odec b.1) (.tensor (s.canonS b.2.2.1) (s.canonS b'.2.2.1)) (s.odec b'.2.1) .empty
        (s.spair Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.sl (s.canonS b'.2.2.1))
          (s.rl (s.odec b.2.1)) (s.rl (s.odec b'.2.1)) (Ms b.2.2.2) (Ms b'.2.2.2))]
    else []

/-- The formulas of the tested adjoints. -/
def adjsF : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then
    [s.lmemF Ms (s.odec b.2.1) .empty (s.odec b.1) (s.canonS b.2.2.1)
      (s.sstar Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2))]
    else []

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- **Listed membership is one formula.** -/
theorem lmem_iff_holds (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead)
    {i : Option s.Rem} {U : Word s.Sym} {j : Option s.Rem} {V : Word s.Sym}
    {m : normal M.R M.D i U ⟶ normal M.R M.D j V} {S : SM} (hm : SM.eval y S = M.r.read m) :
    M.LMem i U j V m ↔ (s.lmemF Ms i U j V S).Holds y :=
  M.mem_span_iff_holds (M.ol_normal i U) (M.ol_normal j V) hm (M.eval_shterms hM hS i j U V)

/-- A listed map `b` passes the range check exactly when its source and target remainder codes are
    at most the number of remainders. -/
theorem bok_iff (b : ℕ × ℕ × List ℕ × ℕ) : s.bok b = true ↔ b.1 ≤ s.nrem ∧ b.2.1 ≤ s.nrem := by
  simp [Shape.bok]

/-- A listed map `b` whose remainder codes are codes of remainders passes the range check. -/
theorem bok_of {i j : Option s.Rem} {b : ℕ × ℕ × List ℕ × ℕ} (hi : b.1 = s.ocode i)
    (hj : b.2.1 = s.ocode j) : s.bok b = true := by
  rw [bok_iff, hi, hj]; exact ⟨s.ocode_le i, s.ocode_le j⟩

variable {Dt : M.WData}

/-- **The tests on pairs are formulas.** -/
theorem pairs_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ {i j k : Option s.Rem} (x : Dt.bs.idx i j) (y' : Dt.bs.idx j k),
      M.LMem i (.tensor (Dt.bs.word x) (Dt.bs.word y')) k .empty (pair (Dt.bs.map x) (Dt.bs.map y'))) ↔
      ∀ φ ∈ s.pairsF Ms, φ.Holds y := by
  have key : ∀ {i j k : Option s.Rem} (x : Dt.bs.idx i j) (y' : Dt.bs.idx j k) (n n' : ℕ)
      (hx : SM.eval y (Ms n) = M.r.read (Dt.bs.map x)) (hy : SM.eval y (Ms n') = M.r.read (Dt.bs.map y')),
      M.LMem i (.tensor (Dt.bs.word x) (Dt.bs.word y')) k .empty (pair (Dt.bs.map x) (Dt.bs.map y')) ↔
        (s.lmemF Ms i (.tensor (Dt.bs.word x) (Dt.bs.word y')) k .empty
          (s.spair Ms (s.rl i) (s.sl (Dt.bs.word x)) (s.sl (Dt.bs.word y')) (s.rl j) (s.rl k)
            (Ms n) (Ms n'))).Holds y := fun x y' n n' hx hy =>
    M.lmem_iff_holds hM hS (M.eval_spair hM _ _ hx hy)
  simp only [Shape.pairsF, List.mem_flatMap]
  constructor
  · rintro h φ ⟨b, hb, b', hb', hφ⟩
    split_ifs at hφ with hc
    · simp only [List.mem_singleton] at hφ
      subst hφ
      have h1 := (bok_iff _).1 hc.1
      have h2 := (bok_iff _).1 hc.2.1
      obtain ⟨x, hxw, hxr⟩ := hD.bs_from b hb (s.odec b.1) (s.odec b.2.1) (s.ocode_odec h1.1).symm
        (s.ocode_odec h1.2).symm
      obtain ⟨y', hyw, hyr⟩ := hD.bs_from b' hb' (s.odec b.2.1) (s.odec b'.2.1)
        (by rw [s.ocode_odec h1.2, hc.2.2]) (s.ocode_odec h2.2).symm
      have := (key x y' _ _ (by rw [hM, hxr]) (by rw [hM, hyr])).1 (h x y')
      rwa [hxw, hyw] at this
    · simp at hφ
  · intro h i j k x y'
    obtain ⟨b, hb, h1, h2, hxw, hxr⟩ := hD.bs_to x
    obtain ⟨b', hb', h1', h2', hyw, hyr⟩ := hD.bs_to y'
    rw [key x y' b.2.2.2 b'.2.2.2 (by rw [hM, hxr]) (by rw [hM, hyr]), hxw, hyw]
    have hc : s.bok b = true ∧ s.bok b' = true ∧ b.2.1 = b'.1 :=
      ⟨bok_of h1 h2, bok_of h1' h2', by rw [h2, h1']⟩
    have hφ := h _ ⟨b, hb, b', hb', by rw [ite_of hc]; exact List.mem_singleton_self _⟩
    rwa [h1, h2, h2', s.odec_ocode, s.odec_ocode, s.odec_ocode] at hφ

/-- **The tests on adjoints are formulas.** -/
theorem adjoints_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ {i j : Option s.Rem} (x : Dt.bs.idx i j),
      M.LMem j .empty i (Dt.bs.word x) (star' (d := M.d) (Dt.bs.map x))) ↔
      ∀ φ ∈ s.adjsF Ms, φ.Holds y := by
  have key : ∀ {i j : Option s.Rem} (x : Dt.bs.idx i j) (n : ℕ)
      (hx : SM.eval y (Ms n) = M.r.read (Dt.bs.map x)),
      M.LMem j .empty i (Dt.bs.word x) (star' (d := M.d) (Dt.bs.map x)) ↔
        (s.lmemF Ms j .empty i (Dt.bs.word x)
          (s.sstar Ms (s.rl i) (s.sl (Dt.bs.word x)) (s.rl j) (Ms n))).Holds y := fun x n hx =>
    M.lmem_iff_holds hM hS (M.eval_sstar hM _ hx)
  simp only [Shape.adjsF, List.mem_flatMap]
  constructor
  · rintro h φ ⟨b, hb, hφ⟩
    split_ifs at hφ with hc
    · simp only [List.mem_singleton] at hφ
      subst hφ
      have h1 := (bok_iff _).1 hc
      obtain ⟨x, hxw, hxr⟩ := hD.bs_from b hb (s.odec b.1) (s.odec b.2.1) (s.ocode_odec h1.1).symm
        (s.ocode_odec h1.2).symm
      have := (key x _ (by rw [hM, hxr])).1 (h x)
      rwa [hxw] at this
    · simp at hφ
  · intro h i j x
    obtain ⟨b, hb, h1, h2, hxw, hxr⟩ := hD.bs_to x
    rw [key x b.2.2.2 (by rw [hM, hxr]), hxw]
    have hφ := h _ ⟨b, hb, by rw [ite_of (bok_of h1 h2)]; exact List.mem_singleton_self _⟩
    rwa [h1, h2, s.odec_ocode, s.odec_ocode] at hφ

end Model

end SymPlGH.Decision.Compile.Bal
