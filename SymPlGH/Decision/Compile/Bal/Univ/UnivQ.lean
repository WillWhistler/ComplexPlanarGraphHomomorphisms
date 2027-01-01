module

public import SymPlGH.Decision.Compile.Bal.Univ.ProgSent3

/-!
# The universal diagram lists of a shape

Lemma 43.1, computing the list, and Theorem 45.2: for the finitely many queries in the word tests, the
universal diagram lists of Lemma 43.1 are computed first. That preliminary algorithm uses only the integer
shapes, and it terminates even when the proposed shape has no numerical realization.

For a shape with the symmetric letters `D, D̄` and the cups listed first (`Shape.symOKb`, the Boolean
form of `Shape.SymShapeOK`) and the word tokens `u`, `v` of a query, `Shape.univQ s u v` is the
shortest prefix of the enumeration of all diagram expressions whose sentence (`sentF`) is true; it
exists by the termination of the search (`exists_prefixOK`), it is a spanning prefix
(`Shape.prefixOK_univQ`), and it is a computable function of the shape and the query
(`Shape.univQ_computable`). For any other shape the list is empty.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal.Prog Univ

namespace Shape

variable (s : Shape)

/-- **The symmetric shape test**, a Boolean form of `SymShapeOK`. -/
def symOKb : Bool :=
  decide (s.nsym = 2) && decide (2 ≤ s.symGens.length) && decide (s.dim 0 = s.dim 1) &&
    decide ((wtk 0 (s.allSym.getD 0 ([], [], 0)).1).1 = [0]) &&
    decide ((wtk 0 (s.allSym.getD 0 ([], [], 0)).2.1).1 = [2, 3, 1]) &&
    decide ((wtk 0 (s.allSym.getD 1 ([], [], 0)).1).1 = [0]) &&
    decide ((wtk 0 (s.allSym.getD 1 ([], [], 0)).2.1).1 = [3, 2, 1])

/-- Two words have equal token encodings exactly when they are equal. -/
theorem tB_eq_iff {X X' : Word Bool} : tB X = tB X' ↔ X = X' := ⟨fun h => tB_injective h, fun h => h ▸ rfl⟩

/-- The Boolean symmetric shape check passes exactly when the shape satisfies the symmetric shape
    conditions. -/
theorem symOKb_iff : s.symOKb = true ↔ s.SymShapeOK := by
  simp only [symOKb, Bool.and_eq_true, decide_eq_true_eq, wtk_eq, wdat]
  rw [show ([0] : List ℕ) = tB .empty from rfl,
    show ([2, 3, 1] : List ℕ) = tB (.tensor (.letter true) (.letter false)) from rfl,
    show ([3, 2, 1] : List ℕ) = tB (.tensor (.letter false) (.letter true)) from rfl,
    tB_eq_iff, tB_eq_iff, tB_eq_iff, tB_eq_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
  · rintro ⟨h1, h2, h3, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- The test of the prefix of length `N` at the query `u → v`. -/
def univOK (u v : List ℕ) (N : ℕ) : Bool :=
  !s.symOKb || decideTokens (sentF (s.dim 0) s.kdim s.ugens (pre N) (wB (decW u)) (wB (decW v))).code

/-- For every pair of words some prefix length passes the spanning check. -/
theorem exists_univOK (u v : List ℕ) : ∃ N, s.univOK u v N = true := by
  by_cases h : s.symOKb = true
  · have hok := (s.symOKb_iff).1 h
    obtain ⟨N, hN⟩ := exists_prefixOK (s.dim 0) s.kdim (gsOK_ugens hok) (hasStd_ugens hok)
      (wB (decW u)) (wB (decW v))
    refine ⟨N, ?_⟩
    simp only [univOK, h, Bool.not_true, Bool.false_or]
    exact (decideTokens_code _).2 ((holds_sentF (gsOK_ugens hok) _ _ _ _).2 hN)
  · exact ⟨0, by simp [univOK, h]⟩

/-- The length of the universal list. -/
def univN (u v : List ℕ) : ℕ := Nat.find (s.exists_univOK u v)

/-- **The universal diagram list of a query.** -/
def univQ (u v : List ℕ) : List (List ℕ) := pre (s.univN u v)

/-- **The universal list is a spanning prefix.** -/
theorem prefixOK_univQ (hok : s.SymShapeOK) (u v : List ℕ) :
    PrefixOK (s.dim 0) s.kdim s.ugens (s.univQ u v) (wB (decW u)) (wB (decW v)) := by
  have h : s.univOK u v (s.univN u v) = true := Nat.find_spec (s.exists_univOK u v)
  have hb : s.symOKb = true := (s.symOKb_iff).2 hok
  have h' : decideTokens (sentF (s.dim 0) s.kdim s.ugens (pre (s.univN u v)) (wB (decW u)) (wB (decW v))).code
      = true := by
    unfold univOK at h
    rw [hb, Bool.not_true, Bool.false_or] at h
    exact h
  have h'' := (decideTokens_code (sentF (s.dim 0) s.kdim s.ugens (pre (s.univN u v))
    (wB (decW u)) (wB (decW v)))).1 h'
  exact (holds_sentF (gsOK_ugens hok) (s.dim 0) s.kdim (pre (s.univN u v)) _).1 h''

end Shape

/-! ### Computability -/

/-- The least `m` with `p m` is the value of the unbounded search for `p`. -/
theorem mem_rfind_of (p : ℕ → Bool) (m : ℕ) (hm : p m = true) (hmin : ∀ k < m, p k = false) :
    m ∈ Nat.rfind fun n => Part.some (p n) :=
  Nat.mem_rfind.2 ⟨by simp [hm], fun hk => by simp [hmin _ hk]⟩

/-- The universal prefix length is the value of the unbounded search for a passing prefix. -/
theorem Shape.univN_mem (s : Shape) (u v : List ℕ) :
    s.univN u v ∈ Nat.rfind fun n => Part.some (s.univOK u v n) := by
  refine mem_rfind_of _ _ (Nat.find_spec (s.exists_univOK u v)) fun k hk => ?_
  have := Nat.find_min (s.exists_univOK u v) hk
  simpa using this

namespace Prog

/-- The function `tok` is primitive recursive. -/
theorem tok_primrec : Primrec tok :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const [])).of_eq fun _ => rfl

/-- The function `pre` is computable. -/
theorem pre_computable : Computable pre :=
  (Primrec.list_map Primrec.list_range (tok_primrec.comp Primrec.snd).to₂).to_comp.of_eq fun _ => rfl

/-- The universal generators of a shape are computable. -/
theorem ugens_computable : TComputable shapeT (.list genT) Shape.ugens :=
  tcomp_of (map (range (length (allSymBE v0)))
    (.pair (fst (getD (allSymBE v1) v0 ([], [], 0)))
      (.pair (fst (snd (getD (allSymBE v1) v0 ([], [], 0))))
        (.cond (natEq v0 (.const 0)) (.const 1) (.cond (natEq v0 (.const 1)) (.const 2)
          (.cond (natLeB (length (symGensE v1)) v0) (.const 5) (.const 0)))))))
    rfl _ fun s => by
    simp only [Shape.ugens, eval_map, eval_range, eval_length, eval_allSymBE, eval_pair, eval_fst, eval_snd,
      eval_getD, eval_v0, eval_v1, eval_cond, eval_natEq, eval_const, eval_natLeB, eval_symGensE]
    refine List.map_congr_left fun k _ => ?_
    simp only [Shape.ukind]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : k = 1
      · simp [h1]
      · by_cases h2 : (Shape.symGens s).length ≤ k <;> simp [h0, h1, h2]

/-- The Boolean symmetric shape check is a total computable program. -/
theorem symOKb_computable : TComputable shapeT .bool Shape.symOKb :=
  tcomp_of (and (and (and (and (and (and (natEq (nsymE v0) (.const 2)) (natLeB (.const 2) (length (symGensE v0))))
      (natEq (getD (dimsE v0) (.const 0) 0) (getD (dimsE v0) (.const 1) 0)))
      (tokEqE (fst (wtkE (.const 0) (fst (getD (allSymBE v0) (.const 0) ([], [], 0))))) (.const [0])))
      (tokEqE (fst (wtkE (.const 0) (fst (snd (getD (allSymBE v0) (.const 0) ([], [], 0)))))) (.const [2, 3, 1])))
      (tokEqE (fst (wtkE (.const 0) (fst (getD (allSymBE v0) (.const 1) ([], [], 0))))) (.const [0])))
      (tokEqE (fst (wtkE (.const 0) (fst (snd (getD (allSymBE v0) (.const 1) ([], [], 0)))))) (.const [3, 2, 1])))
    rfl _ fun s => by
    simp only [Shape.symOKb, Shape.dim, eval_and, eval_natEq, eval_nsymE, eval_v0, eval_const, eval_natLeB,
      eval_length, eval_symGensE, eval_getD, eval_dimsE, eval_tokEqE, eval_fst, eval_snd, eval_wtkE,
      eval_allSymBE]
    rfl

/-- Arguments of the test of a prefix: shape, query word tokens, length. -/
abbrev uArg : Ty := .prod (.prod shapeT (.prod (.list .nat) (.list .nat))) .nat

/-- The spanning check of a prefix is computable. -/
theorem univOK_computable : TComputable uArg .bool fun x => Shape.univOK x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  tcomp_of (or (not (.comp (σ := shapeT) (τ := .bool) _ symOKb_computable (fst (fst v0))))
    (.comp (σ := .list tokenT) (τ := .bool) _ decideTokens_computable
      (.comp (σ := sArg) (τ := .list tokenT) _ sentC_computable
        (.pair (getD (dimsE (fst (fst v0))) (.const 0) 0) (.pair (kdimE (fst (fst v0)))
          (.pair (.comp (σ := shapeT) (τ := .list genT) _ ugens_computable (fst (fst v0)))
            (.pair (.comp (σ := .nat) (τ := .list (.list .nat)) _ pre_computable (snd v0))
              (.pair (fst (snd (fst v0))) (snd (snd (fst v0)))))))))))
    rfl _ fun x => by
    simp only [Shape.univOK, Shape.dim, eval_or, eval_not, eval_compX, eval_pair, eval_getD, eval_dimsE,
      eval_kdimE, eval_fst, eval_snd, eval_v0, eval_const]

/-- **The universal diagram lists are computable.** -/
theorem univQ_computable : Computable fun x : Shape × (List ℕ × List ℕ) => x.1.univQ x.2.1 x.2.2 := by
  have hp : Partrec₂ fun (x : Shape × (List ℕ × List ℕ)) (N : ℕ) => Part.some (x.1.univOK x.2.1 x.2.2 N) :=
    Computable.partrec (f := fun y : (Shape × (List ℕ × List ℕ)) × ℕ => y.1.1.univOK y.1.2.1 y.1.2.2 y.2)
      univOK_computable
  have hf : Computable fun x : Shape × (List ℕ × List ℕ) => x.1.univN x.2.1 x.2.2 :=
    (Partrec.rfind hp).of_eq_tot fun x => x.1.univN_mem x.2.1 x.2.2
  exact (pre_computable.comp hf).of_eq fun _ => rfl

end Prog

end SymPlGH.Decision.Compile.Bal
