module

public import SymPlGH.Decision.Run.EmbeddingSearch

/-!
# An embedding is computed from a code

Lemma 45.3, on all inputs. The inputs are all finite lists of rational numbers in the form of the
matrix codes (`MatrixCode`): a list of coordinates of the number `1`, a table of lists of
coordinates for the products of the basis, and a table of lists of coordinates for the entries.
A list *has the format of a code* (`IsCodeFormat`) if its degree `n` is at least `1`, the
multiplication table is `n × n` with vectors of length `n`, the table of entries is `q × q` with
`q ≥ 1` and vectors of length `n`, every rational number has a positive denominator, and the
vectors of the entries at `(x, y)` and at `(y, x)` agree. The *system* of a list
(`EmbeddingSystem`) is `∑ₗ uₗ εₗ = 1` and `εᵢ εⱼ = ∑ₗ cᵢⱼˡ εₗ` in `n` complex unknowns.

The function `embeddingOfCode` tests the format, decides whether the system has a solution, and
then runs the search of `selectEmbedding`. It is computable (`embeddingOfCode_computable`); at the
code of every presentation it returns descriptions of the real and imaginary parts of the images of
the basis under one embedding of the field in `ℂ` (`embeddingOfCode_matrixCode`); it returns `none`
at every list not of the format of a code (`embeddingOfCode_of_not_format`) and at every list whose
system has no solution (`embeddingOfCode_of_not_solvable`). `lemma_45_3` states the four together.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision
open SymPlGH.Decision.MatrixCode (toRat)

/-! ### The format of a code -/

/-- A vector of `n` rational numbers with positive denominators. -/
def VecFormat (n : ℕ) (v : List (ℤ × ℕ)) : Prop := v.length = n ∧ ∀ a ∈ v, 0 < a.2

/-- A table with `k` rows of `k` vectors of `n` rational numbers. -/
def TableFormat (n k : ℕ) (t : List (List (List (ℤ × ℕ)))) : Prop :=
  t.length = k ∧ ∀ row ∈ t, row.length = k ∧ ∀ v ∈ row, VecFormat n v

/-- The vector of the entry at `(x, y)` of a list. -/
def entryVec (c : Code) (x y : ℕ) : List (ℤ × ℕ) := (c.2.2.getD x []).getD y []

/-- **The format of a code**: a degree `n ≥ 1`, the coordinates of `1`, an `n × n` multiplication
table of vectors of length `n`, an order `q ≥ 1` and a `q × q` table of entries of vectors of
length `n`, all denominators positive, and the vectors at `(x, y)` and `(y, x)` equal as vectors of
rational numbers (`a / b = a' / b'`, written `a b' = a' b`). -/
def IsCodeFormat (c : Code) : Prop :=
  0 < c.1.length ∧ VecFormat c.1.length c.1 ∧ TableFormat c.1.length c.1.length c.2.1 ∧
    0 < c.2.2.length ∧ TableFormat c.1.length c.2.2.length c.2.2 ∧
    ∀ x < c.2.2.length, ∀ y < c.2.2.length, ∀ l < c.1.length,
      ((entryVec c x y).getD l (0, 1)).1 * (((entryVec c y x).getD l (0, 1)).2 : ℤ) =
        ((entryVec c y x).getD l (0, 1)).1 * (((entryVec c x y).getD l (0, 1)).2 : ℤ)

instance (n : ℕ) : DecidablePred (VecFormat n) := fun _ => by unfold VecFormat; infer_instance

instance (n k : ℕ) : DecidablePred (TableFormat n k) := fun _ => by
  unfold TableFormat; infer_instance

instance : DecidablePred IsCodeFormat := fun _ => by unfold IsCodeFormat; infer_instance

/-- **The system of a list**: `∑ₗ uₗ εₗ = 1` and `εᵢ εⱼ = ∑ₗ cᵢⱼˡ εₗ` for `i, j < n`, in complex
unknowns `ε₀, …, ε_{n-1}`, with `uₗ` the coordinates of `1` and `cᵢⱼˡ` the multiplication table. -/
def EmbeddingSystem (c : Code) : Prop :=
  ∃ ε : ℕ → ℂ, ∑ l ∈ Finset.range c.1.length, (toRat (c.1.getD l (0, 1)) : ℂ) * ε l = 1 ∧
    ∀ i < c.1.length, ∀ j < c.1.length,
      ε i * ε j = ∑ l ∈ Finset.range c.1.length,
        (toRat (((c.2.1.getD i []).getD j []).getD l (0, 1)) : ℂ) * ε l

/-! ### The format is primitive recursive -/

section Primrec

theorem vecFormat_primrec : PrimrecRel VecFormat := by
  have h1 : PrimrecRel fun (n : ℕ) (v : List (ℤ × ℕ)) => v.length = n :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst
  have hpos : PrimrecPred fun a : ℤ × ℕ => 0 < a.2 :=
    Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd
  have h2 : PrimrecRel fun (n : ℕ) (v : List (ℤ × ℕ)) => ∀ a ∈ v, 0 < a.2 :=
    (PrimrecPred.forall_mem_list hpos).comp Primrec.snd
  exact (PrimrecPred.and h1 h2).of_eq fun _ => Iff.rfl

theorem tableFormat_primrec :
    PrimrecPred fun p : (ℕ × ℕ) × List (List (List (ℤ × ℕ))) => TableFormat p.1.1 p.1.2 p.2 := by
  have h1 : PrimrecPred fun p : (ℕ × ℕ) × List (List (List (ℤ × ℕ))) => p.2.length = p.1.2 :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  -- a row, with the parameters
  have hrowv : PrimrecRel fun (v : List (ℤ × ℕ)) (n : ℕ) => VecFormat n v :=
    vecFormat_primrec.comp Primrec.snd Primrec.fst
  have hrow : PrimrecRel fun (row : List (List (ℤ × ℕ))) (p : ℕ × ℕ) =>
      row.length = p.2 ∧ ∀ v ∈ row, VecFormat p.1 v :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))
      ((PrimrecRel.forall_mem_list hrowv).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h2 : PrimrecPred fun p : (ℕ × ℕ) × List (List (List (ℤ × ℕ))) =>
      ∀ row ∈ p.2, row.length = p.1.2 ∧ ∀ v ∈ row, VecFormat p.1.1 v :=
    (PrimrecRel.forall_mem_list hrow).comp Primrec.snd Primrec.fst
  exact (PrimrecPred.and h1 h2).of_eq fun _ => Iff.rfl

theorem entryVec_primrec : Primrec fun p : Code × ℕ × ℕ => entryVec p.1 p.2.1 p.2.2 :=
  (Primrec.list_getD []).comp
    ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem isCodeFormat_primrec : PrimrecPred IsCodeFormat := by
  have hn : Primrec fun c : Code => c.1.length := Primrec.list_length.comp Primrec.fst
  have hq : Primrec fun c : Code => c.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have p1 : PrimrecPred fun c : Code => 0 < c.1.length := Primrec.nat_lt.comp (Primrec.const 0) hn
  have p2 : PrimrecPred fun c : Code => VecFormat c.1.length c.1 :=
    vecFormat_primrec.comp hn Primrec.fst
  have p3 : PrimrecPred fun c : Code => TableFormat c.1.length c.1.length c.2.1 :=
    tableFormat_primrec.comp ((hn.pair hn).pair (Primrec.fst.comp Primrec.snd))
  have p4 : PrimrecPred fun c : Code => 0 < c.2.2.length := Primrec.nat_lt.comp (Primrec.const 0) hq
  have p5 : PrimrecPred fun c : Code => TableFormat c.1.length c.2.2.length c.2.2 :=
    tableFormat_primrec.comp ((hn.pair hq).pair (Primrec.snd.comp Primrec.snd))
  -- the symmetry, as three bounded quantifiers over lists of indices
  let cross : Code × ℕ × ℕ → ℕ → Prop := fun p l =>
    ((entryVec p.1 p.2.1 p.2.2).getD l (0, 1)).1 * (((entryVec p.1 p.2.2 p.2.1).getD l (0, 1)).2 : ℤ) =
      ((entryVec p.1 p.2.2 p.2.1).getD l (0, 1)).1 * (((entryVec p.1 p.2.1 p.2.2).getD l (0, 1)).2 : ℤ)
  have hxy : Primrec fun p : (Code × ℕ × ℕ) × ℕ => (entryVec p.1.1 p.1.2.1 p.1.2.2).getD p.2 (0, 1) :=
    (Primrec.list_getD (0, 1)).comp (entryVec_primrec.comp Primrec.fst) Primrec.snd
  have hswap : Primrec fun p : Code × ℕ × ℕ => (p.1, p.2.2, p.2.1) :=
    Primrec.fst.pair (Primrec.snd.comp Primrec.snd |>.pair (Primrec.fst.comp Primrec.snd))
  have hyx : Primrec fun p : (Code × ℕ × ℕ) × ℕ => (entryVec p.1.1 p.1.2.2 p.1.2.1).getD p.2 (0, 1) :=
    hxy.comp ((hswap.comp Primrec.fst).pair Primrec.snd)
  have hcross : PrimrecRel fun (l : ℕ) (p : Code × ℕ × ℕ) => cross p l := by
    have hm := SymPlGH.Decision.intMul_primrec
    have hc := SymPlGH.Decision.intNatCast_primrec
    have e : Primrec fun q : (Code × ℕ × ℕ) × ℕ => q := Primrec.id
    have hxy' : Primrec fun q : ℕ × (Code × ℕ × ℕ) => (entryVec q.2.1 q.2.2.1 q.2.2.2).getD q.1 (0, 1) :=
      hxy.comp (Primrec.snd.pair Primrec.fst)
    have hyx' : Primrec fun q : ℕ × (Code × ℕ × ℕ) => (entryVec q.2.1 q.2.2.2 q.2.2.1).getD q.1 (0, 1) :=
      hyx.comp (Primrec.snd.pair Primrec.fst)
    exact Primrec.eq.comp (hm.comp (Primrec.fst.comp hxy') (hc.comp (Primrec.snd.comp hyx')))
      (hm.comp (Primrec.fst.comp hyx') (hc.comp (Primrec.snd.comp hxy')))
  have hl : PrimrecPred fun p : Code × ℕ × ℕ => ∀ l ∈ List.range p.1.1.length, cross p l :=
    (PrimrecRel.forall_mem_list hcross).comp (Primrec.list_range.comp (hn.comp Primrec.fst))
      Primrec.id
  have hy : PrimrecPred fun p : Code × ℕ =>
      ∀ y ∈ List.range p.1.2.2.length, ∀ l ∈ List.range p.1.1.length, cross (p.1, p.2, y) l := by
    have hR : PrimrecRel fun (y : ℕ) (p : Code × ℕ) =>
        ∀ l ∈ List.range p.1.1.length, cross (p.1, p.2, y) l :=
      hl.comp (Primrec.fst.comp Primrec.snd |>.pair
        ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
    exact (PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp (hq.comp Primrec.fst))
      Primrec.id
  have hx : PrimrecPred fun c : Code => ∀ x ∈ List.range c.2.2.length,
      ∀ y ∈ List.range c.2.2.length, ∀ l ∈ List.range c.1.length, cross (c, x, y) l := by
    have hR : PrimrecRel fun (x : ℕ) (c : Code) =>
        ∀ y ∈ List.range c.2.2.length, ∀ l ∈ List.range c.1.length, cross (c, x, y) l :=
      hy.comp (Primrec.snd.pair Primrec.fst)
    exact (PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp hq) Primrec.id
  refine (p1.and (p2.and (p3.and (p4.and (p5.and hx))))).of_eq fun c => ?_
  simp only [IsCodeFormat, List.mem_range, cross]

end Primrec

/-! ### The embedding -/

/-- **The embedding of a list**: `none` unless the list has the format of a code and its system has
a solution; then the descriptions of the search of `selectEmbedding`. -/
def embeddingOfCode (c : Code) : Option (List Iso) :=
  if decide (IsCodeFormat c) && decideTokens (exTokens (2 * c.1.length) (embedTokens c)) then
    some (selectEmbedding c) else none

theorem embeddingOfCode_computable : Computable embeddingOfCode := by
  have hf : Computable fun c : Code => decide (IsCodeFormat c) :=
    isCodeFormat_primrec.decide.to_comp
  have hs : Computable fun c : Code => decideTokens (exTokens (2 * c.1.length) (embedTokens c)) :=
    decideTokens_computable.comp (exTokens_computable.comp
      (((Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.list_length.comp Primrec.fst)).to_comp).pair embedTokens_computable))
  exact (Computable.cond (Primrec.and.to_comp.comp hf hs)
    (Computable.option_some.comp selectEmbedding_computable) (Computable.const none)).of_eq
    fun c => by simp only [embeddingOfCode]; cases (decide (IsCodeFormat c) && _) <;> rfl

/-- The value of the cleared linear combination of a vector of rational numbers with positive
denominators. -/
theorem eval_lin_clearDen (y : ℕ → ℝ) (v : List (ℤ × ℕ)) (h : ∀ a ∈ v, 0 < a.2) :
    (CP.lin (clearDen v).2).eval y = ((clearDen v).1 : ℂ) *
      ∑ k ∈ Finset.range v.length, (toRat (v.getD k (0, 1)) : ℂ) * CP.unknown y k := by
  rw [CP.eval_lin, Finset.mul_sum]
  have hlen : (clearDen v).2.length = v.length := by simp [clearDen]
  rw [hlen]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < v.length := Finset.mem_range.1 hk
  have key := clearDen_getD h hk'
  have hv : v.getD k (0, 1) = v[k] := by simp [List.getD_eq_getElem?_getD, hk']
  rw [hv, ← mul_assoc]
  congr 1
  have key' : ((((clearDen v).2.getD k 0 : ℤ) : ℚ) : ℂ) =
      ((((clearDen v).1 : ℚ) * toRat v[k] : ℚ) : ℂ) := by rw [key]
  push_cast at key'
  exact key'

theorem getD_mem_of_tableFormat {n k : ℕ} {t : List (List (List (ℤ × ℕ)))}
    (h : TableFormat n k t) {i j : ℕ} (hi : i < k) (hj : j < k) :
    VecFormat n ((t.getD i []).getD j []) := by
  obtain ⟨hlen, hrow⟩ := h
  have hi' : i < t.length := hlen ▸ hi
  have hr := hrow (t[i]) (List.getElem_mem hi')
  have hj' : j < t[i].length := hr.1 ▸ hj
  have hv := hr.2 (t[i][j]) (List.getElem_mem hj')
  simpa [List.getD_eq_getElem?_getD, hi', hj'] using hv

/-- **A solution of the atoms is a solution of the system.** -/
theorem embeddingSystem_of_atoms {c : Code} (hc : IsCodeFormat c) {y : ℕ → ℝ}
    (h : ∀ a ∈ embedAtoms c, Atom.Holds y a) : EmbeddingSystem c := by
  obtain ⟨-, ⟨hlen1, hpos1⟩, hT, -⟩ := hc
  rw [embedAtoms_holds_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨CP.unknown y, ?_, fun i hi j hj => ?_⟩
  · rw [CP.eval_sub, eval_lin_clearDen y _ hpos1, CP.eval_int, sub_eq_zero] at h1
    have hL0 : ((clearDen c.1).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (clearDen_pos hpos1).ne'
    have : ((clearDen c.1).1 : ℂ) * _ = ((clearDen c.1).1 : ℂ) * 1 := h1.trans (by push_cast; ring)
    exact mul_left_cancel₀ hL0 this
  · have hv := getD_mem_of_tableFormat hT hi hj
    have e := h2 i hi j hj
    rw [CP.eval_sub, eval_lin_clearDen y _ hv.2, CP.eval_mul, CP.eval_int, CP.eval_mul,
      CP.eval_var, CP.eval_var, sub_eq_zero, hv.1] at e
    have hL0 : ((clearDen ((c.2.1.getD i []).getD j [])).1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (clearDen_pos hv.2).ne'
    push_cast at e
    exact mul_left_cancel₀ hL0 e

/-- **At a list not of the format of a code the function returns `none`.** -/
theorem embeddingOfCode_of_not_format {c : Code} (h : ¬ IsCodeFormat c) : embeddingOfCode c = none := by
  simp [embeddingOfCode, h]

/-- **At a list whose system has no solution the function returns `none`.** -/
theorem embeddingOfCode_of_not_solvable {c : Code} (h : ¬ EmbeddingSystem c) :
    embeddingOfCode c = none := by
  by_cases hf : IsCodeFormat c
  · have hs : decideTokens (exTokens (2 * c.1.length) (embedTokens c)) = false := by
      by_contra hne
      rw [Bool.not_eq_false, embedTokens, ← code_conjF, decideTokens_exTokens] at hne
      obtain ⟨L, -, hL⟩ := hne
      rw [holds_conjF] at hL
      exact h (embeddingSystem_of_atoms hf hL)
    simp [embeddingOfCode, hs]
  · exact embeddingOfCode_of_not_format hf

/-- The code of a presentation with at least one colour has the format of a code. -/
theorem isCodeFormat_matrixCode {q : ℕ} (P : Presentation q) (hq : 0 < q) :
    IsCodeFormat (matrixCode P) := by
  have hd : 0 < P.field.dimension := by
    by_contra h0
    have h0 : P.field.dimension = 0 := Nat.eq_zero_of_not_pos h0
    have : (1 : P.field.K) = 0 := P.field.coordinates.injective (by funext k; exact absurd k.2 (by omega))
    exact one_ne_zero this
  have hv : ∀ x : P.field.K, VecFormat P.field.dimension (valueCode P.field x) :=
    fun x => ⟨valueCode_length _ x, valueCode_den_pos _ x⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degree_matrixCode]; exact hd
  · rw [degree_matrixCode]; exact hv 1
  · rw [degree_matrixCode]
    refine ⟨by simp [matrixCode], fun row hrow => ?_⟩
    simp only [matrixCode, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    refine ⟨by simp, fun v hv' => ?_⟩
    simp only [List.mem_ofFn] at hv'
    obtain ⟨j, rfl⟩ := hv'
    exact hv _
  · simpa [matrixCode] using hq
  · rw [degree_matrixCode]
    refine ⟨rfl, fun row hrow => ?_⟩
    simp only [matrixCode, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    refine ⟨by simp [matrixCode], fun v hv' => ?_⟩
    simp only [List.mem_ofFn] at hv'
    obtain ⟨j, rfl⟩ := hv'
    exact hv _
  · intro x hx y hy l _
    have hx' : x < q := by simpa [matrixCode] using hx
    have hy' : y < q := by simpa [matrixCode] using hy
    have hs : entryVec (matrixCode P) x y = entryVec (matrixCode P) y x := by
      simp [entryVec, matrixCode, List.getD_eq_getElem?_getD, hx', hy']
      rw [P.interaction.symmetric]
    rw [hs]

/-- **At the code of a presentation the function returns the descriptions of an embedding**: the
`2d` descriptions of `selectEmbedding`, whose complex pairs are the images of the coordinate basis
under a ring homomorphism from the field to `ℂ`. -/
theorem embeddingOfCode_matrixCode {q : ℕ} (P : Presentation q) (hq : 0 < q) :
    ∃ ds : List Iso, embeddingOfCode (matrixCode P) = some ds ∧ ds.length = 2 * P.field.dimension ∧
      ∃ L : List ℝ, List.Forall₂ Describes ds L ∧
        ∃ σ : P.field.K →+* ℂ, ∀ k, σ (basis P.field k) = CP.unknown (envOf L) k := by
  obtain ⟨hlen, L, hL, σ, hσ⟩ := selectEmbedding_spec P
  refine ⟨_, ?_, hlen, L, hL, σ, hσ⟩
  have hs : decideTokens (exTokens (2 * (matrixCode P).1.length) (embedTokens (matrixCode P))) =
      true := by
    rw [embedTokens, ← code_conjF, decideTokens_exTokens]
    refine ⟨basisParts P, by simp [basisParts, degree_matrixCode], ?_⟩
    rw [holds_conjF, embedAtoms_iff]
    exact ⟨P.field.complexEmbedding, fun k => (unknown_basisParts P k).symm⟩
  simp [embeddingOfCode, hs, isCodeFormat_matrixCode P hq]

/-- **Lemma 45.3: an embedding is computed from a code.** There is a total computable function on
the lists of rational numbers that returns, at every code, descriptions of the real and imaginary
parts of the images of its basis elements under one embedding of its number field in `ℂ`, and
returns `none` at every list which has not the format of a code or for which the system has no
solution. -/
theorem lemma_45_3_core : ∃ f : Code → Option (List Iso), Computable f ∧
    (∀ {q : ℕ} (P : Presentation q), 0 < q →
      ∃ ds : List Iso, f (matrixCode P) = some ds ∧ ds.length = 2 * P.field.dimension ∧
        ∃ L : List ℝ, List.Forall₂ Describes ds L ∧
          ∃ σ : P.field.K →+* ℂ, ∀ k, σ (basis P.field k) = CP.unknown (envOf L) k) ∧
    (∀ c, ¬ IsCodeFormat c → f c = none) ∧ (∀ c, ¬ EmbeddingSystem c → f c = none) :=
  ⟨embeddingOfCode, embeddingOfCode_computable, fun P hq => embeddingOfCode_matrixCode P hq,
    fun _ h => embeddingOfCode_of_not_format h, fun _ h => embeddingOfCode_of_not_solvable h⟩

end SymPlGH.Decision.Run
