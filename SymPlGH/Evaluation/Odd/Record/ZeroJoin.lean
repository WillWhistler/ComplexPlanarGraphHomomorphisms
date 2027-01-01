module

public import SymPlGH.Evaluation.Odd.Record.JoinStepCorrect
public import SymPlGH.Evaluation.Odd.Record.FoldAssembly

/-!
# The join of a child with zero tables

Lemma 15.24 (independent columns of the product are kept); the dead
boundaries of the comb have zero physical span.

The tables of a join are computed from the tables of its children: every candidate value is a sum of products of an
entry of the left tables with an entry of the right tables (`JoinProg.candValue`). When the tables of one child vanish:

* `JoinProg.candBlocks_eq_zero`: every candidate block vanishes;
* `JoinCore.sel₁_zero`, `JoinCore.sel₂_eq_nil`, `JoinCore.isUnit_gam_det`: on zero blocks no candidate is flagged,
  the kernel family is empty and no projected candidate is flagged;
* `JoinProg.joinTables_zero`, `JoinProg.s2Program_zero`, `JoinProg.c2Program_zero`, `JoinProg.joinVal_zero`: **the join is the
  empty node**: empty tables at every scheme, empty vector tables at every vector scheme, and no labels, for test codes
  and a Gram code among the schemes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

namespace JoinCore

open SymPlGH.Statement.FieldSolve (Flagged colVec)

variable {K : Type} [Field K] (conj : K →+* K) {c : ℕ}

/-- **The zero matrix has no flagged column.** -/
theorem flagSel_zero {n : ℕ} : flagSel (0 : Matrix (Fin n) (Fin n) K) = [] := by
  classical
  unfold flagSel
  rw [List.filter_eq_nil_iff]
  intro j _ h
  have hc : colVec (0 : Matrix (Fin n) (Fin n) K) j = 0 := by
    funext i
    rfl
  simp only [decide_eq_true_eq, Flagged, hc] at h
  exact h (Submodule.zero_mem _)

/-- **On zero blocks no candidate is flagged.** -/
theorem sel₁_zero {n : ℕ} : sel₁ (0 : Blocks K c n) = [] := by
  unfold sel₁
  have h : gtr (0 : Blocks K c n) = 0 := by
    ext j j'
    simp [gtr]
  rw [h, flagSel_zero]

/-- **Without flagged candidates no projected candidate is flagged.** -/
theorem sel₂_eq_nil {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (h : sel₁ G = []) :
    sel₂ conj G Wt = [] := by
  have h0 : IsEmpty (Fin (sel₁ G).length) := by
    rw [h]
    exact Fin.isEmpty'
  have hg : hgram conj G Wt = 0 := by
    ext α β
    simp [hgram]
  unfold sel₂
  rw [hg, flagSel_zero]

/-- **Without flagged candidates the kernel family is empty**, so its Gram is invertible. -/
theorem isUnit_gam_det {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (h : sel₁ G = []) :
    IsUnit (gam conj G Wt).det := by
  have h0 : IsEmpty (Fin (sel₁ G).length) := by
    rw [h]
    exact Fin.isEmpty'
  have hk : kerSel G Wt = [] := by
    cases hks : kerSel G Wt with
    | nil => rfl
    | cons x _ => exact (h0.false x).elim
  have h1 : IsEmpty (Fin (kerSel G Wt).length) := by
    rw [hk]
    exact Fin.isEmpty'
  rw [Matrix.det_isEmpty]
  exact isUnit_one

end JoinCore

namespace JoinProg

open JoinCore

/-- **The tables of a child vanish**: every entry of every table is zero. -/
def ZeroTab {K : Type} [Zero K] (T : Tab K) : Prop :=
  ∀ o j t j' t' : ℕ, blkAt ((T[o]?).getD ([] : Blk K)) j t j' t' = (0 : K)

/-- **The candidate blocks of a join vanish when the tables of one child vanish.** -/
theorem candBlocks_eq_zero {K : Type} [CommRing K] {c n₁ n₂ : ℕ} {T₁ T₂ : Tab K} (h : ZeroTab T₁ ∨ ZeroTab T₂)
    (terms : List Term) : candBlocks c n₁ n₂ T₁ T₂ terms = 0 := by
  funext α α' t t'
  simp only [candBlocks, candValue, Pi.zero_apply]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  rcases h with h | h
  · rw [h e.1, zero_mul]
  · rw [h e.2.2.2, mul_zero]

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

section Zero

variable (sch : List (List Term)) (tests : List ℕ) (gram : ℕ) (T₁ T₂ : Tab P.K)

/-- The input of the core of a join, for test codes and a Gram code among the schemes, as printed from block
tables. -/
theorem coreIn_of_run (ts : List (Fin sch.length)) (hts : ts.map Fin.val = tests) (gm : Fin sch.length)
    (hgm : gm.val = gram) :
    ((candProgram P c).run (sch, T₁, T₂), (tests, gram)) =
      coreIn P c (fun o : Fin sch.length => candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get o)) ts gm := by
  subst hts hgm
  rw [candProgram_correct, map_eq_ofFn]

/-- The test codes among the schemes, as codes of schemes. -/
theorem exists_codes (htests : ∀ q ∈ tests, q < sch.length) :
    ∃ ts : List (Fin sch.length), ts.map Fin.val = tests :=
  ⟨tests.pmap (fun q hq => ⟨q, hq⟩) htests, by
    rw [List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl⟩

variable {sch tests gram T₁ T₂}

/-- **The tables of a join with a child of zero tables are empty**, one empty table per scheme. -/
theorem joinTables_zero (h : ZeroTab T₁ ∨ ZeroTab T₂) (htests : ∀ q ∈ tests, q < sch.length)
    (hgram : gram < sch.length) : joinTables P conj c sch tests gram T₁ T₂ = sch.map fun _ => [] := by
  have hB : ∀ o, candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get o) = 0 :=
    fun o => candBlocks_eq_zero h _
  have h1 : sel₁ (candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get ⟨gram, hgram⟩)) = [] := by
    rw [hB]
    exact sel₁_zero
  obtain ⟨ts, hts⟩ := exists_codes sch tests htests
  unfold joinTables
  rw [coreIn_of_run P c sch tests gram T₁ T₂ ts hts ⟨gram, hgram⟩ rfl, coreProgram_correct P conj c
    (fun o : Fin sch.length => candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get o)) ts ⟨gram, hgram⟩
    (isUnit_gam_det conj _ _ h1), map_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  apply List.eq_nil_of_length_eq_zero
  rw [length_encBlk, sel₂_eq_nil conj _ _ h1]
  rfl

/-- **A join with a child of zero tables flags no member.** -/
theorem s2Program_zero (h : ZeroTab T₁ ∨ ZeroTab T₂) (htests : ∀ q ∈ tests, q < sch.length) (hgram : gram < sch.length) :
    (s2Program P conj c).run ((candProgram P c).run (sch, T₁, T₂), (tests, gram)) = [] := by
  have h1 : sel₁ (candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get ⟨gram, hgram⟩)) = [] := by
    rw [candBlocks_eq_zero h]
    exact sel₁_zero
  obtain ⟨ts, hts⟩ := exists_codes sch tests htests
  rw [coreIn_of_run P c sch tests gram T₁ T₂ ts hts ⟨gram, hgram⟩ rfl,
    s2Program_run' P conj c (fun o : Fin sch.length => candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get o)) ts
      ⟨gram, hgram⟩ (isUnit_gam_det conj _ _ h1), sel₂_eq_nil conj _ _ h1, List.map_nil]

/-- **A join with a child of zero tables has no coefficient rows.** -/
theorem c2Program_zero (h : ZeroTab T₁ ∨ ZeroTab T₂) (htests : ∀ q ∈ tests, q < sch.length) (hgram : gram < sch.length) :
    (c2Program P conj c).run ((candProgram P c).run (sch, T₁, T₂), (tests, gram)) = [] := by
  have h1 : sel₁ (candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get ⟨gram, hgram⟩)) = [] := by
    rw [candBlocks_eq_zero h]
    exact sel₁_zero
  obtain ⟨ts, hts⟩ := exists_codes sch tests htests
  rw [coreIn_of_run P c sch tests gram T₁ T₂ ts hts ⟨gram, hgram⟩ rfl,
    c2Program_run' P conj c (fun o : Fin sch.length => candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ (sch.get o)) ts
      ⟨gram, hgram⟩ (isUnit_gam_det conj _ _ h1)]
  apply List.eq_nil_of_length_eq_zero
  rw [List.length_ofFn, sel₂_eq_nil conj _ _ h1]
  rfl

/-- **The join of a child with zero tables is the empty node** (Lemma 15.24; a dead boundary has zero physical span):
empty tables at every scheme, empty vector tables at every vector scheme, and no labels. -/
theorem joinVal_zero (vsch : List (List (VTerm P.K))) {x₁ x₂ : NodeVal P.K} (h : ZeroTab x₁.1 ∨ ZeroTab x₂.1)
    (htests : ∀ q ∈ tests, q < sch.length) (hgram : gram < sch.length) :
    joinVal P conj c sch vsch tests gram x₁ x₂ = (sch.map fun _ => [], vsch.map fun _ => [], []) := by
  unfold joinVal
  rw [joinTables_zero P conj c h htests hgram, c2Program_zero P conj c h htests hgram, s2Program_zero P conj c h htests hgram]
  simp [nodeVTab, nodeLabels]

end Zero

end JoinProg

end SymPlGH.Evaluation.Odd.Record
