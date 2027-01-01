module

public import SymPlGH.Evaluation.Odd.Record.JoinStepProgram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The program of the join computes the tables of the node

See Section 15.

On the candidate tables printed from block tables `Bs o` (one for every key `o`), with test keys `tests` and Gram
key `gram`, every stage of `coreProgram` prints the corresponding quantity of `JoinCore` by `List.ofFn`, and the
program prints the blocks `outBlocks` of every key on the family of the node (`coreProgram_correct`), provided
the Gram `Γ` of the kernel family is invertible (it is at every join, `isUnit_gam`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open Matrix
open SymPlGH SymPlGH.Statement SymPlGH.Statement.FieldSolve SymPlGH.Complexity SymPlGH.Complexity.Structured
open JoinCore
open scoped BigOperators

/-! ## Lists by `List.ofFn` -/

/-- Mapping `f` over `0, …, n - 1` is the list of `f i` for `i : Fin n`. -/
theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_get <;> simp

/-- Mapping over a list is the list of the images of its entries by index. -/
theorem map_eq_ofFn {α β : Type} (l : List α) (f : α → β) :
    l.map f = List.ofFn fun i : Fin l.length => f (l.get i) := by
  apply List.ext_get <;> simp

/-- A list indexed by `Fin (m * n)` through the product equivalence is the flattening of the nested lists. -/
theorem ofFn_finProd {α : Type} {m n : ℕ} (g : Fin m × Fin n → α) :
    List.ofFn (fun r : Fin (m * n) => g (finProdFinEquiv.symm r)) =
      (List.ofFn fun i => List.ofFn fun j => g (i, j)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => congrArg g ?_))
  rw [Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]
  ring

/-- Summing a list mapped over `0, …, n - 1` is the finite sum over `Fin n`. -/
theorem sum_range_eq {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [map_range_eq_ofFn, List.sum_ofFn]

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

section Stages

variable {nk n : ℕ} (Bs : Fin nk → Blocks P.K c n) (tests : List (Fin nk)) (gram : Fin nk)

/-- The input of the core printed from block tables. -/
abbrev coreIn : CoreIn P.K := (List.ofFn fun o => encBlk (Bs o), (tests.map Fin.val, gram.val))

/-- The test block tables. -/
abbrev testsOf : Fin tests.length → Blocks P.K c n := fun q => Bs (tests.get q)

/-- Reading the list of encoded block families at `o` gives the encoding of block family `o`. -/
theorem getD_encBlks (o : Fin nk) : (List.ofFn fun o => encBlk (Bs o))[o.val]?.getD [] = encBlk (Bs o) := by
  simp

/-- The encoding of blocks with `m` members has length `m`. -/
theorem length_encBlk {m : ℕ} (B : Blocks P.K c m) : (encBlk B).length = m := by simp [encBlk]

/-- The Gram block program reads the encoded Gram blocks of the core input. -/
theorem gramBlkProgram_run : (gramBlkProgram P).run (coreIn P c Bs tests gram) = encBlk (Bs gram) := by
  simp [gramBlkProgram, ctProgram]

/-- The test blocks program reads the encoded test blocks of the core input. -/
theorem testBlksProgram_run : (testBlksProgram P).run (coreIn P c Bs tests gram) =
    List.ofFn fun q => encBlk (testsOf P c Bs tests q) := by
  rw [show (testBlksProgram P).run (coreIn P c Bs tests gram) = tests.map (fun o => encBlk (Bs o)) by
    simp [testBlksProgram, ctProgram]]
  exact map_eq_ofFn _ _

/-- The candidate index program lists the indices of the candidates. -/
theorem candIdxProgram_run : (candIdxProgram P).run (coreIn P c Bs tests gram) = List.range n := by
  simp [candIdxProgram, gramBlkProgram_run, length_encBlk]

/-- The trace value read from encoded blocks is the trace matrix entry of the blocks. -/
theorem gtrValue_encBlk (G : Blocks P.K c n) (j j' : Fin n) : gtrValue c (encBlk G) j j' = gtr G j j' := by
  simp only [gtrValue, gtr, Matrix.of_apply]
  rw [sum_range_eq]
  exact Finset.sum_congr rfl fun t _ => blkAt_encBlk G j t j' t j.2 t.2 j'.2 t.2

/-- On a core input, the trace program computes the trace matrix of the Gram blocks. -/
theorem gtrProgram_run' : (gtrProgram P c).run (coreIn P c Bs tests gram) =
    List.ofFn fun j => List.ofFn fun j' => gtr (Bs gram) j j' := by
  rw [gtrProgram_run]
  simp only [getD_encBlks, length_encBlk, map_range_eq_ofFn]
  exact congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun j' => gtrValue_encBlk P c _ j j'))

/-- On a core input, the first selection program computes the first selection of the Gram blocks. -/
theorem s1Program_run' : (s1Program P c).run (coreIn P c Bs tests gram) = (sel₁ (Bs gram)).map Fin.val := by
  rw [s1Program_run, gtrProgram_run']
  have hm : (List.ofFn fun j : Fin n => List.ofFn fun j' => gtr (Bs gram) j j').map (fun _ => ()) =
      List.replicate n () := by simp [Function.comp_def, List.ofFn_const]
  rw [hm]
  exact flagIdx_ofFn P (gtr (Bs gram))

/-- A list indexed through the row equivalence is the flattening of the nested lists over tests, selected indices and
colour pairs. -/
theorem ofFn_rowEquiv {α : Type} (q s : ℕ) (H : Fin q × Fin s × Fin c × Fin c → α) :
    List.ofFn (fun r => H ((rowEquiv q s c).symm r)) =
      (List.ofFn fun a => (List.ofFn fun b => (List.ofFn fun t => List.ofFn fun t' => H (a, b, t, t')).flatten).flatten).flatten := by
  have h1 := ofFn_finProd (m := q) (n := s * (c * c)) (fun x => H (x.1, (finProdFinEquiv.symm x.2).1,
    finProdFinEquiv.symm (finProdFinEquiv.symm x.2).2))
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · congr 1
    refine congrArg List.ofFn (funext fun a => ?_)
    have h2 := ofFn_finProd (m := s) (n := c * c) (fun y => H (a, y.1, finProdFinEquiv.symm y.2))
    refine h2.trans ?_
    congr 1
    refine congrArg List.ofFn (funext fun b => ?_)
    exact ofFn_finProd (m := c) (n := c) (fun z => H (a, b, z))

/-- Flat-mapping over a list built from a function is the flattening of the images. -/
theorem flatMap_ofFn {α β : Type} {m : ℕ} (f : Fin m → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-- Flat-mapping over `0, …, n - 1` is the flattening of the images over `Fin n`. -/
theorem flatMap_range {β : Type} (n : ℕ) (g : ℕ → List β) :
    (List.range n).flatMap g = (List.ofFn fun i : Fin n => g i).flatten := by
  rw [List.flatMap_def, map_range_eq_ofFn]

/-- On a core input, the test rows program computes the rows of the test array. -/
theorem testRowsProgram_run' : (testRowsProgram P c).run (coreIn P c Bs tests gram) =
    List.ofFn fun r => List.ofFn (testArr (Bs gram) (testsOf P c Bs tests) r) := by
  rw [testRowsProgram_run, testBlksProgram_run, s1Program_run', getD_encBlks]
  have hR := ofFn_rowEquiv c tests.length (sel₁ (Bs gram)).length (fun x => List.ofFn fun j =>
    testsOf P c Bs tests x.1 ((sel₁ (Bs gram)).get x.2.1) ((sel₁ (Bs gram)).get j) x.2.2.1 x.2.2.2 -
      Bs gram ((sel₁ (Bs gram)).get x.2.1) ((sel₁ (Bs gram)).get j) x.2.2.1 x.2.2.2)
  rw [show (List.ofFn fun r => List.ofFn (testArr (Bs gram) (testsOf P c Bs tests) r)) = _ from hR]
  rw [flatMap_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun a => ?_)
  rw [map_eq_ofFn (sel₁ (Bs gram)) Fin.val, flatMap_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun b => ?_)
  rw [flatMap_range]
  congr 1
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t' => ?_)
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [blkAt_encBlk _ _ _ _ _ (Fin.is_lt _) t.2 (Fin.is_lt _) t'.2,
    blkAt_encBlk _ _ _ _ _ (Fin.is_lt _) t.2 (Fin.is_lt _) t'.2]

/-- Keeping the images of the entries that fail `F` is filtering by the negation of `F` and mapping. -/
theorem filterMap_ite {α β : Type} (l : List α) (F : α → Prop) [DecidablePred F] (f : α → β) :
    l.filterMap (fun k => if F k then none else some (f k)) = (l.filter fun k => ¬ F k).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : F a <;> simp [h, ih]

/-- The marks of the first selection are as many units as the selection has entries. -/
theorem marks_s1 : ((s1Program P c).run (coreIn P c Bs tests gram)).map (fun _ => ()) =
    List.replicate (sel₁ (Bs gram)).length () := by
  rw [s1Program_run']
  simp [Function.comp_def, List.map_const']

/-- On a core input, the kernel matrix program computes the kernel vectors. -/
theorem kmatProgram_run' : (kmatProgram P c).run (coreIn P c Bs tests gram) =
    List.ofFn fun k => List.ofFn (kvec (Bs gram) (testsOf P c Bs tests) k) := by
  classical
  simp only [kmatProgram, Program.comp_run, Program.fanout_run, marksOf_run]
  rw [testRowsProgram_run', marks_s1, kernelBasisProgram_eq, filterMap_ite, map_eq_ofFn]
  rfl

/-- On a core input, the selected trace program computes the trace matrix restricted to the first selection. -/
theorem gtrSP_run' : (gtrSP P c).run (coreIn P c Bs tests gram) =
    List.ofFn fun j => List.ofFn fun j' => gtr (Bs gram) ((sel₁ (Bs gram)).get j) ((sel₁ (Bs gram)).get j') := by
  rw [gtrSP_run, s1Program_run', gtrProgram_run']
  apply List.ext_get (by simp)
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  apply List.ext_get (by simp)
  intro j h3 h4
  simp

/-- On a core input, the trace columns program computes the trace entries between the selected members and all
candidates. -/
theorem gtrColsProgram_run' : (gtrColsProgram P c).run (coreIn P c Bs tests gram) =
    List.ofFn fun α : Fin n => List.ofFn fun j => gtr (Bs gram) ((sel₁ (Bs gram)).get j) α := by
  rw [gtrColsProgram_run, s1Program_run', gtrProgram_run', candIdxProgram_run, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun α => ?_)
  apply List.ext_get (by simp)
  intro j h3 h4
  simp

/-- On a core input, the program `gamProgram` computes the system matrix `gam`. -/
theorem gamProgram_run' : (gamProgram P conj c).run (coreIn P c Bs tests gram) =
    List.ofFn fun k => List.ofFn (gam conj (Bs gram) (testsOf P c Bs tests) k) := by
  simp only [gamProgram, Program.comp_run, Program.fanout_run, kmatProgram_run', gtrSP_run', conjRows_ofFn, rowsDot_ofFn]
  refine congrArg List.ofFn (funext fun k => congrArg List.ofFn (funext fun l => ?_))
  simp only [gam, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

/-- On a core input, the program `rhsP` computes the right-hand sides `rhs`. -/
theorem rhsProgram_run' : (rhsP P conj c).run (coreIn P c Bs tests gram) =
    List.ofFn fun α => List.ofFn (rhs conj (Bs gram) (testsOf P c Bs tests) α) := by
  simp only [rhsP, Program.comp_run, Program.fanout_run, kmatProgram_run', gtrColsProgram_run', conjRows_ofFn, rowsDot_ofFn]
  refine congrArg List.ofFn (funext fun α => congrArg List.ofFn (funext fun k => ?_))
  simp only [rhs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- When the system matrix is invertible, the program `lamP` computes the solutions `lam`. -/
theorem lamProgram_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (lamP P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun α => List.ofFn (lam conj (Bs gram) (testsOf P c Bs tests) α) := by
  simp only [lamP, Program.comp_run, Program.fanout_run, rhsProgram_run', gamProgram_run', attachRetainedToFramedList_run,
    mapFramedList_run, List.map_ofFn]
  refine congrArg List.ofFn (funext fun α => ?_)
  simp only [Function.comp_apply, Program.comp_run, swapProduct_run]
  exact solveSquare_ofFn P (gam conj (Bs gram) (testsOf P c Bs tests)) hΓ
    (rhs conj (Bs gram) (testsOf P c Bs tests) α)

/-- The range `0, …, s - 1` is the list of the values of `Fin s`. -/
theorem range_eq_ofFn (s : ℕ) : List.range s = List.ofFn fun j : Fin s => (j : ℕ) := by
  rw [← List.map_id (List.range s)]
  exact map_range_eq_ofFn s id

/-- When the system matrix is invertible, the coefficient program computes the coefficients `coef`. -/
theorem coefProgram_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (coefProgram P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun α => List.ofFn (coef conj (Bs gram) (testsOf P c Bs tests) α) := by
  simp only [coefProgram, Program.comp_run, Program.fanout_run, kmatProgram_run', rangeLen_run, s1Program_run', List.length_map,
    range_eq_ofFn, transposeBy_ofFn, lamProgram_run' P conj c Bs tests gram hΓ, rowsDot_ofFn]
  rfl

/-- When the system matrix is invertible, the program `hgP` computes the Gram matrix `hgram` of the projected
candidates. -/
theorem hgProgram_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (hgP P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun α => List.ofFn fun β => hgram conj (Bs gram) (testsOf P c Bs tests) α β := by
  simp only [hgP, Program.comp_run, Program.fanout_run, coefProgram_run' P conj c Bs tests gram hΓ, gtrSP_run',
    conjRows_ofFn, rowsDot_ofFn]
  refine congrArg List.ofFn (funext fun α => congrArg List.ofFn (funext fun β => ?_))
  simp only [hgram, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

/-- When the system matrix is invertible, the second selection program computes the second selection. -/
theorem s2Program_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (s2Program P conj c).run (coreIn P c Bs tests gram) = (sel₂ conj (Bs gram) (testsOf P c Bs tests)).map Fin.val := by
  simp only [s2Program, Program.comp_run, Program.fanout_run, marksOf_run, hgProgram_run' P conj c Bs tests gram hΓ]
  have hm : (List.ofFn fun α : Fin n => List.ofFn fun β => hgram conj (Bs gram) (testsOf P c Bs tests) α β).map
      (fun _ => ()) = List.replicate n () := by simp [Function.comp_def, List.ofFn_const]
  rw [hm]
  exact flagIdx_ofFn P (hgram conj (Bs gram) (testsOf P c Bs tests))

/-- When the system matrix is invertible, the program `c2Program` computes the coefficients of the candidates in the second
selection. -/
theorem c2Program_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (c2Program P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun σ => List.ofFn (coef conj (Bs gram) (testsOf P c Bs tests)
        ((sel₂ conj (Bs gram) (testsOf P c Bs tests)).get σ)) := by
  simp only [c2Program, mapOver_run, s2Program_run' P conj c Bs tests gram hΓ, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, coefProgram_run' P conj c Bs tests gram hΓ]
  rw [map_eq_ofFn]
  simp

/-- The nested list of block entries at operator `o` between members of the first selection is the corresponding
matrix of block entries. -/
theorem moList_eq (o : Fin nk) (t t' : Fin c) :
    (((sel₁ (Bs gram)).map Fin.val).map fun j => ((sel₁ (Bs gram)).map Fin.val).map fun j' =>
      blkAt ((List.ofFn fun o => encBlk (Bs o))[o.val]?.getD []) j t j' t') =
    List.ofFn fun j => List.ofFn fun j' => Bs o ((sel₁ (Bs gram)).get j) ((sel₁ (Bs gram)).get j') t t' := by
  rw [getD_encBlks]
  apply List.ext_get (by simp)
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  apply List.ext_get (by simp)
  intro j h3 h4
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact blkAt_encBlk _ _ _ _ _ (Fin.is_lt _) t.2 (Fin.is_lt _) t'.2

/-- When the system matrix is invertible, the output program computes the output blocks of the join. -/
theorem outAllProgram_run' (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (outAllProgram P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun o => List.ofFn fun t : Fin c => List.ofFn fun t' : Fin c =>
        List.ofFn fun σ => List.ofFn fun σ' =>
          outBlocks conj (Bs gram) (testsOf P c Bs tests) (Bs o) σ σ' t t' := by
  simp only [outAllProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, ctProgram, constant_run, blkAtProgram_run, getAt, selectFramedListGetD_run, s1Program_run']
  rw [List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t' => ?_)
  rw [moList_eq P c Bs gram o t t', c2Program_run' P conj c Bs tests gram hΓ, conjRows_ofFn, rowsDot_ofFn, rowsDot_ofFn]
  refine congrArg List.ofFn (funext fun σ => congrArg List.ofFn (funext fun σ' => ?_))
  simp only [outBlocks, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

/-- **The program of the join core computes the tables of the node** (Section 15): on the candidate tables printed
from block tables `Bs`, the program prints, for every key, the blocks `outBlocks` on the family of the node. -/
theorem coreProgram_correct (hΓ : IsUnit (gam conj (Bs gram) (testsOf P c Bs tests)).det) :
    (coreProgram P conj c).run (coreIn P c Bs tests gram) =
      List.ofFn fun o => encBlk (outBlocks conj (Bs gram) (testsOf P c Bs tests) (Bs o)) := by
  rw [coreProgram_run, outAllProgram_run' P conj c Bs tests gram hΓ, c2Program_run' P conj c Bs tests gram hΓ]
  simp only [List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  simp only [encBlk]
  refine congrArg List.ofFn (funext fun σ => congrArg List.ofFn (funext fun t =>
    congrArg List.ofFn (funext fun σ' => congrArg List.ofFn (funext fun t' => ?_))))
  simp [blkAt]

end Stages

end SymPlGH.Evaluation.Odd.Record.JoinProg

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open JoinCore
open scoped BigOperators

variable {d : ℕ} (P : Presentation d) (c : ℕ)

/-- **The candidate block table of the terms of one key**, read from the tables of the two children: at
`α = (a, b)`, `α' = (a', b')` (numbered by `finProdFinEquiv`), the candidate value. -/
def candBlocks {K : Type} [CommRing K] (n₁ n₂ : ℕ) (T₁ T₂ : Tab K) (terms : List Term) :
    Blocks K c (n₁ * n₂) :=
  fun α α' t t' => candValue T₁ T₂ terms (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 t
    (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 t'

/-- The pairs of `0, …, m - 1` with `0, …, n - 1` in lexicographic order are the pairs indexed by `Fin (m * n)`
through the product equivalence. -/
theorem pairs_eq_ofFn (m n : ℕ) :
    ((List.range m).flatMap fun a => (List.range n).map fun b => (a, b)) =
      List.ofFn fun α : Fin (m * n) => (((finProdFinEquiv.symm α).1 : ℕ), ((finProdFinEquiv.symm α).2 : ℕ)) := by
  rw [ofFn_finProd (g := fun x : Fin m × Fin n => ((x.1 : ℕ), (x.2 : ℕ))), flatMap_range]
  congr 1
  refine congrArg List.ofFn (funext fun a => ?_)
  rw [map_range_eq_ofFn]

/-- **The candidate tables of the program** (Lemma 15.24; at a join, tensor the two child matrices and contract the
common indices): with `n₁`, `n₂` members in the first key of each child, the program prints the candidate block tables
of the terms of every key. -/
theorem candProgram_correct (sch : List (List Term)) (T₁ T₂ : Tab P.K) :
    (candProgram P c).run (sch, T₁, T₂) =
      sch.map fun terms => encBlk (candBlocks c (memCount T₁) (memCount T₂) T₁ T₂ terms) := by
  rw [candProgram_run]
  refine List.map_congr_left fun terms _ => ?_
  rw [candBlkProgram_run, pairs_eq_ofFn, List.map_ofFn]
  simp only [encBlk, candBlocks]
  refine congrArg List.ofFn (funext fun α => ?_)
  simp only [Function.comp_apply]
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun α' => ?_)
  simp only [Function.comp_apply]
  rw [map_range_eq_ofFn]

end SymPlGH.Evaluation.Odd.Record.JoinProg
