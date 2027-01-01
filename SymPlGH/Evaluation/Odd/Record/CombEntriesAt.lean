module

public import SymPlGH.Evaluation.Odd.Record.CombStaticAt
public import SymPlGH.Evaluation.Odd.Record.CombEntries

/-!
# The postorder entries of the comb of a word at the members of a family

The proof of Lemma 15.24 (at a leaf the matrix for each pair of boundary
indices is stored; the comb of a word and its vector track), Lemma 15.17.

The comb of a word over its first `k + 1` letters for static data at a member of a family has the postorder entries:
the leaf of the first letter, then for every further letter the leaf of the letter as a right child and the static
data of its join (`entries_combTreeK`). For the static data `combStaticAt` these entries are read from fixed tables
(`combEntriesAtOf_eq`): the values of the first letters without labels (`fvalTabAt`), with the rows of the labels over
the coefficient tables of the family of the first letter (`fvalLabsAt`, `combFvalAt_tab`); the values of the letters
as right children at every member code, and at the code `M` of no member those at `i₀` (`rvalTabAt`), at the code of
the member reached along the word before the letter, read from the code of `i₀` (`memFold`, which is `M` where `i₀`
reaches no member: the static data then reads the letter at `i₀` itself); the templates of the vector schemes with the
rows of the labels; the schemes of the keys and the test codes of the class codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open CombExt (pfx clsPfx length_pfx)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

/-! ## The entries of a comb -/

section Entries

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type}
  [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The postorder entries of the comb of a word** over its first `k + 1` letters: the leaf of the first letter, then
for every further letter its leaf as a right child and the static data of its join. -/
theorem entries_combTreeK (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (x₀ : CVal L) : ∀ k,
    (combTreeK St a cl (k + 1)).entries x₀ = cleaf (St.fval (a 0) (cl 0)) ::
      (List.range k).flatMap fun j => [cleaf (St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))),
        ((false, x₀), (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
          (St.vsch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
            (St.tests (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
              St.gram (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))))))]
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, ← List.cons_append, ← entries_combTreeK St a cl x₀ k]
    simp only [combTreeK, JVTreeX.entries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]

end Entries

/-! ## The entries of the combs of the static data `combStaticAt` -/

section Static

open VerificationData (coefTab applyRows classCodes)
open VerShared (vTab_combVops_one vTab_combVops_of_one_lt combVsch_eq testCodesOf)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)

/-- The family of the first letter `a` at the member `i₀`: all its labels at the corner of the piece. -/
abbrev firstFamAt (a : Fin V.pieces) :
    Fin (V.leafAllLabels [a]).length → Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × Unit) L.K :=
  PhaseComp.labelFamily [a] ((F.F i₀).pieceClassCorner [a]) (V.leafAllLabels [a])

/-- **The values of the first letters** at the member `i₀`, without labels. -/
def fvalTabAt : List (CVal L) :=
  List.ofFn fun a : Fin V.pieces => combFvalAt Wa F Xs Pi [] 1 i₀ a

/-- The coefficient tables of the first letters of a word of length one. -/
def vt1TabAt : List (List (List (List (List (List L.K))))) :=
  List.ofFn fun a : Fin V.pieces => [coefTab R (firstFamAt F i₀ a) (V.posVec [a]) (V.posDimU [a])]

/-- The coefficient tables of the first letters of a longer word, one for each `R`-line matrix of the track. -/
def vtnTabAt : List (List (List (List (List (List L.K))))) :=
  List.ofFn fun a : Fin V.pieces => ([1] ++ lineUnits R).map fun G => coefTab R (firstFamAt F i₀ a)
    (fun q => R.lineInsert (W := WordIdx R.letterDim ([a].map V.base)) G * V.posVec [a] q) (V.posDimU [a])

/-- **The values of the letters as right children** at every member code, then, at the code `M` of no member, at
`i₀`. -/
def rvalTabAt : List (List (CVal L)) :=
  (List.ofFn fun m : Fin M => List.ofFn fun b : Fin V.pieces => combRvalAt Wa F Xs Pi (eι.symm m) b) ++
    [List.ofFn fun b : Fin V.pieces => combRvalAt Wa F Xs Pi i₀ b]

/-- **The letter table at the code of the member reached along a word** is the value of the letter at the member
reached, `i₀` itself where `i₀` reaches no member. -/
theorem rvalTabAt_memFold (hF : F.Laws) (W : List (Fin V.pieces)) (b : Fin V.pieces) :
    ((rvalTabAt Wa F Xs Pi eι i₀).getD (F.memFold eι (eι i₀).val (W.map Fin.val)) []).getD b.val cdflt =
      combRvalAt Wa F Xs Pi (F.nextMember i₀ W) b := by
  unfold rvalTabAt
  cases h : F.trm i₀ W with
  | none =>
    have hn : F.nextMember i₀ W = i₀ := by
      unfold PhaseFamily.nextMember
      rw [h]
      rfl
    rw [memFold_none eι hF i₀ W h, hn, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]),
      List.length_ofFn, Nat.sub_self, List.getD_cons_zero, CombExt.ofFn_getD_lt _ _ _ b.isLt]
  | some j =>
    have hs : (F.trm i₀ W).isSome := by rw [h]; rfl
    rw [memFold_code eι hF i₀ W hs, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact (eι _).isLt),
      CombExt.ofFn_getD_lt _ _ _ (eι _).isLt, CombExt.ofFn_getD_lt _ _ _ b.isLt]
    simp only [Fin.eta, Equiv.symm_apply_apply]

/-- **The value of the first letter of code `a₀`** with the labels `labs`, for a word of length `N`: the tables, labels
and record without labels, and the vector table of the rows of the labels over the coefficient tables. -/
def fvalLabsAt (a₀ : ℕ) (labs : List (List (ℕ × ℕ))) (N : ℕ) : CVal L :=
  ((((fvalTabAt Wa F Xs Pi i₀).getD a₀ cdflt).1.1,
    (LeafProg.vtabProgram L).run (labs.map fun ℓ => V.rowOf a₀ ℓ 0,
      if N = 1 then (vt1TabAt F i₀).getD a₀ [] else (vtnTabAt F i₀).getD a₀ []),
    ((fvalTabAt Wa F Xs Pi i₀).getD a₀ cdflt).1.2.2), ((fvalTabAt Wa F Xs Pi i₀).getD a₀ cdflt).2)

/-- **The value of the first letter is read from the tables.** -/
theorem combFvalAt_tab (a : Fin V.pieces) (labs : List (List (ℕ × ℕ))) {N : ℕ} (hN : 1 ≤ N) :
    combFvalAt Wa F Xs Pi labs N i₀ a = fvalLabsAt Wa F Xs Pi i₀ a.val labs N := by
  have e : combFvalAt Wa F Xs Pi labs N i₀ a = (((combFvalAt Wa F Xs Pi [] 1 i₀ a).1.1,
      vTab R (firstFamAt F i₀ a) (V.combVops labs N [a]), (combFvalAt Wa F Xs Pi [] 1 i₀ a).1.2.2),
      (combFvalAt Wa F Xs Pi [] 1 i₀ a).2) := rfl
  rw [e]
  unfold fvalLabsAt fvalTabAt vt1TabAt vtnTabAt
  rw [CombExt.ofFn_getD_lt _ _ a.val a.isLt, CombExt.ofFn_getD_lt _ _ a.val a.isLt,
    CombExt.ofFn_getD_lt _ _ a.val a.isLt]
  simp only [Fin.eta]
  by_cases h1 : N = 1
  · subst h1
    rw [ite_eq_left rfl, vTab_combVops_one]
  · rw [ite_eq_right h1, vTab_combVops_of_one_lt a _ labs (by omega)]

/-- **The postorder entries of the comb of the static data `combStaticAt`** over the pairs `(piece, class code)` of a
word and its labels, read from the tables: the first letter, then for every further letter its value as a right child
at the member code reached along the word before it, and the static data of its join. -/
def combEntriesAtOf (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) : List (CEntry L) :=
  cleaf (fvalLabsAt Wa F Xs Pi i₀ (prs.getD 0 (0, 0)).1 labs prs.length) ::
    (List.range (prs.length - 1)).flatMap fun j =>
      [cleaf (((rvalTabAt Wa F Xs Pi eι i₀).getD
          (F.memFold eι (eι i₀).val ((prs.take (j + 1)).map Prod.fst)) []).getD (prs.getD (j + 1) (0, 0)).1 cdflt),
        ((false, cdflt), (A.schOf (j + 1) 1,
          (applyRows (labs.map fun ℓ => V.rowOf (prs.getD (j + 1) (0, 0)).1 ℓ (j + 1))
            (if j + 2 = prs.length then ((V.vschTab).getD (prs.getD (j + 1) (0, 0)).1 []).take 1
              else (V.vschTab).getD (prs.getD (j + 1) (0, 0)).1 []),
            (V.testCodesOf ((prs.take (j + 2)).map Prod.fst) ((prs.take (j + 2)).map Prod.snd), 0))))]

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The comb of a word for the static data `combStaticAt` has the entries read from the tables**, for at most one
label. -/
theorem combEntriesAtOf_eq (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code)
    (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))) (hl : labs.length ≤ 1) :
    combEntriesAtOf Wa F Xs Pi eι i₀ ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) labs =
      (combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl (k + 1)).entries
        (cdflt (L := L)) := by
  have hE : combEntriesAtOf Wa F Xs Pi eι i₀ ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) labs =
      cleaf (combFvalAt Wa F Xs Pi labs (k + 1) i₀ (a 0)) ::
        (List.range k).flatMap fun j =>
          [cleaf (combRvalAt Wa F Xs Pi (F.nextMember i₀ (pfx a (j + 1))) (a (j + 1))),
            ((false, cdflt), (A.schOf (pfx a (j + 1)).length 1,
              (V.combVsch labs (k + 1) (pfx a (j + 1)) (a (j + 1)),
                (V.testCodesOf ((pfx a (j + 2)).map Fin.val) (classCodes (clsPfx cl a (j + 2)) code), 0))))] := by
    unfold combEntriesAtOf
    have hlen : ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).length = k + 1 := by simp
    have hget : ∀ j < k + 1, ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).getD j (0, 0) =
        ((a j).val, code (cl j)) := fun j hj => CombExt.map_range_getD_lt _ _ hj
    have htake : ∀ n ≤ k + 1, ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).take n =
        (List.range n).map fun i => ((a i).val, code (cl i)) := fun n hn => CombExt.take_map_range _ hn
    rw [hlen, hget 0 (by omega), Nat.add_sub_cancel]
    congr 1
    · exact congrArg cleaf (combFvalAt_tab Wa F Xs Pi i₀ (a 0) labs (by omega)).symm
    refine List.flatMap_congr fun j hj => ?_
    have hj : j < k := List.mem_range.1 hj
    rw [hget (j + 1) (by omega), htake (j + 1) (by omega), htake (j + 2) (by omega)]
    have hw : ∀ n, ((List.range n).map fun i => ((a i).val, code (cl i))).map Prod.fst = (pfx a n).map Fin.val := by
      intro n
      rw [List.map_map, CombExt.pfx_eq_map_range, List.map_map]
      rfl
    have hc : ∀ n, ((List.range n).map fun i => ((a i).val, code (cl i))).map Prod.snd =
        classCodes (clsPfx cl a n) code := by
      intro n
      rw [List.map_map, CombExt.classCodes_clsPfx]
      rfl
    have hr := rvalTabAt_memFold Wa F Xs Pi eι i₀ hF (pfx a (j + 1)) (a (j + 1))
    have hv : V.combVsch labs (k + 1) (pfx a (j + 1)) (a (j + 1)) =
        applyRows (labs.map fun ℓ => V.rowOf (a (j + 1)).val ℓ (j + 1))
          (if j + 2 = k + 1 then ((V.vschTab).getD (a (j + 1)).val []).take 1
            else (V.vschTab).getD (a (j + 1)).val []) := by
      rw [combVsch_eq labs hl (k + 1) (pfx a (j + 1)) (a (j + 1)) (by rw [length_pfx]; omega), length_pfx]
      unfold VerShared.vschTab
      rw [CombExt.ofFn_getD_lt _ _ _ (a (j + 1)).isLt]
    have hs : A.schOf (j + 1) 1 = A.schOf (pfx a (j + 1)).length 1 := by rw [length_pfx]
    rw [hw, hw, hc, hr, ← hv, hs]
  exact hE.trans (entries_combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl
    cdflt k).symm

end Static

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
