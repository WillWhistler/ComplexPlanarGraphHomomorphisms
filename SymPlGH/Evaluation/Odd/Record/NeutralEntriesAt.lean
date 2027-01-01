module

public import SymPlGH.Evaluation.Odd.Record.NeutralStaticAt
public import SymPlGH.Evaluation.Odd.Record.CombEntries

/-!
# The postorder entries of the neutral combs at a member

Lemma 15.24 (at a leaf the matrix for each pair of boundary indices is stored; the comb of a word).

The comb over a representation of a word over its first `k + 1` letters has the postorder entries: the leaf of the
first letter, then for every further letter its leaf as a right child and the static data of its join
(`PhaseComp.entries_combTreeKR`); it has `2 (k + 1) - 1` nodes (`PhaseComp.size_combTreeKR`). For the static data
`combStaticN` these entries are read from fixed tables (`PhaseComp.combEntriesNOf_eq`): the values of the letters as
first letters (`fvalTabN`) and as right children (`rvalTabN`), the schemes of the two blocks of keys and the test codes
of the two blocks for the class codes; the neutral combs carry no vectors.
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

namespace PhaseComp

/-! ## The entries of a comb over a representation -/

section Entries

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A}
  {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The postorder entries of the comb over a representation** of a word over its first `k + 1` letters: the leaf of
the first letter, then for every further letter its leaf as a right child and the static data of its join. -/
theorem entries_combTreeKR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (x₀ : CVal L) :
    ∀ k, (combTreeKR St a cl (k + 1)).entries x₀ = cleaf (St.fval (a 0) (cl 0)) ::
      (List.range k).flatMap fun j => [cleaf (St.rval (pfx a (j + 1)) (a (j + 1)) (cl (j + 1))),
        ((false, x₀), (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
          (St.vsch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
            (St.tests (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
              St.gram (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))))))]
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, ← List.cons_append, ← entries_combTreeKR St a cl x₀ k]
    simp only [combTreeKR, JVTreeX.entries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]

/-- The comb over a representation of a word over its first `k + 1` letters has `2 (k + 1) - 1` nodes. -/
theorem size_combTreeKR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ∀ k, (combTreeKR St a cl (k + 1)).size + 1 = 2 * (k + 1)
  | 0 => rfl
  | k + 1 => by
    simp only [combTreeKR, JVTreeX.size]
    have := size_combTreeKR St a cl k
    omega

end Entries

/-! ## The entries of the neutral combs read from tables -/

section Static

open VerificationData (classCodes)
open VerShared (testCodesOf)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} (N NR : C.NeutralWire) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K)

/-- **The values of the letters as first letters** of the neutral combs, by piece code. -/
def fvalTabN : List (CVal L) :=
  List.ofFn fun a : Fin V.pieces => combFvalN N NR Xs Pi a

/-- **The values of the letters as right children** in the neutral combs, by piece code. -/
def rvalTabN : List (CVal L) :=
  List.ofFn fun b : Fin V.pieces => combRvalN N NR Xs Pi b

/-- **The postorder entries of the neutral comb** over the pairs `(piece, class code)` of a word, read from the
tables: the first letter, then for every further letter its value as a right child and the static data of its join:
the schemes of the two blocks, no vectors, the test codes of the two blocks, the second shifted past the first. -/
def combEntriesNOf (prs : List (ℕ × ℕ)) : List (CEntry L) :=
  cleaf ((fvalTabN N NR Xs Pi).getD (prs.getD 0 (0, 0)).1 cdflt) ::
    (List.range (prs.length - 1)).flatMap fun j =>
      [cleaf ((rvalTabN N NR Xs Pi).getD (prs.getD (j + 1) (0, 0)).1 cdflt),
        ((false, cdflt), (A.schOfLR (j + 1) 1,
          ([], (V.testCodesOf ((prs.take (j + 2)).map Prod.fst) ((prs.take (j + 2)).map Prod.snd) ++
            (V.testCodesOf ((prs.take (j + 2)).map Prod.fst) ((prs.take (j + 2)).map Prod.snd)).map
              (· + A.codeCount (j + 2)), 0))))]

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The neutral comb of a word for the static data `combStaticN` has the entries read from the tables.** -/
theorem combEntriesNOf_eq (hA : A.Laws) (hN : N.Laws) (hNR : NR.LawsR) (hρ : (neutralRep C).Laws C fun _ => True)
    (hnw : ∀ b, A.nw [b] ≠ []) (code : Cl → ℕ) (hcode : Function.Injective code) (a : ℕ → Fin V.pieces)
    (cl : ℕ → Cl) (k : ℕ) :
    combEntriesNOf N NR Xs Pi ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
      (combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).entries (cdflt (L := L)) := by
  have hE : combEntriesNOf N NR Xs Pi ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
      cleaf (combFvalN N NR Xs Pi (a 0)) ::
        (List.range k).flatMap fun j =>
          [cleaf (combRvalN N NR Xs Pi (a (j + 1))),
            ((false, cdflt), (A.schOfLR (pfx a (j + 1)).length 1,
              ([], (A.testCodesLR (pfx a (j + 2)) (classCodes (clsPfx cl a (j + 2)) code), 0))))] := by
    unfold combEntriesNOf
    have hlen : ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).length = k + 1 := by simp
    have hget : ∀ j < k + 1, ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).getD j (0, 0) =
        ((a j).val, code (cl j)) := fun j hj => CombExt.map_range_getD_lt _ _ hj
    have htake : ∀ n ≤ k + 1, ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))).take n =
        (List.range n).map fun i => ((a i).val, code (cl i)) := fun n hn => CombExt.take_map_range _ hn
    rw [hlen, hget 0 (by omega), Nat.add_sub_cancel]
    congr 1
    · exact congrArg cleaf (CombExt.ofFn_getD_lt (fun a : Fin V.pieces => combFvalN N NR Xs Pi a) cdflt _ (a 0).isLt)
    refine List.flatMap_congr fun j hj => ?_
    have hj : j < k := List.mem_range.1 hj
    rw [hget (j + 1) (by omega), htake (j + 2) (by omega)]
    have hw : ∀ n, ((List.range n).map fun i => ((a i).val, code (cl i))).map Prod.fst = (pfx a n).map Fin.val := by
      intro n
      rw [List.map_map, CombExt.pfx_eq_map_range, List.map_map]
      rfl
    have hc : ∀ n, ((List.range n).map fun i => ((a i).val, code (cl i))).map Prod.snd =
        classCodes (clsPfx cl a n) code := by
      intro n
      rw [List.map_map, CombExt.classCodes_clsPfx]
      rfl
    have hr : (rvalTabN N NR Xs Pi).getD (a (j + 1)).val cdflt = combRvalN N NR Xs Pi (a (j + 1)) :=
      CombExt.ofFn_getD_lt (fun b : Fin V.pieces => combRvalN N NR Xs Pi b) cdflt _ (a (j + 1)).isLt
    have hs : A.schOfLR (j + 1) 1 = A.schOfLR (pfx a (j + 1)).length 1 := by rw [length_pfx]
    have hl : A.codeCount (pfx a (j + 2)).length = A.codeCount (j + 2) := by rw [length_pfx]
    have ht : A.testCodesLR (pfx a (j + 2)) (classCodes (clsPfx cl a (j + 2)) code) =
        V.testCodesOf ((pfx a (j + 2)).map Fin.val) (classCodes (clsPfx cl a (j + 2)) code) ++
          (V.testCodesOf ((pfx a (j + 2)).map Fin.val) (classCodes (clsPfx cl a (j + 2)) code)).map
            (· + A.codeCount (j + 2)) := by
      unfold PhaseAction.testCodesLR
      rw [hl]
    rw [hw, hc, hr, hs, ht]
  exact hE.trans (entries_combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl cdflt k).symm

end Static

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
