module

public import SymPlGH.Paper.Section14PlusSideChainMain

/-!
# The keys of the chain of a side (proof of Lemma 14.36, with Lemma 14.43)

The keys of the chain of a side in the regrouped disc (`rotChainKeys`) at the legs of the node are those of
`chainKeys` (`rotChainKeys_eq_chainKeys`): the reader of the inclusion (renamed to the reader after the first port) and
its list, the seams in their order, and the list of the adjoint of the side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The seam keys from the seam `m + 1` on, for `k` seams. -/
def seamRun (i : ℕ) (s : Bool) (jA jI : ℕ → ℕ) (m k : ℕ) : List PlusVarKey :=
  (List.range k).flatMap fun t => [.rot i (jA (m + 1 + t)) none, .trans i s (m + 1 + t), .rot i (jI (m + 1 + t)) none]

theorem chainKeys_flat (i : ℕ) (s : Bool) (jA jI : ℕ → ℕ) (ja : ℕ) :
    ∀ (D : List (ℕ × Bool)) (m : ℕ) (ι : PlusVarKey), D ≠ [] →
      chainKeys i s jA jI ja m ι D = [.trans i s m, ι] ++ seamRun i s jA jI m (D.length - 1) ++ [.rot i ja none]
  | [], _, _, h => absurd rfl h
  | [_], m, ι, _ => by simp [chainKeys, seamRun]
  | _ :: q' :: L, m, ι, _ => by
      rw [chainKeys, chainKeys_flat i s jA jI ja (q' :: L) (m + 1) _ (List.cons_ne_nil _ _)]
      simp only [seamRun, List.length_cons, Nat.add_sub_cancel, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      simp [Nat.add_assoc, Nat.add_comm 1]
      congr 1
      funext t
      rw [Nat.add_comm 2 t]

theorem range_filter_ne_zero : ∀ n : ℕ, (List.range (n + 1)).filter (· ≠ 0) = (List.range n).map (· + 1)
  | n => by
      rw [List.range_succ_eq_map, List.filter_cons]
      simp [List.filter_map, Function.comp_def]

theorem rotChainKeys_eq {i : ℕ} (hlegs : ∀ j o a, leg i j o a =
      if j < 2 ∧ o = 0 then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false))
    (isR : Bool) (jA jI : Bool → ℕ → ℕ) {sp : RotSide P} {N : ℕ} (hsrc : sp.incl.src = [(N, true)])
    (hitgt : sp.incl.tgt = colourPair Cat sp.side) (hasrc : sp.adj.src = colourPair Cat sp.side) {w : Letter}
    (hatgt : sp.adj.tgt = [w]) {nports n : ℕ} (hnp : 0 < nports) (hn : 0 < n) :
    rotChainKeys leg i isR nports n jA jI (some sp) =
      [.trans i isR 0, .rot i (if isR then 0 else 1) none] ++ seamRun i isR (jA isR) (jI isR) 0 (n - 1) ++
        [.rot i (if isR then 3 else 2) none] := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [rotChainKeys, rotSideInclKeys, rotSideAdjKeys, rotOccKeys]
  rw [hsrc, hitgt, hasrc, hatgt, range_filter_ne_zero]
  cases isR <;> simp [rotLegKeysAt, colourPair, hlegs, plusVarCount, rotInclKey, hnp, seamKeys, seamRun,
    List.flatMap_map, Nat.add_comm 1]


end SymPlGH.Paper.Section14Composite
