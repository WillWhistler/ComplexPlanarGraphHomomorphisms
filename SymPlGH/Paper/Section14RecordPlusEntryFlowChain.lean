module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowPaths
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns
public import SymPlGH.Paper.Section14RecordPlusRunsChain

/-!
# The moves of a band of a chain (Section 14.10, Lemmas 14.46 and 14.47; Lemma 14.37)

A letter of the source of an expression reaches the leaf that reads it through its composites (into their first arms)
and its tensor products; entering the first arm of a tensor product `f ⊗ g` it is moved by the top label of `g`, read
from the text tuple, on the sort of its typed letter at its own lift (`flowCL`, `armMove`). The list of these moves
(`srcMoves`: the top label and the typed letter, the outermost first) gives the bijection of the positions by which
the letter is moved (`movesPerm`). The top labels of the list depend only on the leaf that the letter reaches
(`srcMoves_fst_eq`): along a band of a chain of occurrences ((RN3), `ChainStep`), the letters of a block, which pass
together from the target of the first arm of a composite into one leaf of the source of the second, are moved by the
same top labels, each on its own typed letter. The composites of an expression carry these moves for the source of
their second arms, in the order of `compPairs` (`compMoves`, `length_compMoves`); `bandMoves` reads them for a band.
The positions of a letter at the target of a leaf are the positions at the target of the first arm, unmoved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The moves of the input letter `j` of an expression** at the right lift `ρ`, on its way to the leaf that reads it:
for every tensor product `f ⊗ g` into whose first arm it passes, outermost first, the top label of `g` read from the
text tuple `y` and the typed letter of the letter at its own lift (`armMove`). -/
def srcMoves : H → CExpr R₀.signature → ℕ → List (Fin d) → ℕ → List (RT.Perms × Option (Fin RT.letters))
  | ρ, .comp f _, vb, y, j => srcMoves ρ f vb y j
  | ρ, .tensor f g, vb, y, j =>
      if j < inLen ws f then
        (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ,
          (T.word (inLettersC X ws f) (permLift (inProgram f) (permLift (outP g) ρ)))[j]?) ::
          srcMoves (permLift (outP g) ρ) f vb y j
      else srcMoves ρ g (vb + nVars f) y (j - inLen ws f)
  | _, _, _, _, _ => []

/-- **The bijection of the positions of a list of moves**, the first move applied first. -/
def movesPerm : List (RT.Perms × Option (Fin RT.letters)) → Equiv.Perm ℕ
  | [] => 1
  | m :: ms => movesPerm ms * moveAtOpt m.1 m.2

/-- Entering the first arm of a tensor product, a letter is moved by `armMove`. -/
theorem movesPerm_srcMoves_tensor (ρ : H) (f g : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (j : ℕ)
    (hj : j < inLen ws f) :
    movesPerm (srcMoves T code act inProgram outP X ws ρ (.tensor f g) vb y j) =
      movesPerm (srcMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y j) *
        armMove T code act inProgram outP X ws f g ρ y vb j := by
  simp only [srcMoves, hj, ite_true, movesPerm]
  rfl

/-- **The moves carried by the composites of an expression** at the right lift `ρ`, in the order of `compPairs`: for
each composite, the moves of the letters of the source of its second arm. -/
def compMoves : H → CExpr R₀.signature → ℕ → List (Fin d) → List (ℕ → List (RT.Perms × Option (Fin RT.letters)))
  | ρ, .comp f g, vb, y => (fun k => srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k) ::
      (compMoves ρ f vb y ++ compMoves ρ g (vb + nVars f) y)
  | ρ, .tensor f g, vb, y => compMoves (permLift (outP g) ρ) f vb y ++ compMoves ρ g (vb + nVars f) y
  | _, _, _, _ => []

/-- **The moves of a band**: the letter at the place `k` of the source of the second arm of the composite `i` of
`compPairs`, read at the right lift `ρ` of the whole expression. -/
def bandMoves (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ) :
    List (RT.Perms × Option (Fin RT.letters)) :=
  ((compMoves T code act inProgram outP X ws ρ c 0 y).getD i fun _ => []) k

/-- One move list for each composite of `compPairs`. -/
theorem length_compMoves : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (o : ℕ),
    (compMoves T code act inProgram outP X ws ρ c vb y).length = (compPairs ws c o).length
  | ρ, .comp f g, vb, y, o => by
      simp only [compMoves, compPairs, List.length_cons, List.length_append]
      rw [length_compMoves ρ f vb y o, length_compMoves ρ g _ y (o + leafCount f)]
  | ρ, .tensor f g, vb, y, o => by
      simp only [compMoves, compPairs, List.length_append]
      rw [length_compMoves _ f vb y o, length_compMoves ρ g _ y (o + leafCount f)]
  | _, .occ _, _, _, _ => rfl
  | _, .read _, _, _, _ => rfl
  | _, .select _, _, _, _ => rfl
  | _, .identity _, _, _, _ => rfl
  | _, .cup _, _, _, _ => rfl
  | _, .cap _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _ => rfl

/-- **The letters of a block are moved by the same top labels** (Lemma 14.47: the bijection of a band is one
for all the letters of a node): two input letters of an expression read by one leaf pass through the same tensor
products, with the same top labels. -/
theorem srcMoves_fst_eq : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (o j j' : ℕ),
    j < inLen ws c → j' < inLen ws c →
    ((runSrc ws c o)[j]?).map (fun p => p.1.1) = ((runSrc ws c o)[j']?).map (fun p => p.1.1) →
    (srcMoves T code act inProgram outP X ws ρ c vb y j).map Prod.fst =
      (srcMoves T code act inProgram outP X ws ρ c vb y j').map Prod.fst
  | ρ, .comp f _, vb, y, o, j, j', hj, hj', h =>
      srcMoves_fst_eq ρ f vb y o j j' hj hj' h
  | ρ, .tensor f g, vb, y, o, j, j', hj, hj', h => by
      have hlf := length_runSrc (R := R₀) ws f o
      have hlen : inLen ws (CExpr.tensor (S := R₀.signature) f g) = inLen ws f + inLen ws g := rfl
      have hlg := length_runSrc (R := R₀) ws g (o + leafCount f)
      simp only [runSrc] at h
      by_cases h1 : j < inLen ws f <;> by_cases h2 : j' < inLen ws f
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at h
        simp only [srcMoves, h1, h2, ite_true, List.map_cons]
        rw [srcMoves_fst_eq _ f vb y o j j' h1 h2 h]
      · exfalso
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have r1 := runSrc_range (R := R₀) ws f o _ (List.getElem_mem (l := runSrc ws f o) (n := j) (by omega))
        have r2 := runSrc_range (R := R₀) ws g (o + leafCount f) _
          (List.getElem_mem (l := runSrc ws g (o + leafCount f)) (n := j' - (runSrc ws f o).length) (by omega))
        omega
      · exfalso
        rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have r1 := runSrc_range (R := R₀) ws f o _ (List.getElem_mem (l := runSrc ws f o) (n := j') (by omega))
        have r2 := runSrc_range (R := R₀) ws g (o + leafCount f) _
          (List.getElem_mem (l := runSrc ws g (o + leafCount f)) (n := j - (runSrc ws f o).length) (by omega))
        omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlf] at h
        simp only [srcMoves, h1, h2, ite_false]
        exact srcMoves_fst_eq ρ g _ y (o + leafCount f) (j - inLen ws f) (j' - inLen ws f) (by omega) (by omega) h
  | _, .occ _, _, _, _, _, _, _, _, _ => rfl
  | _, .read _, _, _, _, _, _, _, _, _ => rfl
  | _, .select _, _, _, _, _, _, _, _, _ => rfl
  | _, .identity _, _, _, _, _, _, _, _, _ => rfl
  | _, .cup _, _, _, _, _, _, _, _, _ => rfl
  | _, .cap _, _, _, _, _, _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _, _, _, _, _, _ => rfl

end Moves

end SymPlGH.Paper.Section14Record
