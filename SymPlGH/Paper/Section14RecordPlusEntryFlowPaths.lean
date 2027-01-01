module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowValues
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTargets

/-!
# The flow of the turn slots along paths of the strand graph (Section 14.10, Lemma 14.46;
Lemma 14.37)

A path of the strand graph of a closed compressed expression from a text variable to a turn coordinate is a list of
links of `strandSteps`, each taken in one direction (`FlowPathOK`). Along a framed link `((a, α), (b, β))` the value
moves by `β⁻¹ α` from `a` to `b` and by `α⁻¹ β` from `b` to `a` (`linkPerm`); along a path by the product
(`flowTransport`). For a family `P` of such paths, one per turn coordinate (`FlowPathsOK`), the turn tuple
`flowTurnsF P y` names at every turn coordinate the slot of the text variable at the start of its path, moved along
the path. At a reading compatible at a right lift every framed link holds (`flowValL_of_hyps`), so every compatible
turn tuple is `flowTurnsF P y` (`eq_flowTurnsF`); hence `flowTurnsF P` is the flow of the turn slots
(`flowTurns_of_paths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Paths of links -/

/-- **A path of links** of the list `S` from `a` to `b`: each entry is the index of a link of `S` and its direction,
`true` from its first end to its second, `false` from its second end to its first. -/
def FlowPathOK (S : List (PosSrc × PosSrc)) : PosSrc → List (ℕ × Bool) → PosSrc → Prop
  | a, [], b => a = b
  | a, (i, dir) :: rest, b => ∃ p, S[i]? = some p ∧
      if dir then p.1 = a ∧ FlowPathOK S p.2 rest b else p.2 = a ∧ FlowPathOK S p.1 rest b

/-- **The move of a value along a framed link** `((a, α), (b, β))`, which asks `α (val a) = β (val b)`: `β⁻¹ α` from
`a` to `b`, `α⁻¹ β` from `b` to `a`. -/
def linkPerm (l : FOrig × FOrig) (dir : Bool) : Equiv.Perm ℕ :=
  if dir then l.2.2⁻¹ * l.1.2 else l.1.2⁻¹ * l.2.2

/-- **The move of a value along a path** of framed links: the product of the moves of its links, the first link
applied first. -/
def flowTransport (Ls : List (FOrig × FOrig)) : List (ℕ × Bool) → Equiv.Perm ℕ
  | [] => 1
  | (i, dir) :: rest => flowTransport Ls rest * linkPerm (Ls.getD i (FOrig.dflt, FOrig.dflt)) dir

/-- **The value at the end of a path is the value at its start moved along the path**, when every framed link holds. -/
theorem val_of_flowPath {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (y t : List (Fin d))
    (σ : SelWord R) (Ls : List (FOrig × FOrig)) (S : List (PosSrc × PosSrc))
    (hS : Ls.map (fun p => (p.1.1, p.2.1)) = S) (hL : ∀ p ∈ Ls, FOrig.val y t σ p.1 = FOrig.val y t σ p.2) :
    ∀ (path : List (ℕ × Bool)) (a b : PosSrc), FlowPathOK S a path b →
      b.val y t σ = flowTransport Ls path (a.val y t σ)
  | [], a, b, h => by
      have h' : a = b := h
      subst h'
      rfl
  | (i, dir) :: rest, a, b, h => by
      obtain ⟨p, hp, hd⟩ := h
      rw [← hS, List.getElem?_map] at hp
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hp
      have hg : Ls.getD i (FOrig.dflt, FOrig.dflt) = l := by
        rw [List.getD_eq_getElem?_getD, hl]; rfl
      have e := hL l (List.mem_of_getElem? hl)
      change l.1.2 (l.1.1.val y t σ) = l.2.2 (l.2.1.val y t σ) at e
      show b.val y t σ = (flowTransport Ls rest) (linkPerm (Ls.getD i (FOrig.dflt, FOrig.dflt)) dir (a.val y t σ))
      rw [hg]
      cases dir with
      | true =>
          obtain ⟨h1, h2⟩ := hd
          simp only at h1
          subst h1
          rw [val_of_flowPath y t σ Ls S hS hL rest _ b h2]
          congr 1
          simp only [linkPerm, ite_true, Equiv.Perm.mul_apply, e]
          exact (Equiv.symm_apply_apply _ _).symm
      | false =>
          obtain ⟨h1, h2⟩ := hd
          simp only at h1
          subst h1
          rw [val_of_flowPath y t σ Ls S hS hL rest _ b h2]
          congr 1
          simp only [linkPerm, Bool.false_eq_true, ite_false, Equiv.Perm.mul_apply, ← e]
          exact (Equiv.symm_apply_apply _ _).symm

/-! ## The flow of the turn slots -/

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The turn tuple of a family of paths** at the right lift `ρ` and the text tuple `y`: at the turn coordinate `k`,
whose path `(P k).2` starts at the text variable `(P k).1`, the slot of that variable moved along the path. -/
def flowTurnsF (ρ : H) (c : CExpr R₀.signature) (P : ℕ → ℕ × List (ℕ × Bool)) (y : List (Fin d)) : List (Fin d) :=
  if hd : 0 < d then
    (List.range (nTurns X ws letterCup c)).map fun k =>
      ⟨flowTransport (stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c 0 0 y) (P k).2
        (slotVal y (P k).1) % d, Nat.mod_lt _ hd⟩
  else []

/-- **A family of paths of the turn coordinates**: for every turn coordinate `k`, `(P k).2` is a path of the strand
graph from the text variable `(P k).1` to `k`. -/
def FlowPathsOK (c : CExpr R₀.signature) (P : ℕ → ℕ × List (ℕ × Bool)) : Prop :=
  ∀ k < nTurns X ws letterCup c,
    FlowPathOK (strandSteps X ws letterCup carries tabOrig tabSteps c 0 0) (.var (P k).1) (P k).2 (.turn k)

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps}

/-- **Every compatible turn tuple is the flow of the paths**: at a text tuple in range and a turn tuple compatible
with it at the right lift `ρ`, the turn tuple is `flowTurnsF P y`. -/
theorem eq_flowTurnsF (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hT : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hin : inLettersC X ws c = []) (ρ : H) (P : ℕ → ℕ × List (ℕ × Bool))
    (hP : FlowPathsOK X ws letterCup carries tabOrig tabSteps c P) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    flowTurnsF T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c P y = t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsF]
    · exact a.elim0
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, show nTurns X ws letterCup c = t.length from ht.symm, List.take_length]
  have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t
      [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht]; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hc
  have V := flowValL_of_hyps couponLettersL y t c ρ 0 0 [] htyp hT hH
  have hS := fst_stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c 0 0 y
  have hlen : nTurns X ws letterCup c = t.length := ht.symm
  simp only [flowTurnsF, hd, ↓reduceDIte]
  refine List.ext_get (by rw [List.length_map, List.length_range, hlen]) fun k h₁ h₂ => Fin.ext ?_
  have hk : k < nTurns X ws letterCup c := by simpa using h₁
  have e := val_of_flowPath (R := R₀) y t [] _ _ hS V.2.2 (P k).2 _ _ (hP k hk)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have hv : PosSrc.val (R := R₀) y t [] (.turn k) = (t[k]).val := by
    simp [PosSrc.val, slotVal, List.getElem?_eq_getElem h₂]
  rw [hv] at e
  change _ = flowTransport _ (P k).2 (slotVal y (P k).1) at e
  rw [← e]
  exact Nat.mod_eq_of_lt (t[k]).isLt

/-- **The flow of the turn slots along a family of paths** (Lemma 14.46): for a closed compressed
expression typed by letters whose tables have their values at every lift, and a family of paths of the strand graph
from text variables to its turn coordinates, the turn tuple `flowTurnsF P y` is compatible at the right lift `ρ` with
every text tuple `y` in range of `Z_*`. -/
theorem flowTurns_of_paths (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hT : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hin : inLettersC X ws c = []) (ρ : H) (P : ℕ → ℕ × List (ℕ × Bool))
    (hP : FlowPathsOK X ws letterCup carries tabOrig tabSteps c P) :
    FlowTurns T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (flowTurnsF T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c P) ρ c := by
  intro y hy ⟨t, ht, hc⟩
  rw [eq_flowTurnsF couponLettersL c htyp hT hin ρ P hP y t hy ht hc]
  exact hc

end Turns

end SymPlGH.Paper.Section14Record
