module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeJoin
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves

/-! Regrouping a composite with trailing identities in the text and the previous disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {f g f' : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'

/-- If the last arm is an identity on the front, its letters at the target map to the
previous disc's target. The first arm's target paths then implement the new band. -/
theorem NodeSim.wireTrailing {i : ℕ} (hf : 𝐍 f f' o o' vb vb' l l')
    (ht : PosAt c (.comp f g) o i vb)
    (hact : ∀ t, act t 1 = 1) (hact1 : ∀ a, act 1 a = a)
    (hout : outP f = outP g)
    (hfree : OccFree g = true)
    (hp : compPairs ws g (o + leafCount f) = [])
    (hr : runSrc ws g (o + leafCount f) = runTgt ws g (o + leafCount f))
    (hno : ∀ e ∈ leavesFrom g (o + leafCount f), (∀ a s t, e.2 ≠ .table a s t) ∧
      (∀ a, e.2 ≠ .read a) ∧ (∀ a, e.2 ≠ .select [a]))
    (hmap : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws g (o + leafCount f))[k]? = some x →
      U x.1 → ((runTgt ws f' o')[k]?).map Prod.fst = some (lm x.1)) :
    𝐍 (.comp f g) f' o o' vb vb' l l' where
  src j x hx hu := hf.src j x hx hu
  tgt k x hx hu := ⟨lm x.1, hmap k x hx hu, WireMove.refl _⟩
  top := by
    rw [topCL_comp_free_right code act inProgram outP hact1 hact f g hfree hout]
    simp only [nVars, CExpr.varKinds, List.length_append, List.take_take, min_eq_left (Nat.le_add_right _ _)]
    exact hf.top
  bands j A B k a b hi ha hb hua hub := by
    cases j with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.getElem?_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [hr] at hz
      obtain ⟨a', ha', hxa⟩ := hf.tgt k x hx hua
      have he : a' = lm z.1 := Option.some.inj (ha'.symm.trans (hmap k z hz hub))
      rw [compMoves, List.getD_cons_zero, movesPerm_srcMoves_occFree T code act inProgram outP X ws
        hact g hfree, ← he]
      exact hxa
    | succ j =>
      rw [compPairs, List.getElem?_cons_succ, hp, List.append_nil] at hi
      have hj := (List.getElem?_eq_some_iff.mp hi).1
      have hlen := length_compMoves T code act inProgram outP X ws l f vb y o
      rw [compMoves, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]
      exact hf.bands j A B k a b hi ha hb hua hub
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h hx hz
    · rw [leafCount] at hhi
      exact False.elim (noLeafStepAt (R₀ := R₀) ht.compR hno hs hn (by omega) (by omega))


end SymPlGH.Paper.Section14Record
