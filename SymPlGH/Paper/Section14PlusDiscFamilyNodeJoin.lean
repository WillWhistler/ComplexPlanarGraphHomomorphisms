module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim

/-!
# Joining node simulations at the actual lifts of the arms
-/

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
  {f g f' g' : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 c' y'
local notation "𝐦" => compMoves T code act inProgram outP X ws

private theorem nodeJoin_take {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).take m = (a.drop i).take m := by
  rw [List.take_take, min_eq_left (by omega)]

private theorem nodeJoin_drop {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).drop m = (a.drop (i+m)).take n := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

private theorem nodeJoin_bands {r r' : H} (hf : 𝐍 f f' o o' vb vb' r r')
    (hg : 𝐍 g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ)
    (hi : (compPairs ws f o ++ compPairs ws g (o + leafCount f))[i]? = some (A, B))
    (ha : A[k]? = some a) (hb : B[k]? = some b) (hua : U a) (hub : U b) :
    𝐰 (lm a) (lm b)
      (movesPerm (((𝐦 r f vb y ++ 𝐦 l g (vb + nVars f) y).getD i fun _ => []) k)) := by
  have hlen := length_compMoves T code act inProgram outP X ws r f vb y o
  by_cases h : i < (compPairs ws f o).length
  · rw [List.getElem?_append_left h] at hi
    rw [List.getD_append _ _ _ _ (by omega)]
    exact hf.bands i A B k a b hi ha hb hua hub
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getD_append_right _ _ _ _ (by omega), hlen]
    exact hg.bands _ A B k a b hi ha hb hua hub

private theorem nodeJoin_leaves {r r' : H} (hf : 𝐍 f f' o o' vb vb' r r')
    (hg : 𝐍 g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (st : FlowStep) (x z : ℕ × ℕ) (hs : StepJoins ws passes c st x z)
    (hn : ∀ i k, st ≠ .band i k) (hlo : o ≤ x.1) (hhi : x.1 < o + (leafCount f + leafCount g))
    (hx : U x) (hz : U z) : 𝐰 (lm x) (lm z) 1 := by
  by_cases h : x.1 < o + leafCount f
  · exact hf.leaves st x z hs hn hlo h hx hz
  · exact hg.leaves st x z hs hn (by omega) (by omega) hx hz

/-- A composite adds one band joining the left target to the right source.
Use the actual band in the disc between the two matched boundary letters. -/
theorem NodeSim.wireComp (hf : 𝐍 f f' o o' vb vb' l l')
    (hg : 𝐍 g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (hw : WireBands T code act inProgram outP X ws passes 1 c' y' l' (.comp f' g') o' vb')
    (htwist : permTwist (outP f) (outP g) l = permTwist (outP f') (outP g') l') :
    𝐍 (.comp f g) (.comp f' g') o o' vb vb' l l' where
  src j x hx hu := hf.src j x hx hu
  tgt j x hx hu := hg.tgt j x hx hu
  top := by
    have hgT := hg.top
    simp only [nVars] at hgT
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, nodeJoin_take, nodeJoin_drop,
      htwist, hf.top, hgT]
  bands i A B k a b hi ha hb hua hub := by
    cases i with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.getElem?_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨a', ha', hxa⟩ := hf.tgt k x hx hua
      obtain ⟨b', hb', hbz, hm⟩ := hg.src k z hz hub
      rw [← List.getElem?_map] at ha' hb'
      rw [compMoves, List.getD_cons_zero, hm]
      exact (hxa.trans_one_left (hw.here ha' hb')).trans_one_right hbz
    | succ i =>
      rw [compPairs, List.getElem?_cons_succ] at hi
      rw [compMoves, List.getD_cons_succ]
      exact nodeJoin_bands hf hg i A B k a b hi ha hb hua hub
  leaves := nodeJoin_leaves hf hg

/-- Parallel composition compares the two left arms at their induced right lifts.
The lift of their input letters and the twist on the right top label must match. -/
theorem NodeSim.wireTensor
    (hf : 𝐍 f f' o o' vb vb' (permLift (outP g) l) (permLift (outP g') l'))
    (hg : 𝐍 g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (hletters : inLettersC X ws f = inLettersC X ws f')
    (hout : (outLettersC X ws f).length = (outLettersC X ws f').length)
    (hlift : permLift (inProgram f) (permLift (outP g) l) =
      permLift (inProgram f') (permLift (outP g') l'))
    (htwist : permTwist (inProgram f) (outP f) (permLift (outP g) l) =
      permTwist (inProgram f') (outP f') (permLift (outP g') l')) :
    𝐍 (.tensor f g) (.tensor f' g') o o' vb vb' l l' where
  src j x hx hu := by
    have hin : inLen ws f = inLen ws f' := by
      rw [← length_inLettersC X ws f, ← length_inLettersC X ws f', hletters]
    rw [runSrc] at hx ⊢
    by_cases h : j < inLen ws f
    · have h' : j < inLen ws f' := hin ▸ h
      rw [List.getElem?_append_left (by rwa [length_runSrc])] at hx
      rw [List.getElem?_append_left (by rwa [length_runSrc])]
      obtain ⟨z, hz, hw, hm⟩ := hf.src j x hx hu
      refine ⟨z, hz, hw, ?_⟩
      rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws l f g vb y j h,
        movesPerm_srcMoves_tensor T code act inProgram outP X ws l' f' g' vb' y' j h',
        hm, armMove, armMove, hg.top, hletters, hlift]
    · have h' : ¬ j < inLen ws f' := hin ▸ h
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc] at hx
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc, ← hin]
      obtain ⟨z, hz, hw, hm⟩ := hg.src (j - inLen ws f) x hx hu
      refine ⟨z, hz, hw, ?_⟩
      rw [srcMoves, ite_eq_right h, srcMoves, ite_eq_right h', ← hin]
      exact hm
  tgt j x hx hu := by
    have hlen : (runTgt ws f o).length = (runTgt ws f' o').length := by
      rw [length_runTgt_out X, length_runTgt_out X, hout]
    rw [runTgt] at hx ⊢
    by_cases h : j < (runTgt ws f o).length
    · rw [List.getElem?_append_left h] at hx
      rw [List.getElem?_append_left (by rwa [← hlen])]
      exact hf.tgt j x hx hu
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), ← hlen]
      exact hg.tgt _ x hx hu
  top := by
    have hgT := hg.top
    simp only [nVars] at hgT
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, nodeJoin_take, nodeJoin_drop,
      htwist, hf.top, hgT]
  bands := nodeJoin_bands hf hg
  leaves := nodeJoin_leaves hf hg


end SymPlGH.Paper.Section14Record
