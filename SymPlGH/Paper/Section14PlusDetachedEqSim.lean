module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscTSide

/-!
# The two further subtrees at an equality tensor, simulated side by side (Section 14.10, Lemma 14.47)

At an equality tensor of a detached tree the expansion reads `r ⊗ t` after the equality tensor, the written-out disc
`F_r ⊗ (F_t ⊗ E)` after its local tensor, `E` the identity of the empty string. The sources of `r` and `t` are colour
letters, outside the letters `U` that are followed, so the two simulations of the arms give that of the tensor product,
the places of the target of the second arm moved past those of `F_r` (`NodeSimS.tensorColour`).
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
  {f g f' g' E : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)} {σ σf σg : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐒" => NodeSimS T code act inProgram outP X ws passes lm U c c' y y'

private theorem eqS_take {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).take m = (a.drop i).take m := by
  rw [List.take_take, min_eq_left (by omega)]

private theorem eqS_drop {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).drop m = (a.drop (i+m)).take n := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

private theorem eqS_min (a b : ℕ) : min a (a + b) = a := min_eq_left (Nat.le_add_right a b)

/-- **A tensor product whose source letters are not followed**, against `f' ⊗ (g' ⊗ E)` with `E` without variables
and of top label one: the arms simulated up to their cups, the places of the target joined by `σ`. -/
theorem NodeSimS.tensorColour (hact : ∀ t, act t 1 = 1)
    (hf : 𝐒 σf f f' o o' vb vb' (permLift (outP g) l) (permLift (outP (.tensor g' E)) l'))
    (hg : 𝐒 σg g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l
      (permLift (outP E) l'))
    (hsrc : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws (.tensor f g) o)[j]? = some x → ¬ U x.1)
    (hEv : E.varKinds = []) (hEt : ∀ z ρ, topCL code act inProgram outP E z ρ = 1)
    (htwist : permTwist (inProgram f) (outP f) (permLift (outP g) l) =
      permTwist (inProgram f') (outP f') (permLift (outP (.tensor g' E)) l'))
    (hσf : ∀ k < (runTgt ws f o).length, σ k = σf k)
    (hσg : ∀ k, (runTgt ws f o).length ≤ k → σ k = (runTgt ws f' o').length + σg (k - (runTgt ws f o).length)) :
    𝐒 σ (.tensor f g) (.tensor f' (.tensor g' E)) o o' vb vb' l l' where
  src j x hx hu := (hsrc j x hx hu).elim
  tgt k x hx hu := by
    rw [runTgt] at hx
    rw [runTgt]
    by_cases h : k < (runTgt ws f o).length
    · rw [List.getElem?_append_left h] at hx
      obtain ⟨z, hz, hw⟩ := hf.tgt k x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σf k < (runTgt ws f' o').length := by
        rcases hq : (runTgt ws f' o')[σf k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [hσf k h, List.getElem?_append_left hlt]
      exact hz
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨z, hz, hw⟩ := hg.tgt _ x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σg (k - (runTgt ws f o).length) < (runTgt ws g' (o' + leafCount f')).length := by
        rcases hq : (runTgt ws g' (o' + leafCount f'))[σg (k - (runTgt ws f o).length)]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [hσg k (by omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, runTgt,
        List.getElem?_append_left hlt]
      exact hz
  top := by
    have hfT := hf.top
    have hgT := hg.top
    have hE0 : nVars E = 0 := by simp [nVars, hEv]
    simp only [nVars] at hgT hE0
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, eqS_take, eqS_drop, hEv, List.length_nil,
      Nat.add_zero, hEt, hact, mul_one]
    simp only [List.take_take, min_self]
    rw [htwist, hfT, hgT]
  bands := (TSideSim.tensor (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
    (ws := ws) (passes := passes) (lm := lm) (U := U) (cT := c) (cD := c') (yT := y) (yD := y')
    ⟨hf.bands, hf.leaves⟩ ⟨hg.bands, hg.leaves⟩).bands
  leaves := (TSideSim.tensor (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
    (ws := ws) (passes := passes) (lm := lm) (U := U) (cT := c) (cD := c') (yT := y) (yD := y')
    ⟨hf.bands, hf.leaves⟩ ⟨hg.bands, hg.leaves⟩).leaves

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'

/-- **A composite `e ; (f ⊗ g)` whose middle letters are not followed**, against `e' ; (f' ⊗ (g' ⊗ E))`: the first arm
simulated exactly, the arms of the tensor product up to their cups, the places of the target joined by `σ`; the band
between the two arms carries no followed letter, the target letters of `e` not being followed. -/
theorem NodeSimS.compTensorColour {e e' : CExpr R₀.signature} (hact : ∀ t, act t 1 = 1)
    (he : 𝐍 e e' o o' vb vb' l l')
    (hetgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws e o)[k]? = some x → ¬ U x.1)
    (hf : 𝐒 σf f f' (o + leafCount e) (o' + leafCount e') (vb + nVars e) (vb' + nVars e') (permLift (outP g) l)
      (permLift (outP (.tensor g' E)) l'))
    (hg : 𝐒 σg g g' (o + leafCount e + leafCount f) (o' + leafCount e' + leafCount f')
      (vb + nVars e + nVars f) (vb' + nVars e' + nVars f') l (permLift (outP E) l'))
    (hEv : E.varKinds = []) (hEt : ∀ z ρ, topCL code act inProgram outP E z ρ = 1)
    (htwist : permTwist (inProgram f) (outP f) (permLift (outP g) l) =
      permTwist (inProgram f') (outP f') (permLift (outP (.tensor g' E)) l'))
    (htwist' : permTwist (outP e) (outP (.tensor f g)) l = permTwist (outP e') (outP (.tensor f' (.tensor g' E))) l')
    (hσf : ∀ k < (runTgt ws f (o + leafCount e)).length, σ k = σf k)
    (hσg : ∀ k, (runTgt ws f (o + leafCount e)).length ≤ k →
      σ k = (runTgt ws f' (o' + leafCount e')).length + σg (k - (runTgt ws f (o + leafCount e)).length)) :
    𝐒 σ (.comp e (.tensor f g)) (.comp e' (.tensor f' (.tensor g' E))) o o' vb vb' l l' := by
  have hT : TSideSim T code act inProgram outP X ws passes lm U c c' y y' (.comp e (.tensor f g)) o vb l :=
    TSideSim.comp he.toTSide (TSideSim.tensor ⟨hf.bands, hf.leaves⟩ ⟨hg.bands, hg.leaves⟩)
      (fun k a b ha _ hua _ => by
        rw [List.getElem?_map] at ha
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact (hetgt k x hx hua).elim)
  refine ⟨he.src, ?_, ?_, hT.bands, hT.leaves⟩
  · intro k x hx hu
    simp only [runTgt] at hx ⊢
    by_cases h : k < (runTgt ws f (o + leafCount e)).length
    · rw [List.getElem?_append_left h] at hx
      obtain ⟨z, hz, hw⟩ := hf.tgt k x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σf k < (runTgt ws f' (o' + leafCount e')).length := by
        rcases hq : (runTgt ws f' (o' + leafCount e'))[σf k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [hσf k h, List.getElem?_append_left hlt]
      exact hz
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨z, hz, hw⟩ := hg.tgt _ x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σg (k - (runTgt ws f (o + leafCount e)).length) <
          (runTgt ws g' (o' + leafCount e' + leafCount f')).length := by
        rcases hq : (runTgt ws g' (o' + leafCount e' + leafCount f'))[σg (k - (runTgt ws f (o + leafCount e)).length)]?
          with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [hσg k (by omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hlt]
      exact hz
  · have heT := he.top
    have hfT := hf.top
    have hgT := hg.top
    have hE0 : nVars E = 0 := by simp [nVars, hEv]
    simp only [nVars] at hfT hgT hE0
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, eqS_drop, hEv, List.length_nil,
      Nat.add_zero, hEt, hact, mul_one, List.take_take, min_self, Nat.add_assoc, eqS_min] at heT hfT hgT ⊢
    rw [htwist, htwist', heT, hfT, hgT]

end SymPlGH.Paper.Section14Record
