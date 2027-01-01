module

public import SymPlGH.Paper.Section14PlusDetachedEqDup
public import SymPlGH.Paper.Section14PlusDiscNodeStepApply

/-!
# The equality tensor of three legs against its local tensor in the disc (Section 14.10, Lemma 14.47)

The local tensor of an equality tensor of a detached tree in its disc is the equality tensor with the cup of the colour
between its two further legs, beside the dual colour and the loop. Its colour wires carry permutation one, so its top
label is that of the equality tensor (`topCL_eqLam`), and the equality tensor of the expansion is simulated by it
(`nodeSim_eqLam`): no letter of either is followed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐋𝐯" => leavesFrom (Record.plusD Cat K r) 0

/-- The local tensor of an equality tensor in its disc, written out. -/
abbrev eqLam (s : Bool) (dup : CExpr P.R.signature) : CExpr P.R.signature :=
  flatten Cat r.program (.tensor (.ident [Cat.colourLetter s true])
    (.tensor (.atom (dupCupPiece Cat r.program s dup)) (.ident [Cat.colourLetter s false])))

theorem outPC_colW (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {e : CExpr P.R.signature}
    (h : ColW Cat (outLettersC P.X (𝐖) e)) : 𝐎 e = 1 := wordPerm_colW T hσc h

theorem inPC_colW (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {e : CExpr P.R.signature}
    (h : ColW Cat (inLettersC P.X (𝐖) e)) : 𝐈 e = 1 := wordPerm_colW T hσc h

theorem colW_single (s c : Bool) : ColW Cat [P.X.letterOf (Cat.colourLetter s c)] := by
  intro ℓ h; simp at h; exact ⟨s, c, h⟩

theorem colW_colours (s : Bool) (l : List Bool) : ColW Cat (l.map fun c => P.X.letterOf (Cat.colourLetter s c)) := by
  intro ℓ h; obtain ⟨c, -, rfl⟩ := List.mem_map.mp h; exact ⟨s, c, rfl⟩

theorem portWordAt_colourPortD (s c : Bool) :
    portWordAt (𝐖) (Cat.colourPort r.program s c) = [Cat.colourLetter s c] :=
  portWordAt_leafAddrD (Cat.colourLetter_mem s c)

theorem dualWord_colour (s : Bool) : WordNode.dualWord [Cat.colourLetter s false] = [Cat.colourLetter s true] := by
  simp [WordNode.dualWord, PlusCatalogue.colourLetter]

/-- **The top label of the local tensor of an equality tensor is that of the equality tensor.** -/
theorem topCL_eqLam (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {i j : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup) (y : List (Fin d)) (ρ : H) :
    topCL code act 𝐈 𝐎 (eqLam (Cat := Cat) (r := r) s dup) y ρ = topCL code act 𝐈 𝐎 dup (y.take (nVars dup)) ρ := by
  have hl := legLetters_stdLegS (Cat := Cat) (ws := r.program) (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i
  have hout : 𝐎 dup = 1 := outPC_colW hσc (by
    rw [occAt_out hl (listed_colour2 s false false) hdup]; exact colW_colours s [false, false])
  have hidc : ∀ c, 𝐎 (.identity (Cat.colourPort r.program s c)) = 1 := fun c =>
    outPC_colW hσc (by simp only [outLettersC, portWordAt_colourPortD]; exact colW_single s c)
  have hidi : ∀ c, 𝐈 (.identity (Cat.colourPort r.program s c)) = 1 := fun c =>
    inPC_colW hσc (by simp only [inLettersC, portWordAt_colourPortD]; exact colW_single s c)
  have hcup : 𝐎 (.cup (Cat.colourPort r.program s false)) = 1 := outPC_colW hσc (by
    simp only [outLettersC, portWordAt_colourPortD, dualWord_colour, List.singleton_append]
    exact colW_colours s [false, true])
  have hB : 𝐎 (.tensor (.identity (Cat.colourPort r.program s false))
      (.tensor (.cup (Cat.colourPort r.program s false)) (.identity (Cat.colourPort r.program s false)))) = 1 := by
    rw [outPC_tensor, outPC_tensor, hidc, hcup]; simp
  have hnd : nVars (.tensor (.identity (Cat.colourPort r.program s false))
      (.tensor (.cup (Cat.colourPort r.program s false)) (.identity (Cat.colourPort r.program s false))) :
      CExpr P.R.signature) = 0 := rfl
  simp only [eqLam, flatten, dupCupPiece, Section14Composite.leafPorts, List.map_cons, List.map_nil,
    PlusCatalogue.idPorts]
  change topCL code act 𝐈 𝐎 (.tensor (.identity (Cat.colourPort r.program s true))
      (.tensor (.comp dup (.tensor (.identity (Cat.colourPort r.program s false))
        (.tensor (.cup (Cat.colourPort r.program s false)) (.identity (Cat.colourPort r.program s false)))))
      (.identity (Cat.colourPort r.program s false)))) y ρ = _
  simp only [topCL, hact, one_mul, mul_one, permTwist, permLift, hidc, hidi, hout, hB, inv_one, one_mul,
    inv_mul_cancel, hone]
  simp [nVars, CExpr.varKinds, List.take_take]

theorem varKinds_eqLam (s : Bool) (dup : CExpr P.R.signature) :
    (eqLam (Cat := Cat) (r := r) s dup).varKinds = dup.varKinds := by
  simp [eqLam, flatten, dupCupPiece, Section14Composite.leafPorts, PlusCatalogue.idPorts, CExpr.varKinds]

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cD : CExpr P.R.signature} {yT yD : List (Fin d)}

/-- **The equality tensor of the expansion simulated by its local tensor in the disc**, at equal right lifts and
agreeing variables. -/
theorem nodeSim_eqLam (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i j : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup)
    {oT oD iT vbT vbD : ℕ} {l : H} (ht : PosAt (Record.plusD Cat K r) dup oT iT vbT)
    (hseg : (yT.drop vbT).take (nVars dup) = (yD.drop vbD).take (nVars dup)) :
    NodeSim T code act 𝐈 𝐎 P.X (𝐖) passes lm U (Record.plusD Cat K r) cD yT yD dup
      (eqLam (Cat := Cat) (r := r) s dup) oT oD vbT vbD l l := by
  obtain ⟨hs, htg⟩ := dup_srcTgt_notU hU hdup ht
  refine NodeSim.ofTSide (tside_dup hU hdup ht) (fun j' x hx hu => (hs j' x hx hu).elim)
    (fun k' x hx hu => (htg k' x hx hu).elim) ?_
  rw [topCL_eqLam hact hone hσc hdup, varKinds_eqLam, List.take_take, min_self]
  exact congrArg (fun z => topCL code act 𝐈 𝐎 dup z l) hseg

/-- **The output permutation of the local tensor of an equality tensor is one.** -/
theorem outPC_eqLam (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {s : Bool}
    (dup : CExpr P.R.signature) :
    𝐎 (eqLam (Cat := Cat) (r := r) s dup) = 1 := by
  have hidc : ∀ c, 𝐎 (.identity (Cat.colourPort r.program s c)) = 1 := fun c =>
    outPC_colW hσc (by simp only [outLettersC, portWordAt_colourPortD]; exact colW_single s c)
  have hcup : 𝐎 (.cup (Cat.colourPort r.program s false)) = 1 := outPC_colW hσc (by
    simp only [outLettersC, portWordAt_colourPortD, dualWord_colour, List.singleton_append]
    exact colW_colours s [false, true])
  simp only [eqLam, flatten, dupCupPiece, Section14Composite.leafPorts, List.map_cons, List.map_nil,
    PlusCatalogue.idPorts]
  change 𝐎 (.tensor (.identity (Cat.colourPort r.program s true))
      (.tensor (.comp dup (.tensor (.identity (Cat.colourPort r.program s false))
        (.tensor (.cup (Cat.colourPort r.program s false)) (.identity (Cat.colourPort r.program s false)))))
      (.identity (Cat.colourPort r.program s false)))) = 1
  rw [outPC_tensor, outPC_tensor, outPC_comp, outPC_tensor, outPC_tensor, hidc, hidc, hcup]
  simp

end SymPlGH.Paper.Section14Record
