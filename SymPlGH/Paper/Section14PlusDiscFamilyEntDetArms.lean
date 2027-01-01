module

public import SymPlGH.Paper.Section14PlusDetachedCrossLevels
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupSlot
public import SymPlGH.Paper.Section14PlusDiscFamilyEntLeftSlot

/-!
# Typed arm entries of a detached crossing

The left identity is read at the lift past the whole written disc. Passing
the head block then gives exactly the analogous lift at the next level.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {cD : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐈𝐧" => inPC T P.X 𝐖
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐄" => LeafEntry T 𝐈𝐧 𝐎 P.X 𝐖 1 cD 0
local notation "𝐰𝐩" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐰" w:arg l:arg => T.word (List.map P.X.letterOf w) l
local notation "𝐐" => blocksW Cat ws rs
local notation "𝐗" => Cat.pws ws [blockPort Cat ws r]
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s))
local notation "𝐜𝐮" => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐜𝐡" => flatten Cat ws (chiTerm Cat ws s [blockPort Cat ws r])
local notation "𝐢₁" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐢₂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐗))
local notation "𝐁" => compressedBase (𝐅 F) Wp oF + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) +
  leafCount (CExpr.tensor 𝐜𝐡 𝐢₂)

private theorem detArm_head (T : LiftedLetters RT P.R.letters H) (X Q : Word) (l : H)
    {j : ℕ} (hj : j < X.length) :
    (𝐰 (X ++ Q) l)[j]? = (𝐰 X l)[j]? := by
  rw [List.map_append, LiftedLetters.word_append, List.getElem?_append_left]
  simpa only [LiftedLetters.length_word, List.length_map] using hj

private theorem detArm_tail (T : LiftedLetters RT P.R.letters H) (X Q : Word) (l : H) (j : ℕ) :
    (𝐰 (X ++ Q) l)[X.length + j]? = (𝐰 Q (𝐰𝐩 X * l))[j]? := by
  rw [List.map_append, LiftedLetters.word_append,
    List.getElem?_append_right (by simp [LiftedLetters.length_word])]
  simp only [LiftedLetters.length_word, List.length_map, Nat.add_sub_cancel_left]

variable {s : Bool} {Dc : Disc Letter (Section14Composite.Piece P)}
    {rs : List (ℕ × Bool)} {E : List LetterEntry} {F : Disc Letter (Section14Composite.Piece P)}
    {E' : List LetterEntry} {σ : ℕ → ℕ} {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)}
    {Ec' : List LetterEntry} {σc : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
theorem DetWrapsB.entArmsAt (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws)
    (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) :
    PartsDen Cat ws (F.term 𝐊) → ∀ oF iF vbF (l : H), PosAtL 𝐎 1 cD (𝐅 F) oF iF vbF l →
      (∃ i, PosAtL 𝐎 1 cD (𝐅 Fc) (compressedBase (𝐅 F) (wrapsPath Ws) oF) i vbF (𝐰𝐩 𝐐 * l)) ∧
      𝐎 (𝐅 F) = (𝐰𝐩 𝐐)⁻¹ * 𝐎 (𝐅 Fc) * 𝐰𝐩 𝐐 ∧
      ∀ j, (∀ a, (𝐰 𝐐 l)[j]? = some a → 𝐄 (crossCupP Cat ws rs Ws (𝐅 F) oF j) a) ∧
        (∀ a, (𝐰 𝐐 (permLift (𝐎 (𝐅 F)) l))[j]? = some a →
          𝐄 (crossLeftP Cat ws s rs Ws (𝐅 F) oF j) a) := by
  induction h with
  | nil _ =>
    intro _ oF iF vbF l hpos
    refine ⟨⟨iF,by simpa [compressedBase, wrapsPath, blocksW, PlusCatalogue.pws] using hpos⟩, ?_⟩
    simp [blocksW, PlusCatalogue.pws, LiftedLetters.word]
  | @cons r rs E F E' σ G b Wp t υ Eb Ws Fc Ec' σc hw hG hrec hEb hedge hσe hσm ih =>
    intro hdF oF iF vbF l hpos
    subst hG
    have hX : Cat.Listed 𝐗 := pws_listedW Cat ws hW _
    obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hw hdF oF iF vbF l hpos
    obtain ⟨ib, hb⟩ := crossWrap_posInner hG
    rw [crossWrap_lift hσ hX] at hb
    have hdb : PartsDen Cat ws (b.term 𝐊) :=
      (hw.famDiscAt.trans' (FamDiscAt.wrap (FamDiscAt.self (d := b)))).partsDen hdF
    obtain ⟨⟨ic,hPc⟩,hout,hr⟩ := ih hdb _ ib vbF _ hb
    have hIA : 𝐎 (𝐅 F) = 𝐎 (𝐅 (crossWrap Cat ws s [blockPort Cat ws r] b)) :=
      (EndWrap.letters_at code hact hone hσ hw hdF).2
    have heq : 𝐎 (𝐅 F) = (𝐰𝐩 𝐗)⁻¹ * 𝐎 (𝐅 b) * 𝐰𝐩 𝐗 := by
      rw [hIA, crossWrap_out hσ hX]
    have hlev : ∀ L, compressedBase (𝐅 F) (Wp ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ L) oF =
        compressedBase (𝐅 b) L (𝐁 + leafCount 𝐢₁) := by
      intro L
      rw [List.append_assoc, compressedBase_append_of _ _ _ _ _ (EndWrap.sub hw),
        compressedBase_append_of _ _ _ _ _ (crossWrap_subI b), crossWrap_baseI]
    refine ⟨⟨ic,?_⟩,?_,fun j => ?_⟩
    · rw [show wrapsPath (Wp :: Ws) = Wp ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++
          wrapsPath Ws from rfl, hlev, blocksW_cons, List.map_append, wordPerm_append, mul_assoc]
      exact hPc
    · rw [heq, hout, blocksW_cons, List.map_append, wordPerm_append]
      simp only [mul_inv_rev,mul_assoc]
    rw [blocksW_cons]
    by_cases hj : j < (𝐗).length
    · have hls : lensSplit (blockLens Cat ws (r :: rs)) j = (0, j) := by
        rw [blockLens_cons]; simp [lensSplit, hj]
      have hcp : crossCupP Cat ws (r :: rs) (Wp :: Ws) (𝐅 F) oF j =
          (compressedBase (𝐅 F) Wp oF + leafCount 𝐢₀ + 2 * j, 0) := by
        unfold crossCupP
        rw [hls,leafCount_detPortIds]
        rfl
      have hlp : crossLeftP Cat ws s (r :: rs) (Wp :: Ws) (𝐅 F) oF j = (𝐁 + j, 0) := by
        unfold crossLeftP
        rw [hls]
        simp only [levelPath, List.getD_cons_zero]
        have := crossWrap_leftOff (Cat := Cat) (ws := ws) (s := s) r rfl
        congr 1
        omega
      change PosAtL 𝐎 1 cD (𝐅 (crossWrap Cat ws s [blockPort Cat ws r] b))
        (compressedBase (𝐅 F) Wp oF) iG vbF l at hG
      rw [detFlatten_crossWrap] at hG
      rw [hcp, hlp, detArm_head T _ _ _ hj, detArm_head T _ _ _ hj]
      refine ⟨fun a ha => cupSlot_entry hσ hX hG.compL.tens_r ha, ?_⟩
      intro a ha
      apply idSlot_entry hX hG.compR.compR.tens_l
      rw [outPC_tensor,rotOut_D T P.X hσ hX]
      rw [heq] at ha
      simpa only [permLift,leftLift,mul_inv_rev,mul_assoc] using ha
    · obtain ⟨u,rfl⟩ : ∃ u, j = (𝐗).length + u := ⟨j - (𝐗).length, by omega⟩
      have hls : lensSplit (blockLens Cat ws (r :: rs)) ((𝐗).length + u) =
          ((lensSplit (blockLens Cat ws rs) u).1 + 1, (lensSplit (blockLens Cat ws rs) u).2) := by
        rw [blockLens_cons]; simp [lensSplit]
      have hcp : crossCupP Cat ws (r :: rs) (Wp :: Ws) (𝐅 F) oF ((𝐗).length + u) =
          crossCupP Cat ws rs Ws (𝐅 b) (𝐁 + leafCount 𝐢₁) u := by
        unfold crossCupP; rw [hls]; simp only [levelPath]; rw [hlev]
      have hlp : crossLeftP Cat ws s (r :: rs) (Wp :: Ws) (𝐅 F) oF ((𝐗).length + u) =
          crossLeftP Cat ws s rs Ws (𝐅 b) (𝐁 + leafCount 𝐢₁) u := by
        unfold crossLeftP; rw [hls]; simp only [levelPath, List.getD_cons_succ]; rw [hlev]
      have hstep : 𝐰𝐩 𝐗 * permLift (𝐎 (𝐅 F)) l = permLift (𝐎 (𝐅 b)) (𝐰𝐩 𝐗 * l) := by
        rw [heq]
        simp [permLift,mul_assoc]
      rw [hcp,hlp,detArm_tail,detArm_tail,hstep]
      exact hr u


end SymPlGH.Paper.Section14Record
