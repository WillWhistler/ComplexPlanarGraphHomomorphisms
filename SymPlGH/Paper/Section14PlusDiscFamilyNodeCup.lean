module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCup
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCap

/-!
# Splitting one cup or cap into a nested family (Lemma 14.47)

Both ends of each text letter are matched to the same turning leaf.
The identity paths from the exposed boundary supply the extra wires.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {lT lD : H} {oT oD iT iD vbT vbD : ℕ} {p : ℕ × Bool} {ps : List (ℕ × Bool)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐍" => NodeSim T code act inProgram outP X (𝐖) passes lm U cT cD yT yD

theorem NodeSim.wireCup (ht : PosAt cT (.cup p) oT iT vbT)
    (hd : PosAtL outP 1 cD (Cat.cupPorts ws ps) oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt (𝐖) q).length = 1)
    (hn : (portWordAt (𝐖) p).length = ps.length)
    (hlm : ∀ i < ps.length, U (oT,i) → lm (oT,i) = (oD + 2*i,0)) :
    𝐍 (.cup p) (Cat.cupPorts ws ps) oT oD vbT vbD lT lD where
  src j x hx := by simp [runSrc] at hx
  tgt := (hd.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝐖) (passes := passes) (y := yD)).bandCupTgtOn hact hp hn lm U hlm
  top := by
    rw [topCL_occFree code act inProgram outP hact (.cup p) rfl,
        topCL_occFree code act inProgram outP hact _ (bandCup_free Cat ws ps)]
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves _ _ _ hs hnb hlo hhi _ _ :=
    False.elim (noLeafStepAt ht (by simp [leavesFrom]) hs hnb hlo hhi)


theorem NodeSim.wireCap (ht : PosAt cT (.cap p) oT iT vbT)
    (hd : PosAtL outP 1 cD (Cat.capPorts ws ps) oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hp : ∀ q ∈ ps, (portWordAt (𝐖) q).length = 1)
    (hn : (portWordAt (𝐖) p).length = ps.length)
    (hlm : ∀ i < ps.length, U (oT,i) → lm (oT,i) = (oD + capSlotBase Cat ws ps i,0)) :
    𝐍 (.cap p) (Cat.capPorts ws ps) oT oD vbT vbD lT lD where
  src j x hx hu := by
    have hb := hd.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
      (X := X) (ws := 𝐖) (passes := passes) (y := yD)
    obtain ⟨z, hz, hw⟩ := hb.wireCap hact hp hn hlm j x hx hu
    refine ⟨z, hz, hw.symm_one, ?_⟩
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact (.cap p) rfl,
        movesPerm_srcMoves_occFree T code act inProgram outP X (𝐖) hact _ (rotPos_capFree Cat ws ps)]
  tgt k x hx := by simp [runTgt] at hx
  top := by
    rw [topCL_occFree code act inProgram outP hact (.cap p) rfl,
        topCL_occFree code act inProgram outP hact _ (rotPos_capFree Cat ws ps)]
  bands i A B k a b hi := by simp [compPairs] at hi
  leaves _ _ _ hs hnb hlo hhi _ _ :=
    False.elim (noLeafStepAt ht (by simp [leavesFrom]) hs hnb hlo hhi)



end SymPlGH.Paper.Section14Record
