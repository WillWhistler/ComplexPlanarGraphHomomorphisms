module

public import SymPlGH.Paper.Section14PlusDiscCloseSim
public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus

/-!
# A closing simulated by its disc, from its letter entries (Section 14.10, Lemma 14.47)

The letters that the entries of a closing give (`closePortEntries`), read in the written-out term of its disc: the
identities at the target of the disc (`letterAtEntry_front_nil`, `frontRead`), the cap at the cap. With them the closing
is simulated by its disc (`nodeSim_closeDisc`), the disc being the pairing of the disc of the node at the string of `p`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section Read

variable {P : PlusData} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {W : WordProgram} {tD : CExpr P.R.signature}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {oD : ℕ}

/-- **The letter of an entry of the target of the whole disc**: the letter of the target at its place. -/
theorem letterAtEntry_front_nil (oT off : ℕ) (ls : List ℕ) (x : ℕ × ℕ) (g : ℕ) (hx : oT ≤ x.1)
    (hg : identsLetter ls (x.1 - oT) x.2 = some g) :
    letterAtEntry W tD extMap (partL [] oT (.front ls off 0 none)) x = ((runTgt W tD 0)[off + g]?).map Prod.fst := by
  simp [letterAtEntry, partL, compressedBase, compressedSub, winOK, hx, hg]

/-- **The image of a letter read at the target of the whole disc** standing at the leaf `oD`. -/
theorem frontRead {oT off : ℕ} {ls : List ℕ} {x : ℕ × ℕ} {g : ℕ}
    (h : ∀ y, letterAtEntry W tD extMap (partL [] oT (.front ls off 0 none)) x = some y → lm x = (oD + y.1, y.2))
    (hx : oT ≤ x.1) (hg : identsLetter ls (x.1 - oT) x.2 = some g) (hk : off + g < (runTgt W tD 0).length) :
    ((runTgt W tD oD).map Prod.fst)[off + g]? = some (lm x) := by
  obtain ⟨y0, hy0⟩ : ∃ y0, (runTgt W tD 0)[off + g]? = some y0 := ⟨_, List.getElem?_eq_getElem hk⟩
  have hl := h y0.1 (by rw [letterAtEntry_front_nil oT off ls x g hx hg, hy0]; rfl)
  have hs := runTgt_shift W tD 0 oD
  rw [Nat.zero_add] at hs
  rw [hs, List.map_map, List.getElem?_map, hy0, hl]
  simp [shiftLB, shiftL, Nat.add_comm]

end Read

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD iD vbD : ℕ} {l lD : H} {J : CExpr P.R.signature}
  {c₁ d₂ : List Item} {p : ℕ} {da : Disc Letter (Section14Composite.Piece P)} {Y : Word} {pp : Section14Composite.Piece P}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐩₁" => Cat.ports ws c₁
local notation "𝐩₂" => Cat.ports ws d₂
local notation "𝐪₁" => Section14Composite.leafPorts Cat ws (discLetters Cat ws c₁)
local notation "𝐪₂" => Section14Composite.leafPorts Cat ws (discLetters Cat ws d₂)
local notation "𝐙" => CExpr.tensor (Cat.idPorts ws 𝐩₁) (.tensor (.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws 𝐩₂))
local notation "𝐙'" => CExpr.tensor (Cat.idPorts ws 𝐪₁) (.tensor (.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws 𝐪₂))
local notation "𝐉" => flatten Cat ws (Disc.term 𝐊 da)
local notation "𝐃" => flatten Cat ws (Disc.term 𝐊 (.pairing da (discLetters Cat ws c₁) Y (discLetters Cat ws d₂) pp))
local notation "𝐨𝐋" => o + leafCount J
local notation "𝐨𝐂" => o + leafCount J + leafCount (Cat.idPorts ws 𝐩₁)

/-- **A closing simulated by its disc, from the letters its entries give.** The expansion
`x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})` stands at the leaf `o` of `cT`, the written-out term of the pairing of the disc of the
node at the leaf `oD` of `cD`; the pairing is the cap of the node `p`. The entries of the closing (`closePortEntries`)
are read in that term. -/
theorem nodeSim_closeDisc
    (hpp : pp.expr = CExpr.cap (Cat.flatAddr ws p, true))
    (ht : PosAt cT (.comp J 𝐙) o i vb) (hp : PosAtL outP 1 cD 𝐃 oD iD vbD lD)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hW : Cat.WordsListed ws)
    (hJ : NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD J 𝐉 o oD vb vbD l lD)
    (hoT : outP J = outP 𝐙) (hoD : outP 𝐉 = outP 𝐙')
    (hread : ∀ e ∈ closePortEntries Cat ws c₁ d₂ p 𝐨𝐋 𝐨𝐂 (𝐨𝐂 + 1), ∀ x y,
      letterAtEntry 𝐖 𝐃 extMapOne e x = some y → U x → lm x = (oD + y.1, y.2)) :
    NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD (.comp J 𝐙) 𝐃 o oD vb vbD l lD := by
  have hD : 𝐃 = CExpr.comp 𝐉 𝐙' := by
    simp only [flatten, Disc.term, hpp]
  have hq₁ := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩₁)
  have hq₂ := portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW 𝐩₂)
  have hn₁ : 𝐪₁.length = (portLens 𝐖 𝐩₁).sum := length_leafPorts_pws Cat ws 𝐩₁
  have hn₂ : 𝐪₂.length = (portLens 𝐖 𝐩₂).sum := length_leafPorts_pws Cat ws 𝐩₂
  have hlen : (runTgt 𝐖 𝐃 0).length = 𝐪₁.length + 𝐪₂.length := by
    rw [hD]
    show (runTgt 𝐖 (Cat.idPorts ws 𝐪₁) (0 + leafCount 𝐉) ++ ([] ++
      runTgt 𝐖 (Cat.idPorts ws 𝐪₂) (0 + leafCount 𝐉 + leafCount (Cat.idPorts ws 𝐪₁) + 1))).length = _
    rw [List.nil_append, List.length_append, ← runSrc_idPortsR, ← runSrc_idPortsR, wireIdents_length,
      wireIdents_length, portLens_sum_of_one Cat ws (qs := 𝐪₁) hq₁, portLens_sum_of_one Cat ws (qs := 𝐪₂) hq₂]
  rw [hD] at hp hread ⊢
  rw [hD] at hlen
  have hdl : (discLetters Cat ws c₁).length = 𝐪₁.length := by
    simp [Section14Composite.leafPorts]
  refine nodeSim_close ht hp hact hone hJ hq₁ hq₂ hn₁ hn₂ hoT hoD ?_ ?_ ?_
  · intro x j hx hj hu
    have h := frontRead (oD := oD) (off := 0)
      (fun y hy => hread _ (List.mem_cons_self ..) x y hy hu) hx hj
      (by have := (identsLetter_bounds hj).2; omega)
    simpa using h
  · intro x h1 h2 hu
    have hm : partL [Step.compR, Step.tens_r, Step.tens_l] x.1 (.ext rotOneTag [x.2, 0, x.2]) ∈
        closePortEntries Cat ws c₁ d₂ p 𝐨𝐋 𝐨𝐂 (𝐨𝐂 + 1) := by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      have := idxEntries_mem (o := 𝐨𝐂) (nLeaves := 1) (bound := (portWordAt 𝐖 (Cat.flatAddr ws p, true)).length)
        (idx := fun x => if x.1 = 𝐨𝐂 then some x.2 else none)
        (tgt := fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)) (x := x) (j := x.2)
        (by simp [h1]) (by omega) (by omega) h2
      exact this
    have h := hread _ hm x (compressedBase (CExpr.comp 𝐉 𝐙') ([] ++ [Step.compR, Step.tens_r, Step.tens_l]) 0 + 0, x.2)
      (by rw [partL, letterAtEntry_one, if_pos rfl]) hu
    have hb : compressedBase (CExpr.comp 𝐉 𝐙') ([] ++ [Step.compR, Step.tens_r, Step.tens_l]) 0 =
        0 + leafCount 𝐉 + leafCount (Cat.idPorts ws 𝐪₁) := rfl
    rw [h, hb]
    simp only [Prod.mk.injEq, and_true]
    omega
  · intro x j hx hj hu
    have h := frontRead (oD := oD) (off := (discLetters Cat ws c₁).length)
      (fun y hy => hread _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))) x y hy hu)
      hx hj (by have := (identsLetter_bounds hj).2; omega)
    rwa [hdl] at h

end SymPlGH.Paper.Section14Record
