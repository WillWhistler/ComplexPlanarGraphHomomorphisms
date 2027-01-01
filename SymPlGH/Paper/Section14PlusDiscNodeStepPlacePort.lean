module

public import SymPlGH.Paper.Section14PlusDiscNodeAbsorb
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupSplit
public import SymPlGH.Paper.Section14PlusDiscLetterMapLeafSim
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree

/-!
# A cup placed in an identity, at its local tensor in its port (Section 14.10, Lemma 14.47)

The expansion of a cup placed at `n` in the identity of a string is `1 ; (1_{ps₁} ⊗ (cup ⊗ 1_{ps₂}))`, its local tensor in
its port the identities of the single letters before the cup, the cups of the letters of the string of the cup and the
identities of the letters after it. The five letter entries of the port (the two windows of the first identity, the
identities beside the cup and the cup) give the simulation (`NodeSim.placeCupPort`): the trailing part arm by arm
(`NodeSimS.tensorFlat`), the first identity by its two windows (`NodeSim.wirePreWindows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {cD cT : CExpr P.R.signature}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {lT lD : H} {yT yD : List (Fin d)} {oT oD vbT vbD iT iD : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD
local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes 𝐌 U cT cD yT yD

/-- **A cup placed in an identity, at its local tensor in its port**: the expansion `1_pA ; (1_{psT₁} ⊗ (cup_pC ⊗
1_{psT₂}))` at the leaf `oT` of `cT`, the written-out port `1_{ps₁} ⊗ (cups_{ps} ⊗ 1_{ps₂})` at the leaf `oD` of `cD`, with
the five root entries of the port at the leaves of the port. -/
theorem NodeSim.placeCupPort {pA pC : ℕ × Bool} {psT₁ psT₂ ps₁ ps ps₂ : List (ℕ × Bool)} {n k len : ℕ}
    {pos₁ pos₂ pos₃ pos₄ pos₅ q₁ q₂ q₃ q₄ q₅ : List Step} {w₁ w₂ w₃ w₄ w₅ : Word}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (ht : PosAt cT (.comp (.identity pA) (.tensor (Cat.idPorts r.program psT₁)
      (.tensor (.cup pC) (Cat.idPorts r.program psT₂)))) oT iT vbT)
    (hd : PosAtL outP 1 cD (.tensor (Cat.idPorts r.program ps₁)
      (.tensor (Cat.cupPorts r.program ps) (Cat.idPorts r.program ps₂))) oD iD vbD lD)
    (he₁ : (pos₁, w₁, (q₁, oT, LetterPart.idents [n] 0 (some k))) ∈ 𝐄)
    (he₂ : (pos₂, w₂, (q₂, oT, LetterPart.idents [n] k none)) ∈ 𝐄)
    (he₃ : (pos₃, w₃, (q₃, oT + 1, LetterPart.idents (portLens 𝐖 psT₁) 0 none)) ∈ 𝐄)
    (he₄ : (pos₄, w₄, (q₄, oT + 1 + leafCount (Cat.idPorts r.program psT₁), LetterPart.cup len 0)) ∈ 𝐄)
    (he₅ : (pos₅, w₅, (q₅, oT + 1 + leafCount (Cat.idPorts r.program psT₁) + 1,
      LetterPart.idents (portLens 𝐖 psT₂) 0 none)) ∈ 𝐄)
    (hb₁ : compressedBase cD (pos₁ ++ q₁) 0 = oD)
    (hb₂ : compressedBase cD (pos₂ ++ q₂) 0 =
      oD + leafCount (Cat.idPorts r.program ps₁) + leafCount (Cat.cupPorts r.program ps))
    (hb₃ : compressedBase cD (pos₃ ++ q₃) 0 = oD)
    (hb₄ : compressedBase cD (pos₄ ++ q₄) 0 = oD + leafCount (Cat.idPorts r.program ps₁))
    (hb₅ : compressedBase cD (pos₅ ++ q₅) 0 =
      oD + leafCount (Cat.idPorts r.program ps₁) + leafCount (Cat.cupPorts r.program ps))
    (hone₁ : ∀ p ∈ ps₁, (portWordAt 𝐖 p).length = 1) (hone : ∀ p ∈ ps, (portWordAt 𝐖 p).length = 1)
    (hone₂ : ∀ p ∈ ps₂, (portWordAt 𝐖 p).length = 1)
    (hl₁ : (portLens 𝐖 psT₁).sum = ps₁.length) (hl₂ : (portLens 𝐖 psT₂).sum = ps₂.length)
    (hlen : ps.length ≤ len) (hC : (portWordAt 𝐖 pC).length = ps.length)
    (hk : k = ps₁.length) (hn : n = ps₁.length + ps₂.length) (hpA : (portWordAt 𝐖 pA).length = n)
    (h0 : (portWordAt 𝐖 (Cat.emptyAddr r.program, false)).length = 0) :
    𝐍 (.comp (.identity pA) (.tensor (Cat.idPorts r.program psT₁)
      (.tensor (.cup pC) (Cat.idPorts r.program psT₂))))
      (.tensor (Cat.idPorts r.program ps₁) (.tensor (Cat.cupPorts r.program ps) (Cat.idPorts r.program ps₂)))
      oT oD vbT vbD lT lD := by
  have htf := ht.compR
  simp only [leafCount] at htf
  set v₀ := vbT + nVars (CExpr.identity pA : CExpr P.R.signature)
  have hI₁ : 𝐍 (Cat.idPorts r.program psT₁) (Cat.idPorts r.program ps₁) (oT + 1) oD v₀ vbD lT lD :=
    NodeSim.idents_letterMapD' hext hap he₃ hb₃ hact htf.tens_l hl₁ hone₁
  have hCup : 𝐍 (.cup pC) (Cat.cupPorts r.program ps) (oT + 1 + leafCount (Cat.idPorts r.program psT₁))
      (oD + leafCount (Cat.idPorts r.program ps₁)) (v₀ + nVars (Cat.idPorts r.program psT₁))
      (vbD + nVars (Cat.idPorts r.program ps₁)) lT (permLift (outP (Cat.idPorts r.program ps₂)) lD) :=
    NodeSim.cup_letterMapD' hext hap he₄ hb₄ hlen htf.tens_r.tens_l hd.tens_r.tens_l hact hone hC
  have hI₂ : 𝐍 (Cat.idPorts r.program psT₂) (Cat.idPorts r.program ps₂)
      (oT + 1 + leafCount (Cat.idPorts r.program psT₁) + leafCount (CExpr.cup pC : CExpr P.R.signature))
      (oD + leafCount (Cat.idPorts r.program ps₁) + leafCount (Cat.cupPorts r.program ps))
      (v₀ + nVars (Cat.idPorts r.program psT₁) + nVars (CExpr.cup pC : CExpr P.R.signature))
      (vbD + nVars (Cat.idPorts r.program ps₁) + nVars (Cat.cupPorts r.program ps)) lT lD :=
    NodeSim.idents_letterMapD' hext hap he₅ (by rw [hb₅]) hact htf.tens_r.tens_r hl₂ hone₂
  have hsum : ∀ xs : List (ℕ × Bool), (∀ p ∈ xs, (portWordAt 𝐖 p).length = 1) → (portLens 𝐖 xs).sum = xs.length := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨hp, hxs⟩ := List.forall_mem_cons.mp h
      change (portWordAt 𝐖 p).length + (portLens 𝐖 xs).sum = xs.length + 1
      rw [hp, ih hxs, Nat.add_comm]
  have hcupT : ∀ o', (runTgt 𝐖 (CExpr.cup pC : CExpr P.R.signature) o').length = 2 * ps.length := by
    intro o'; rw [length_runTgt_out X]; simp [outLettersC, WordNode.dualWord, hC]; omega
  have hcupD : ∀ o', (runTgt 𝐖 (Cat.cupPorts r.program ps) o').length = 2 * ps.length :=
    fun o' => bandCup_length Cat r.program 𝐖 ps o' h0 hone
  have hidT : ∀ (xs : List (ℕ × Bool)) o', (runTgt 𝐖 (Cat.idPorts r.program xs) o').length = (portLens 𝐖 xs).sum :=
    fun xs o' => by rw [← runSrc_idPortsR]; exact wireIdents_length Cat r.program xs o'
  have hi₁ := IsIdTree.idPorts Cat r.program psT₁
  have hi₂ := IsIdTree.idPorts Cat r.program psT₂
  have hfc : OccFree (Cat.cupPorts r.program ps) = true := bandCup_free Cat r.program ps
  have hnoT : ∀ (o' : ℕ), ∀ e ∈ leavesFrom (CExpr.tensor (Cat.idPorts r.program psT₁)
      (.tensor (.cup pC) (Cat.idPorts r.program psT₂))) o', (∀ a s u, e.2 ≠ .table a s u) ∧ (∀ a, e.2 ≠ .read a) ∧
      (∀ a, e.2 ≠ .select [a]) := by
    intro o' e he
    simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
    rcases he with he | he | he
    · exact hi₁.leaves _ e he
    · subst he; simp
    · exact hi₂.leaves _ e he
  have hT2 := NodeSimS.tensorFlat (l := lT) (l' := permLift (outP (Cat.idPorts r.program psT₂)) lD) htf.tens_r hact
    (by simp [OccFree, occFree_idPorts]) (by simp [OccFree, hfc, occFree_idPorts])
    (by simp [compPairs, hi₂.compPairs_nil])
    (fun e he => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · subst he; simp
      · exact hi₂.leaves _ e he) hCup.toS hI₂.toS
    (by rw [← length_runSrc 𝐖 _ 0, ← length_runSrc 𝐖 _ 0, bandCup_src Cat r.program 𝐖 ps _
      (bandIds_empty Cat r.program)]; rfl)
  have hF := NodeSimS.tensorFlat (l := lT) (l' := lD) htf hact
    (by simp [OccFree, occFree_idPorts]) (by simp [OccFree, hfc, occFree_idPorts])
    (by simp [compPairs, hi₁.compPairs_nil, hi₂.compPairs_nil]) (hnoT _) hI₁.toS hT2
    (by rw [← length_runSrc 𝐖 _ 0, ← length_runSrc 𝐖 _ 0, wireIdents_length, wireIdents_length, hl₁,
      hsum ps₁ hone₁])
  have hid : ∀ k, tensorσ (runTgt 𝐖 (Cat.idPorts r.program psT₁) (oT + 1)).length
      (runTgt 𝐖 (Cat.idPorts r.program ps₁) oD).length id
      (tensorσ (runTgt 𝐖 (CExpr.cup pC : CExpr P.R.signature) (oT + 1 + leafCount (Cat.idPorts r.program psT₁))).length
        (runTgt 𝐖 (Cat.cupPorts r.program ps) (oD + leafCount (Cat.idPorts r.program ps₁))).length id id) k = k := by
    intro k
    rw [hidT, hidT, hcupT, hcupD, hl₁, hsum ps₁ hone₁]
    unfold tensorσ; split_ifs <;> simp <;> omega
  have hF' := (hF.congr_σ hid).toSim
  refine NodeSim.wirePreWindows hF' ht hact (by simp [OccFree, occFree_idPorts])
    (by simp [OccFree, hfc, occFree_idPorts]) hext hap he₁ he₂ hb₁ hb₂ hone₁ hone₂ hk hn hpA

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {cD cT : CExpr P.R.signature}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {lT lD : H} {yT yD : List (Fin d)} {oT oD vbT vbD iT iD : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap cD
local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes 𝐌 U cT cD yT yD

/-- **The local tensor in the port of a bend**: the nested cups of the dual ports beside the identities of the rest,
`cups_{psC} ⊗ 1_{psI}` at the leaf `oT` of `cT`, the written-out `cups_{qsC} ⊗ 1_{qsI}` of single letters at the leaf `oD`
of `cD`, with the two root entries of the port (grouped cups, identities) at the leaves of the two. -/
theorem NodeSim.bendLam {psC psI qsC qsI : List (ℕ × Bool)} {pos₁ pos₂ q₁ q₂ : List Step} {w₁ w₂ : Word}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (ht : PosAt cT (.tensor (Cat.cupPorts r.program psC) (Cat.idPorts r.program psI)) oT iT vbT)
    (hd : PosAtL outP 1 cD (.tensor (Cat.cupPorts r.program qsC) (Cat.idPorts r.program qsI)) oD iD vbD lD)
    (he₁ : (pos₁, w₁, (q₁, oT, LetterPart.cups (cupGroupLens 𝐖 psC))) ∈ 𝐄)
    (he₂ : (pos₂, w₂, (q₂, oT + leafCount (Cat.cupPorts r.program psC), LetterPart.idents (portLens 𝐖 psI) 0 none))
      ∈ 𝐄)
    (hb₁ : compressedBase cD (pos₁ ++ q₁) 0 = oD)
    (hb₂ : compressedBase cD (pos₂ ++ q₂) 0 = oD + leafCount (Cat.cupPorts r.program qsC))
    (honeC : ∀ p ∈ qsC, (portWordAt 𝐖 p).length = 1) (honeI : ∀ p ∈ qsI, (portWordAt 𝐖 p).length = 1)
    (hnC : (cupGroupLens 𝐖 psC).sum = qsC.length) (hnI : (portLens 𝐖 psI).sum = qsI.length)
    (hlenC : (runTgt 𝐖 (Cat.cupPorts r.program psC) oT).length = (runTgt 𝐖 (Cat.cupPorts r.program qsC) oD).length) :
    𝐍 (.tensor (Cat.cupPorts r.program psC) (Cat.idPorts r.program psI))
      (.tensor (Cat.cupPorts r.program qsC) (Cat.idPorts r.program qsI)) oT oD vbT vbD lT lD := by
  have hC : 𝐍 (Cat.cupPorts r.program psC) (Cat.cupPorts r.program qsC) oT oD vbT vbD lT
      (permLift (outP (Cat.idPorts r.program qsI)) lD) :=
    NodeSim.cups_letterMapD' hext hap he₁ hb₁ ht.tens_l hd.tens_l hact honeC hnC
  have hI : 𝐍 (Cat.idPorts r.program psI) (Cat.idPorts r.program qsI)
      (oT + leafCount (Cat.cupPorts r.program psC)) (oD + leafCount (Cat.cupPorts r.program qsC))
      (vbT + nVars (Cat.cupPorts r.program psC)) (vbD + nVars (Cat.cupPorts r.program qsC)) lT lD :=
    NodeSim.idents_letterMapD' hext hap he₂ hb₂ hact ht.tens_r hnI honeI
  have hfc : ∀ xs, OccFree (Cat.cupPorts r.program xs) = true := bandCup_free Cat r.program
  have hF := NodeSimS.tensorOcc (l := lT) (l' := lD) hact (hfc psC) (occFree_idPorts Cat r.program psI)
    (hfc qsC) (occFree_idPorts Cat r.program qsI) hC.toS hI.toS
    (by rw [← length_runSrc 𝐖 _ 0, ← length_runSrc 𝐖 _ 0, bandCup_src Cat r.program 𝐖 psC _
      (bandIds_empty Cat r.program), bandCup_src Cat r.program 𝐖 qsC _ (bandIds_empty Cat r.program)])
  refine (hF.congr_σ fun k => ?_).toSim
  unfold tensorσ; rw [hlenC]; split_ifs <;> simp <;> omega

end SymPlGH.Paper.Section14Record
