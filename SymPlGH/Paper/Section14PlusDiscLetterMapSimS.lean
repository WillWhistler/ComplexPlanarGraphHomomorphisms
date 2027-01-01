module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscLetterMapBodySim

/-!
# Juxtapositions and tensor products of nodes up to the cups placed later (Section 14.10, Lemma 14.47)

The matchings of `Section14PlusDiscLetterMapTensorSim` and `Section14PlusDiscLetterMapBodySim` with the target of the
part of `cD` compared through a map `σ` of its places (`NodeSimS`): the identity of the empty string at the end of a
disc or of a construction (C1) has no letters, so the places of the target keep their map; the two arms of a tensor
product join their maps by `tensorσ`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {g g' E : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)} {σ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐒" => NodeSimS T code act inProgram outP X ws passes lm U c c' y y'

/-- **A second arm without occurrences and variables on the side of `cD`, up to the cups placed later**
(`NodeSim.tensorFreeR`). -/
theorem NodeSimS.tensorFreeR (hact : ∀ t, act t 1 = 1) (hfree : OccFree E = true) (hnv : nVars E = 0)
    (hg : 𝐒 σ g g' o o' vb vb' l (permLift (outP E) l')) :
    𝐒 σ g (.tensor g' E) o o' vb vb' l l' where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := hg.src j x hx hu
    have hj : j < (runSrc ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, ?_, hw, ?_⟩
    · rw [runSrc, List.getElem?_append_left hj]
      exact hz
    · rw [hm, movesPerm_srcMoves_tensor T code act inProgram outP X ws l' g' E vb' y' j
        (by rwa [length_runSrc] at hj), armMove_occFree T code act inProgram outP X ws hact g' E hfree, mul_one]
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := hg.tgt k x hx hu
    have hk : σ k < (runTgt ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, ?_, hw⟩
    rw [runTgt, List.getElem?_append_left hk]
    exact hz
  top := by
    have h := hg.top
    have hnv' : (CExpr.varKinds E).length = 0 := hnv
    simp only [topCL, CExpr.varKinds, List.length_append, hnv', Nat.add_zero, List.take_take, min_self,
      topCL_occFree code act inProgram outP hact E hfree, hact, mul_one]
    exact h
  bands := hg.bands
  leaves := hg.leaves

/-- **Dropping a second arm without occurrences, variables and letters on the side of `cD`, up to the cups placed
later** (`NodeSim.ofTensorFreeR`). -/
theorem NodeSimS.ofTensorFreeR (hact : ∀ t, act t 1 = 1) (hfree : OccFree E = true) (hnv : nVars E = 0)
    (hs : runSrc ws E (o' + leafCount g') = []) (ht : runTgt ws E (o' + leafCount g') = [])
    (hg : 𝐒 σ g (.tensor g' E) o o' vb vb' l l') :
    𝐒 σ g g' o o' vb vb' l (permLift (outP E) l') where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := hg.src j x hx hu
    rw [runSrc, hs, List.append_nil] at hz
    have hj : j < (runSrc ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, hz, hw, ?_⟩
    rw [hm, movesPerm_srcMoves_tensor T code act inProgram outP X ws l' g' E vb' y' j
      (by rwa [length_runSrc] at hj), armMove_occFree T code act inProgram outP X ws hact g' E hfree, mul_one]
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := hg.tgt k x hx hu
    rw [runTgt, ht, List.append_nil] at hz
    exact ⟨z, hz, hw⟩
  top := by
    have h := hg.top
    have hnv' : (CExpr.varKinds E).length = 0 := hnv
    simp only [topCL, CExpr.varKinds, List.length_append, hnv', Nat.add_zero, List.take_take, min_self,
      topCL_occFree code act inProgram outP hact E hfree, hact, mul_one] at h
    exact h
  bands := hg.bands
  leaves := hg.leaves

variable (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr R₀.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
  𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
include hassoc

/-- **The regrouping of the factors of a right nested tensor product on the side of `cD`, up to the cups placed
later** (`NodeSim.rnest_iff`). -/
theorem NodeSimS.rnest_iff : ∀ (ts : List (CExpr R₀.signature)) (t G tT : CExpr R₀.signature) (oT oD vbT vbD : ℕ)
    (lT lD : H), 𝐒 σ tT (rnest (t :: ts) G) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor (lnest t ts) G) oT oD vbT vbD lT lD
  | [], _, _, _, _, _, _, _, _, _ => Iff.rfl
  | s :: ss, t, G, tT, oT, oD, vbT, vbD, lT, lD => by
      rw [show lnest t (s :: ss) = lnest (.tensor t s) ss from rfl,
        ← NodeSimS.rnest_iff ss (.tensor t s) G tT oT oD vbT vbD lT lD]
      exact (hassoc σ tT t s (rnest ss G) oT oD vbT vbD lT lD).symm

end Generic

section Plus

open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' lA : H} {c c' : CExpr P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {x x' z z' xa xb : CExpr P.R.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)} {σx σz : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐒" => NodeSimS T code act inProgram outP X 𝐖 passes lm U c c' y y'
local notation "𝐞" => Cat.idPorts ws₀ []

/-- **The disc of a juxtaposition or of a tensor product of maps, up to the cups placed later** (`NodeSim.juxtDisc`):
the places of the target of the two arms joined by `tensorσ`. -/
theorem NodeSimS.juxtDisc (hact : ∀ t, act t 1 = 1)
    (hx : 𝐒 σx x x' o o' vb vb' (permLift (outP z) l) (permLift (outP (.tensor z' 𝐞)) l'))
    (hz : 𝐒 σz z z' (o + leafCount x) (o' + leafCount x') (vb + nVars x) (vb' + nVars x') l
      (permLift (outP 𝐞) l'))
    (hletters : inLettersC X 𝐖 x = inLettersC X 𝐖 x')
    (hlift : permLift (inProgram x) (permLift (outP z) l) =
      permLift (inProgram x') (permLift (outP (.tensor z' 𝐞)) l'))
    (htwist : permTwist (inProgram x) (outP x) (permLift (outP z) l) =
      permTwist (inProgram x') (outP x') (permLift (outP (.tensor z' 𝐞)) l')) :
    𝐒 (tensorσ (runTgt 𝐖 x o).length (runTgt 𝐖 x' o').length σx σz)
      (.tensor x z) (.tensor x' (.tensor z' 𝐞)) o o' vb vb' l l' :=
  NodeSimS.wireTensor hx (NodeSimS.tensorFreeR hact (occFree_idPorts Cat ws₀ []) (by simp [nVars]) hz)
    hletters hlift htwist

/-- **The local tensor in the port of a tensor product of maps, up to the cups placed later**
(`NodeSim.mtensorPort`). -/
theorem NodeSimS.mtensorPort
    (hx : 𝐒 σx x x' o o' vb vb' (permLift (outP z) l) (permLift (outP z') l'))
    (hz : 𝐒 σz z z' (o + leafCount x) (o' + leafCount x') (vb + nVars x) (vb' + nVars x') l l')
    (hletters : inLettersC X 𝐖 x = inLettersC X 𝐖 x')
    (hlift : permLift (inProgram x) (permLift (outP z) l) = permLift (inProgram x') (permLift (outP z') l'))
    (htwist : permTwist (inProgram x) (outP x) (permLift (outP z) l) =
      permTwist (inProgram x') (outP x') (permLift (outP z') l')) :
    𝐒 (tensorσ (runTgt 𝐖 x o).length (runTgt 𝐖 x' o').length σx σz) (.tensor x z) (.tensor x' z') o o' vb vb' l l' :=
  NodeSimS.wireTensor hx hz hletters hlift htwist

/-- **The construction (C1) of a juxtaposition or of a tensor product of two nodes, up to the cups placed later**
(`NodeSim.juxtBody`): the places of the target of the two arms joined by `tensorσ`, the first arm being the regrouped
factors `lnest t ts` of `b_a`. -/
theorem NodeSimS.juxtBody
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hact : ∀ t, act t 1 = 1) {ba bb : Body Letter (Section14Composite.Piece P)} {t : CExpr P.R.signature}
    {ts : List (CExpr P.R.signature)} (hf : bodyFactors Cat ws₀ ba = t :: ts)
    (hxa : 𝐒 σx xa (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) ba)) o o' vb vb' (permLift (outP xb) l) lA)
    (hlA : permLift (outP 𝐞) lA = permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l')
    (hxb : 𝐒 σz xb (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb)) (o + leafCount xa)
      (o' + leafCount (lnest t ts)) (vb + nVars xa) (vb' + nVars (lnest t ts)) l l')
    (hletters : inLettersC X 𝐖 xa = inLettersC X 𝐖 (lnest t ts))
    (hlift : permLift (inProgram xa) (permLift (outP xb) l) =
      permLift (inProgram (lnest t ts)) (permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l'))
    (htwist : permTwist (inProgram xa) (outP xa) (permLift (outP xb) l) =
      permTwist (inProgram (lnest t ts)) (outP (lnest t ts))
        (permLift (outP (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) bb))) l')) :
    𝐒 (tensorσ (runTgt 𝐖 xa o).length (runTgt 𝐖 (lnest t ts) o').length σx σz) (.tensor xa xb)
      (flatten Cat ws₀ (Body.term (plusKinds Cat ws₀) (ba.append bb))) o o' vb vb' l l' := by
  rw [flatten_body_term, hf, NodeSimS.rnest_iff hassoc] at hxa
  have hxa' := NodeSimS.ofTensorFreeR hact (occFree_idPorts Cat ws₀ []) (by simp [nVars])
    (runSrc_idPorts_nil (Cat := Cat) ws₀ _) (runTgt_idPorts_nil (Cat := Cat) ws₀ _) hxa
  rw [hlA] at hxa'
  rw [flatten_body_append, hf, NodeSimS.rnest_iff hassoc]
  exact NodeSimS.wireTensor hxa' hxb hletters hlift htwist

end Plus

end SymPlGH.Paper.Section14Record
