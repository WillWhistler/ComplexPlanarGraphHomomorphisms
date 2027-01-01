module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim
public import SymPlGH.Paper.Section14PlusDiscRotMoves

/-!
# The steps of a part of the expansion matched in the disc (Section 14.10, Lemma 14.47)

A part `s` of the text `cT` of the expansion, standing at the leaf `o` with its variables from `vb` and the right lift
`l`, has its steps matched in the text `cD` through the map `lm` of the letters (`TSideSim`) when every band of its
composites between letters of `U` is matched by a chain of `cD` with the move of the band, and every crossing and
reader step at its leaves by a chain with the move `1`: the clauses `bands` and `leaves` of `NodeSim`, with no
reference to a part of `cD`. These pass to composites, given the bands between the arms (`TSideSim.comp`), to tensor
products (`TSideSim.tensor`), and hold at a part whose leaves are identities, cups and caps (`TSideSim.plain`).
A node simulation gives them (`NodeSim.toTSide`), and with them, a boundary and a top label it is a node simulation
(`NodeSim.ofTSide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
  (cT cD : CExpr R₀.signature) (yT yD : List (Fin d))

/-- **The steps of the part `s` of `cT` matched in `cD`**: the clauses `bands` and `leaves` of `NodeSim`. -/
structure TSideSim (s : CExpr R₀.signature) (o vb : ℕ) (l : H) : Prop where
  bands : ∀ (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws s o)[i]? = some (A, B) →
    A[k]? = some a → B[k]? = some b → U a → U b →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm a) (lm b)
      (movesPerm (((compMoves T code act inProgram outP X ws l s vb yT).getD i fun _ => []) k))
  leaves : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z →
    (∀ i k, st ≠ .band i k) → o ≤ x.1 → x.1 < o + leafCount s → U x → U z →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm x) (lm z) 1

variable {T code act inProgram outP X ws passes lm U cT cD yT yD}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓" => TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD

/-- **A composite**: the steps of the two arms, and at the band between them the chain with its move. -/
theorem TSideSim.comp {f g : CExpr R₀.signature} {o vb : ℕ} {l : H} (hf : 𝐓 f o vb l)
    (hg : 𝐓 g (o + leafCount f) (vb + nVars f) l)
    (hb : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt ws f o).map Prod.fst)[k]? = some a →
      ((runSrc ws g (o + leafCount f)).map Prod.fst)[k]? = some b → U a → U b →
      𝐰 (lm a) (lm b) (movesPerm (srcMoves T code act inProgram outP X ws l g (vb + nVars f) yT k))) :
    𝐓 (.comp f g) o vb l where
  bands i A B k a b hi ha hb' hua hub := by
    cases i with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [compMoves, List.getD_cons_zero]
      exact hb k a b ha hb' hua hub
    | succ i =>
      rw [compPairs, List.getElem?_cons_succ] at hi
      rw [compMoves, List.getD_cons_succ]
      have hlen := length_compMoves T code act inProgram outP X ws l f vb yT o
      by_cases h : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left h] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hf.bands i A B k a b hi ha hb' hua hub
      · rw [List.getElem?_append_right (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega), hlen]
        exact hg.bands _ A B k a b hi ha hb' hua hub
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h hx hz
    · exact hg.leaves st x z hs hn (by omega) (by simp only [leafCount] at hhi; omega) hx hz

/-- **A tensor product**: the steps of the two arms, the first at the lift past the second. -/
theorem TSideSim.tensor {f g : CExpr R₀.signature} {o vb : ℕ} {l : H}
    (hf : 𝐓 f o vb (permLift (outP g) l)) (hg : 𝐓 g (o + leafCount f) (vb + nVars f) l) :
    𝐓 (.tensor f g) o vb l where
  bands i A B k a b hi ha hb' hua hub := by
    rw [compPairs] at hi
    rw [compMoves]
    have hlen := length_compMoves T code act inProgram outP X ws (permLift (outP g) l) f vb yT o
    by_cases h : i < (compPairs ws f o).length
    · rw [List.getElem?_append_left h] at hi
      rw [List.getD_append _ _ _ _ (by omega)]
      exact hf.bands i A B k a b hi ha hb' hua hub
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      exact hg.bands _ A B k a b hi ha hb' hua hub
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + leafCount f
    · exact hf.leaves st x z hs hn hlo h hx hz
    · exact hg.leaves st x z hs hn (by omega) (by simp only [leafCount] at hhi; omega) hx hz

/-- **A leaf other than a crossing, a reader or a selection of one letter** placed in `cT`: no band, no step at its
leaf. -/
theorem TSideSim.leaf {s : CExpr R₀.signature} {o i vb : ℕ} {l : H} (hp : PosAt cT s o i vb)
    (hc : compPairs ws s o = [])
    (hleaves : ∀ e ∈ leavesFrom s o, (∀ l s u, e.2 ≠ .table l s u) ∧ (∀ a, e.2 ≠ .read a) ∧
      (∀ a, e.2 ≠ .select [a])) :
    𝐓 s o vb l where
  bands i A B k a b hi := by rw [hc] at hi; simp at hi
  leaves st x z hs hn hlo hhi _ _ := (noLeafStepAt hp hleaves hs hn hlo hhi).elim

/-- **A node simulation matches the steps of its part.** -/
theorem NodeSim.toTSide {tT tD : CExpr R₀.signature} {oT oD vbT vbD : ℕ} {lT lD : H}
    (h : NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD tT tD oT oD vbT vbD lT lD) :
    𝐓 tT oT vbT lT :=
  ⟨h.bands, h.leaves⟩

/-- **A node simulation from the steps of its part**, its boundary and its top label. -/
theorem NodeSim.ofTSide {tT tD : CExpr R₀.signature} {oT oD vbT vbD : ℕ} {lT lD : H} (h : 𝐓 tT oT vbT lT)
    (hsrc : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws tT oT)[j]? = some x → U x.1 →
      ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧ 𝐰 z (lm x.1) 1 ∧
        movesPerm (srcMoves T code act inProgram outP X ws lT tT vbT yT j) =
          movesPerm (srcMoves T code act inProgram outP X ws lD tD vbD yD j))
    (htgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws tT oT)[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws tD oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1)
    (htop : topCL code act inProgram outP tT ((yT.drop vbT).take (CExpr.varKinds tT).length) lT =
      topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD) :
    NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD tT tD oT oD vbT vbD lT lD :=
  ⟨hsrc, htgt, htop, h.bands, h.leaves⟩

end SymPlGH.Paper.Section14Record
