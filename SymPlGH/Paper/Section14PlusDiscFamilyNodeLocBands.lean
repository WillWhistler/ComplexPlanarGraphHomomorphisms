module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-! The bands of a local expression written at two different leaf offsets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cD e : CExpr R₀.signature} {yT yD : List (Fin d)} {oT oD vbT vbD : ℕ} {l : H}

/-- The local offset map takes each eligible band to the same band in the disc. -/
theorem wireLoc_bands
    (hw : WireBands T code act inProgram outP X ws passes 1 cD yD l e oD vbD)
    (hm : compMoves T code act inProgram outP X ws l e vbT yT =
      compMoves T code act inProgram outP X ws l e vbD yD)
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → U x → lm x = (oD + (x.1 - oT), x.2)) :
    ∀ (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws e oT)[i]? = some (A, B) →
      A[k]? = some a → B[k]? = some b → U a → U b →
      WireMove T code act inProgram outP X ws passes 1 cD yD (lm a) (lm b)
        (movesPerm (((compMoves T code act inProgram outP X ws l e vbT yT).getD i fun _ => []) k)) := by
  intro i A B k a b hi ha hb hua hub
  rw [compPairs_offset, List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨⟨A₀, B₀⟩, h₀, hAB⟩ := hi
  simp only [Prod.mk.injEq] at hAB
  rcases hAB with ⟨rfl, rfl⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha hb
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  have hshift (x : ℕ × ℕ) (hx : x.1 < 0 + leafCount e) (hu : U (shiftL oT x)) :
      lm (shiftL oT x) = shiftL oD x := by
    rw [hlm _ (by simp [shiftL]) (by simp only [shiftL]; omega) hu]
    simp [shiftL, Nat.add_comm]
  obtain ⟨hA, hB⟩ := compPairs_bound ws e 0 (List.mem_of_getElem? h₀)
  rw [hshift _ (hA _ (List.mem_of_getElem? ha₀)) hua, hshift _ (hB _ (List.mem_of_getElem? hb₀)) hub, hm]
  refine hw i (A₀.map (shiftL oD)) (B₀.map (shiftL oD)) ?_ k _ _ ?_ ?_
  · rw [compPairs_offset, List.getElem?_map, h₀]; rfl
  · rw [List.getElem?_map, ha₀]; rfl
  · rw [List.getElem?_map, hb₀]; rfl


end SymPlGH.Paper.Section14Record
