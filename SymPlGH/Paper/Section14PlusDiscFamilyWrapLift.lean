module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapEnds
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14PlusWrapPosition

/-!
# The move over the band of a wrap by one letter (Lemma 14.51, proof of Lemma 14.36)

The move over the band is the action of the top label of the inner disc at the lift of the left slot, and the right
slot is unchanged (`WireBands.cup_ends_lift`).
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

  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d))


set_option quotPrecheck false
set_option hygiene false

local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X ws passes ρ c y

variable {T code act inProgram outP X ws passes ρ c y}
  {turn : ℕ × ℕ → ℕ → Prop} {f g : CExpr R₀.signature} {l : H} {o vb : ℕ}
local notation "𝐞" => FeedsTurn T code act inProgram outP X ws passes ρ c y turn


variable {u v : ℕ × Bool} {b : CExpr R₀.signature} {a a' : ℕ × ℕ}
local notation "𝐢" => CExpr.identity (S := R₀.signature) u
local notation "𝐣" => CExpr.identity (S := R₀.signature) v
local notation "𝐭" => CExpr.tensor (𝐢) (.tensor b (𝐣))
local notation "𝐫" => CExpr.tensor b (𝐣)
local notation "𝐩" => topCL code act inProgram outP b ((y.drop (vb + nVars f)).take (nVars b))
  (permLift (outP (𝐣)) l)
local notation "𝐬" => srcMoves T code act inProgram outP X ws


variable {p : ℕ × Bool}
local notation "𝐂" => CExpr.tensor (CExpr.identity (S := R₀.signature) p) (.cup u)
local notation "𝐈" => CExpr.tensor (𝐢) (𝐣)
local notation "𝐖" => CExpr.comp (𝐂) (.comp (𝐈) (𝐭))
local notation "𝐀" => T.word (inLettersC X ws (𝐢)) (permLift (inProgram (𝐢)) (permLift (outP (𝐫)) l))
local notation "𝐠" => topCL code act inProgram outP b ((y.drop vb).take (nVars b)) (permLift (outP (𝐣)) l)


open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
local notation "𝐥" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐖𝐦" => WireMove T code act (𝐥) (𝐨) X ws passes ρ c y
local notation "𝐖𝐛" => WireBands T code act (𝐥) (𝐨) X ws passes ρ c y
local notation "𝐖𝐞" => FeedsTurn T code act (𝐥) (𝐨) X ws passes ρ c y turn

set_option maxHeartbeats 700000 in
/-- The move over the band is exactly the action of the top label of the
inner disc at the left slot's own lift. The right slot is unchanged. -/
theorem WireBands.cup_ends_lift (h : 𝐖𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : (portWordAt ws p).length = 0)
    {x x' : Letter} (hu : portWordAt ws u = [x]) (hv : portWordAt ws v = [x'])
    {vd : List (Fin R₀.letters)} (hb : CExpr.Typed X ws b [] vd)
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐖𝐞) (𝐖) o fr)
    {g : RT.Perms}
    (hg : topCL code act (𝐥) (𝐨) b ((y.drop vb).take (nVars b)) (permLift ((𝐨) (𝐣)) l) = g) :
    (∃ w, 𝐖𝐦 (o + 1, 0) w (moveAtEquiv g (T.lo (leftLift T.σ [X.letterOf x]
      (leftLift T.σ (vd ++ [X.letterOf x']) l)) (X.letterOf x))) ∧ turn w (fr.getD 0 0)) ∧
      (∃ w, 𝐖𝐦 (o + 1, 0) w 1 ∧ turn w (fr.getD (1 + vd.length) 0)) := by
  have hs (i : ℕ) : runSrc ws b i = [] := List.length_eq_zero_iff.mp (hb.lengths i).1
  have ht (i : ℕ) : (runTgt ws b i).length = vd.length := (hb.lengths i).2
  obtain ⟨ed, ps, he⟩ := hb
  have hil : inLen ws b = 0 := (inLen_spec X ws b he).symm
  have hw := h.cup_ends hact hp (by rw [hu]; rfl) (by rw [hv]; rfl) hil hs hfr ht
  rw [hg] at hw
  have ho : outLettersC X ws b = vd := (outLettersC_spec X ws b he).symm
  have hA : (T.word (inLettersC X ws (𝐢))
      (permLift ((𝐥) (𝐢)) (permLift ((𝐨) (𝐫)) l)))[0]? =
      some (T.lo (leftLift T.σ [X.letterOf x] (leftLift T.σ (vd ++ [X.letterOf x']) l)) (X.letterOf x)) := by
    simp only [inPC, outPC, inLettersC, outLettersC, hu, hv, List.map_cons, List.map_nil, ho,
      LiftedLetters.word, List.getElem?_cons_zero]
    rfl
  rw [hA] at hw
  exact hw

end SymPlGH.Paper.Section14Record
