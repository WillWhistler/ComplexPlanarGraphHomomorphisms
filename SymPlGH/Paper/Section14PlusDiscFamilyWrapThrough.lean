module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInsert

/-!
# The two endpoint paths of a band through the arms of a composite (Lemma 14.36)

The left input passes the top of the whole right arm, whose final identity has trivial top, so it reads the top of the
inner disc at the right lift of that disc (`WireBands.leftArm`); the dual end enters neither left arm
(`WireBands.rightArm`); together they give the two endpoint paths (`WireBands.ends`).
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

/-- The left input passes the top of the entire right arm. Its final identity
has trivial top, leaving the top of the inner disc at the right lift of that disc. -/
theorem WireBands.leftArm (h : 𝐛 l (.comp f (𝐭)) o vb) (hact : ∀ t, act t 1 = 1)
    (hu : (portWordAt ws u).length = 1)
    (ha : ((runTgt ws f o).map Prod.fst)[0]? = some a) :
    𝐰 a (o + leafCount f, 0)
      (moveAtOpt (𝐩) (T.word (inLettersC X ws (𝐢))
        (permLift (inProgram (𝐢)) (permLift (outP (𝐫)) l)))[0]?) := by
  have hb : ((runSrc ws (𝐭) (o + leafCount f)).map Prod.fst)[0]? = some (o + leafCount f, 0) := by
    simp [runSrc, lettersAt, hu]
  have hw := h.here ha hb
  have hl : 0 < inLen ws (𝐢) := by simp only [inLen, hu]; decide
  rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws _ _ _ _ _ _ hl] at hw
  simpa only [srcMoves, movesPerm, one_mul, armMove, topCL, hact, mul_one, nVars,
    CExpr.varKinds, List.length_nil, List.length_append, Nat.add_zero, List.take_take, min_self] using hw

/-- The dual end enters neither left arm. -/
theorem WireBands.rightArm (h : 𝐛 l (.comp f (𝐭)) o vb)
    (hu : (portWordAt ws u).length = 1) (hv : (portWordAt ws v).length = 1)
    (hb : inLen ws b = 0) (hb' : ∀ j, runSrc ws b j = [])
    (ha : ((runTgt ws f o).map Prod.fst)[1]? = some a) :
    𝐰 a (o + leafCount f + 1 + leafCount b, 0) 1 := by
  have hs : ((runSrc ws (𝐭) (o + leafCount f)).map Prod.fst)[1]? =
      some (o + leafCount f + 1 + leafCount b, 0) := by
    simp [runSrc, lettersAt, hu, hv, hb', leafCount]
  have hw := h.here ha hs
  simpa only [srcMoves, inLen, hu, hb, lt_self_iff_false, ↓reduceIte, Nat.sub_self, movesPerm] using hw

/-- Extract the two endpoint paths from the last band and the front. -/
theorem WireBands.ends (h : 𝐛 l (.comp f (𝐭)) o vb) (hact : ∀ t, act t 1 = 1)
    (hu : (portWordAt ws u).length = 1) (hv : (portWordAt ws v).length = 1)
    (hb : inLen ws b = 0) (hb' : ∀ j, runSrc ws b j = [])
    (ha : ((runTgt ws f o).map Prod.fst)[0]? = some a) (ha' : ((runTgt ws f o).map Prod.fst)[1]? = some a')
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐞) (.comp f (𝐭)) o fr)
    {k : ℕ} (hk : (runTgt ws b (o + leafCount f + 1)).length = k) :
    (∃ w, 𝐰 a w (moveAtOpt (𝐩) (T.word (inLettersC X ws (𝐢))
          (permLift (inProgram (𝐢)) (permLift (outP (𝐫)) l)))[0]?) ∧ turn w (fr.getD 0 0)) ∧
      (∃ w, 𝐰 a' w 1 ∧ turn w (fr.getD (1 + k) 0)) := by
  constructor
  · apply FeedsTurn.along _ (h.leftArm hact hu ha)
    apply hfr 0
    simp [runTgt, lettersAt, hu]
  · apply FeedsTurn.along _ (h.rightArm hu hv hb hb' ha')
    apply hfr (1 + k)
    simp only [runTgt, List.map_append, lettersAt, hu, hv, leafCount]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hk])]
    simp [hk]

end SymPlGH.Paper.Section14Record
