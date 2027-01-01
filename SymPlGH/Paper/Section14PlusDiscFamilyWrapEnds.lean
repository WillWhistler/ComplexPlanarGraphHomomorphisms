module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapThrough

/-!
# The two ends of the cup of a wrap by one letter (Lemma 14.51, proof of Lemma 14.36)

Both readers inside the cup of a wrap by one letter are on one carrier, joined to the two identity wires below it with
trivial action (`WireBands.cup_gate`); with the empty port the path to the first front slot carries the inside top and
the path to the far dual slot the identity (`WireBands.cup_ends`).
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

/-- Both reads inside the one-letter cup are on the same carrier. The two identity
wires immediately below the cup connect to it with trivial action. -/
theorem WireBands.cup_gate (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : (portWordAt ws p).length = 0)
    (hu : (portWordAt ws u).length = 1) (hv : (portWordAt ws v).length = 1) :
    𝐰 (o + 1, 0) (o + leafCount (𝐂), 0) 1 ∧
    𝐰 (o + 1, 0) (o + leafCount (𝐂) + 1, 0) 1 := by
  have hi (k : ℕ) : movesPerm (𝐬 l (.comp (𝐈) (𝐭)) (vb + nVars (𝐂)) y k) = 1 := by
    rw [srcMoves]
    exact movesPerm_srcMoves_occFree T code act inProgram outP X ws hact (𝐈) rfl _ _ _ _
  constructor
  · rw [← hi 0]
    apply h.here <;> simp [runTgt, runSrc, lettersAt, hp, hu, hv, leafCount]
  · rw [← hi 1]
    apply h.here <;> simp [runTgt, runSrc, lettersAt, hp, hu, hv, leafCount]

/-- In a wrap with an empty port, the path to the first front slot carries
the inside top. The path to the far dual slot carries the identity. -/
theorem WireBands.cup_ends (h : 𝐛 l (𝐖) o vb) (hact : ∀ t, act t 1 = 1)
    (hp : (portWordAt ws p).length = 0)
    (hu : (portWordAt ws u).length = 1) (hv : (portWordAt ws v).length = 1)
    (hb : inLen ws b = 0) (hb' : ∀ j, runSrc ws b j = [])
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐞) (𝐖) o fr)
    {k : ℕ} (hk : ∀ j, (runTgt ws b j).length = k) :
    (∃ w, 𝐰 (o + 1, 0) w (moveAtOpt (𝐠) (𝐀)[0]?) ∧ turn w (fr.getD 0 0)) ∧
      (∃ w, 𝐰 (o + 1, 0) w 1 ∧ turn w (fr.getD (1 + k) 0)) := by
  obtain ⟨hL, hR⟩ := h.cup_gate hact hp hu hv
  obtain ⟨⟨t, ht, tt⟩, ⟨s, hs, ts⟩⟩ := h.comp_right.ends hact hu hv hb hb'
    (a := (o + leafCount (𝐂), 0)) (a' := (o + leafCount (𝐂) + 1, 0))
    (by simp [runTgt, hu, hv, lettersAt, leafCount])
    (by simp [runTgt, hu, hv, lettersAt, leafCount])
    hfr.comp_right (hk _)
  have hC : nVars (𝐂) = 0 := rfl
  have hI : nVars (𝐈) = 0 := rfl
  refine ⟨⟨t, ?_, tt⟩, ⟨s, ?_, ts⟩⟩
  · simpa only [hC, hI, Nat.add_zero, mul_one] using hL.trans ht
  · simpa only [mul_one] using hR.trans hs

end SymPlGH.Paper.Section14Record
