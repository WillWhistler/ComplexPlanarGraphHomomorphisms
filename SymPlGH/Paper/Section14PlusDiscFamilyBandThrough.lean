module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInsert
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt

/-!
# The two ends of a band through the middle of a composite (Lemma 14.36)

The two outside arms keep their own runs, and the left letter passes the top of the middle expression at its variable
offset (`WireBands.bandEnds`; `WireBands.bandEnds_zero` when the first arm has no variables).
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

variable {i₁ i₂ b : CExpr R₀.signature} {a a' : ℕ × ℕ} {n j r : ℕ}

local notation "𝐭" => CExpr.tensor i₁ (.tensor b i₂)
local notation "𝐫" => CExpr.tensor b i₂
local notation "𝐩" => topCL code act inProgram outP b
  ((y.drop (vb + nVars f + nVars i₁)).take (nVars b)) (permLift (outP i₂) l)
local notation "𝐏" => topCL code act inProgram outP b
  ((y.drop (vb + nVars f)).take (nVars b)) (permLift (outP i₂) l)
local notation "𝐣" => (T.word (inLettersC X ws i₁)
  (permLift (inProgram i₁) (permLift (outP (𝐫)) l)))[j]?

/-- The two outside arms preserve their own runs. The left letter passes the
top of the middle expression at its actual variable offset. -/
theorem WireBands.bandEnds (h : 𝐛 l (.comp f (𝐭)) o vb) (hact : ∀ t, act t 1 = 1)
    (hfree₁ : OccFree i₁ = true) (hfree₂ : OccFree i₂ = true)
    (heq₁ : ∀ t, runSrc ws i₁ t = runTgt ws i₁ t) (heq₂ : ∀ t, runSrc ws i₂ t = runTgt ws i₂ t)
    (hlen : inLen ws i₁ = n) (ht₁ : ∀ t, (runTgt ws i₁ t).length = n)
    (ht₂ : ∀ t, (runTgt ws i₂ t).length = n)
    (hb : inLen ws b = 0) (hb' : ∀ t, runSrc ws b t = [])
    (hj : j < n) (hr : r < n)
    (ha : ((runTgt ws f o).map Prod.fst)[j]? = some a)
    (ha' : ((runTgt ws f o).map Prod.fst)[n + r]? = some a')
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐞) (.comp f (𝐭)) o fr)
    {k : ℕ} (hk : (runTgt ws b (o + leafCount f + leafCount i₁)).length = k) :
    (∃ w, 𝐰 a w (moveAtOpt (𝐩) (𝐣)) ∧ turn w (fr.getD j 0)) ∧
      (∃ w, 𝐰 a' w 1 ∧ turn w (fr.getD (n + k + r) 0)) := by
  constructor
  · obtain ⟨u,hu⟩ : ∃ u, ((runTgt ws i₁ (o + leafCount f)).map Prod.fst)[j]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rwa [List.length_map, ht₁])⟩
    have hs : ((runSrc ws (𝐭) (o + leafCount f)).map Prod.fst)[j]? = some u := by
      rw [runSrc, List.map_append, heq₁, List.getElem?_append_left (by rwa [List.length_map, ht₁])]
      exact hu
    have hw := h.here ha hs
    have hj' : j < inLen ws i₁ := by rwa [hlen]
    have hl : nVars b ≤ nVars (𝐫) := by
      simp only [nVars, CExpr.varKinds, List.length_append, Nat.le_add_right]
    rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws _ _ _ _ _ _ hj',
      movesPerm_srcMoves_occFree T code act inProgram outP X ws hact i₁ hfree₁,
      one_mul, armMove, topCL_tensor_free_right code act inProgram outP hact b i₂ hfree₂,
      List.take_take, min_eq_left hl] at hw
    apply FeedsTurn.along _ hw
    apply hfr j
    rw [runTgt, runTgt, List.map_append, List.getElem?_append_left (by rwa [List.length_map, ht₁])]
    exact hu
  · obtain ⟨u,hu⟩ : ∃ u, ((runTgt ws i₂ (o + leafCount f + leafCount i₁ + leafCount b)).map Prod.fst)[r]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rwa [List.length_map, ht₂])⟩
    have hs : ((runSrc ws (𝐭) (o + leafCount f)).map Prod.fst)[n + r]? = some u := by
      rw [runSrc, runSrc, hb', List.nil_append, heq₁, heq₂, List.map_append,
        List.getElem?_append_right (by rw [List.length_map, ht₁]; omega),
        List.length_map, ht₁, Nat.add_sub_cancel_left]
      exact hu
    have hw := h.here ha' hs
    rw [srcMoves, ite_eq_right (by rw [hlen]; omega), srcMoves, ite_eq_right (by rw [hb]; omega),
      movesPerm_srcMoves_occFree T code act inProgram outP X ws hact i₂ hfree₂] at hw
    apply FeedsTurn.along _ hw
    apply hfr (n + k + r)
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by rw [List.length_map, ht₁]; omega),
      List.length_map, ht₁, List.getElem?_append_right (by rw [List.length_map, hk]; omega),
      List.length_map, hk, show n + k + r - n - k = r by omega]
    exact hu

/-- When the first arm has no variables the middle starts directly after the prefix. -/
theorem WireBands.bandEnds_zero (h : 𝐛 l (.comp f (𝐭)) o vb) (hact : ∀ t, act t 1 = 1)
    (hfree₁ : OccFree i₁ = true) (hfree₂ : OccFree i₂ = true)
    (heq₁ : ∀ t, runSrc ws i₁ t = runTgt ws i₁ t) (heq₂ : ∀ t, runSrc ws i₂ t = runTgt ws i₂ t)
    (hlen : inLen ws i₁ = n) (ht₁ : ∀ t, (runTgt ws i₁ t).length = n)
    (ht₂ : ∀ t, (runTgt ws i₂ t).length = n)
    (hb : inLen ws b = 0) (hb' : ∀ t, runSrc ws b t = [])
    (hj : j < n) (hr : r < n)
    (ha : ((runTgt ws f o).map Prod.fst)[j]? = some a)
    (ha' : ((runTgt ws f o).map Prod.fst)[n + r]? = some a')
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐞) (.comp f (𝐭)) o fr)
    {k : ℕ} (hk : (runTgt ws b (o + leafCount f + leafCount i₁)).length = k)
    (hzero : nVars i₁ = 0) :
    (∃ w, 𝐰 a w (moveAtOpt (𝐏) (𝐣)) ∧ turn w (fr.getD j 0)) ∧
      (∃ w, 𝐰 a' w 1 ∧ turn w (fr.getD (n + k + r) 0)) := by
  simpa only [hzero, Nat.add_zero] using
    h.bandEnds hact hfree₁ hfree₂ heq₁ heq₂ hlen ht₁ ht₂ hb hb' hj hr ha ha' hfr hk


end SymPlGH.Paper.Section14Record
