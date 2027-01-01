module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeJoin
public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree

/-!
# Node simulations up to the cups placed later (Section 14.10, Lemma 14.47)

A part of the disc with seams of the root can receive cups placed later in its front (a cup in a front, Section
14.10): the part in the written-out term of the root is then the part with those cups pushed into it. Its source is
unchanged, and the letters of its target move past the letters of the cups. `NodeSimS σ` is `NodeSim` with the target
compared at the places `σ k` of the target of the part, `σ` the map of the places of the target of the part before
the cups to its places after them (`insShift` for one cup, `DiscIns` for the cups placed in a disc).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Def

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A part of `cT` matched with a part of `cD` up to the cups placed later in the part of `cD`**: `NodeSim` with the
place `k` of the target of `tT` compared with the place `σ k` of the target of `tD`. -/
structure NodeSimS (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
    (cT cD : CExpr R₀.signature) (yT yD : List (Fin d)) (σ : ℕ → ℕ) (tT tD : CExpr R₀.signature)
    (oT oD vbT vbD : ℕ) (lT lD : H) : Prop where
  src : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws tT oT)[j]? = some x → U x.1 →
    ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧
      WireMove T code act inProgram outP X ws passes 1 cD yD z (lm x.1) 1 ∧
      movesPerm (srcMoves T code act inProgram outP X ws lT tT vbT yT j) =
        movesPerm (srcMoves T code act inProgram outP X ws lD tD vbD yD j)
  tgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws tT oT)[k]? = some x → U x.1 →
    ∃ z, ((runTgt ws tD oD)[σ k]?).map Prod.fst = some z ∧
      WireMove T code act inProgram outP X ws passes 1 cD yD (lm x.1) z 1
  top : topCL code act inProgram outP tT ((yT.drop vbT).take (CExpr.varKinds tT).length) lT =
    topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD
  bands : ∀ (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws tT oT)[i]? = some (A, B) →
    A[k]? = some a → B[k]? = some b → U a → U b →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm a) (lm b)
      (movesPerm (((compMoves T code act inProgram outP X ws lT tT vbT yT).getD i fun _ => []) k))
  leaves : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z →
    (∀ i k, st ≠ .band i k) → oT ≤ x.1 → x.1 < oT + leafCount tT → U x → U z →
    WireMove T code act inProgram outP X ws passes 1 cD yD (lm x) (lm z) 1

end Def

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {f g f' g' : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)} {σ τ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'
local notation "𝐒" => NodeSimS T code act inProgram outP X ws passes lm U c c' y y'
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 c' y'
local notation "𝐦" => compMoves T code act inProgram outP X ws

/-- A simulation is a simulation up to no cups. -/
theorem NodeSim.toS (h : 𝐍 f f' o o' vb vb' l l') : 𝐒 id f f' o o' vb vb' l l' :=
  ⟨h.src, h.tgt, h.top, h.bands, h.leaves⟩

/-- A simulation up to no cups is a simulation. -/
theorem NodeSimS.toSim (h : 𝐒 id f f' o o' vb vb' l l') : 𝐍 f f' o o' vb vb' l l' :=
  ⟨h.src, h.tgt, h.top, h.bands, h.leaves⟩

/-- The places of the target compared through an equal map. -/
theorem NodeSimS.congr_σ (h : 𝐒 σ f f' o o' vb vb' l l') (he : ∀ k, σ k = τ k) : 𝐒 τ f f' o o' vb vb' l l' :=
  ⟨h.src, fun k x hx hu => by rw [← he k]; exact h.tgt k x hx hu, h.top, h.bands, h.leaves⟩

private theorem nodeS_take {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).take m = (a.drop i).take m := by
  rw [List.take_take, min_eq_left (by omega)]

private theorem nodeS_drop {α : Type} (a : List α) (i m n : ℕ) :
    ((a.drop i).take (m+n)).drop m = (a.drop (i+m)).take n := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

private theorem nodeS_bands {r r' : H} {σf σg : ℕ → ℕ} (hf : 𝐒 σf f f' o o' vb vb' r r')
    (hg : 𝐒 σg g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (i : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ)
    (hi : (compPairs ws f o ++ compPairs ws g (o + leafCount f))[i]? = some (A, B))
    (ha : A[k]? = some a) (hb : B[k]? = some b) (hua : U a) (hub : U b) :
    𝐰 (lm a) (lm b)
      (movesPerm (((𝐦 r f vb y ++ 𝐦 l g (vb + nVars f) y).getD i fun _ => []) k)) := by
  have hlen := length_compMoves T code act inProgram outP X ws r f vb y o
  by_cases h : i < (compPairs ws f o).length
  · rw [List.getElem?_append_left h] at hi
    rw [List.getD_append _ _ _ _ (by omega)]
    exact hf.bands i A B k a b hi ha hb hua hub
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getD_append_right _ _ _ _ (by omega), hlen]
    exact hg.bands _ A B k a b hi ha hb hua hub

private theorem nodeS_leaves {r r' : H} {σf σg : ℕ → ℕ} (hf : 𝐒 σf f f' o o' vb vb' r r')
    (hg : 𝐒 σg g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (st : FlowStep) (x z : ℕ × ℕ) (hs : StepJoins ws passes c st x z)
    (hn : ∀ i k, st ≠ .band i k) (hlo : o ≤ x.1) (hhi : x.1 < o + (leafCount f + leafCount g))
    (hx : U x) (hz : U z) : 𝐰 (lm x) (lm z) 1 := by
  by_cases h : x.1 < o + leafCount f
  · exact hf.leaves st x z hs hn hlo h hx hz
  · exact hg.leaves st x z hs hn (by omega) (by omega) hx hz

/-- **A composite, the cups placed later in its second arm**: the first arm is simulated exactly (its target is inside
the part), the second up to the cups. -/
theorem NodeSimS.wireComp (hf : 𝐍 f f' o o' vb vb' l l')
    (hg : 𝐒 σ g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (hw : WireBands T code act inProgram outP X ws passes 1 c' y' l' (.comp f' g') o' vb')
    (htwist : permTwist (outP f) (outP g) l = permTwist (outP f') (outP g') l') :
    𝐒 σ (.comp f g) (.comp f' g') o o' vb vb' l l' where
  src j x hx hu := hf.src j x hx hu
  tgt j x hx hu := hg.tgt j x hx hu
  top := by
    have hgT := hg.top
    simp only [nVars] at hgT
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, nodeS_take, nodeS_drop,
      htwist, hf.top, hgT]
  bands i A B k a b hi ha hb hua hub := by
    cases i with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.getElem?_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨a', ha', hxa⟩ := hf.tgt k x hx hua
      obtain ⟨b', hb', hbz, hm⟩ := hg.src k z hz hub
      rw [← List.getElem?_map] at ha' hb'
      rw [compMoves, List.getD_cons_zero, hm]
      exact (hxa.trans_one_left (hw.here ha' hb')).trans_one_right hbz
    | succ i =>
      rw [compPairs, List.getElem?_cons_succ] at hi
      rw [compMoves, List.getD_cons_succ]
      exact nodeS_bands hf.toS hg i A B k a b hi ha hb hua hub
  leaves := nodeS_leaves hf.toS hg

/-- **The map of the places of the target of a tensor product** up to the cups placed later in its arms: the places of
the first arm by `σf`, those of the second after the `nD` places of the first arm of the part by `σg`; `nT` is the
number of places of the first arm of the expansion. -/
def tensorσ (nT nD : ℕ) (σf σg : ℕ → ℕ) (k : ℕ) : ℕ := if k < nT then σf k else nD + σg (k - nT)

/-- **A tensor product, the cups placed later in both arms.** -/
theorem NodeSimS.wireTensor {σf σg : ℕ → ℕ}
    (hf : 𝐒 σf f f' o o' vb vb' (permLift (outP g) l) (permLift (outP g') l'))
    (hg : 𝐒 σg g g' (o + leafCount f) (o' + leafCount f') (vb + nVars f) (vb' + nVars f') l l')
    (hletters : inLettersC X ws f = inLettersC X ws f')
    (hlift : permLift (inProgram f) (permLift (outP g) l) =
      permLift (inProgram f') (permLift (outP g') l'))
    (htwist : permTwist (inProgram f) (outP f) (permLift (outP g) l) =
      permTwist (inProgram f') (outP f') (permLift (outP g') l')) :
    𝐒 (tensorσ (runTgt ws f o).length (runTgt ws f' o').length σf σg)
      (.tensor f g) (.tensor f' g') o o' vb vb' l l' where
  src j x hx hu := by
    have hin : inLen ws f = inLen ws f' := by
      rw [← length_inLettersC X ws f, ← length_inLettersC X ws f', hletters]
    rw [runSrc] at hx ⊢
    by_cases h : j < inLen ws f
    · have h' : j < inLen ws f' := hin ▸ h
      rw [List.getElem?_append_left (by rwa [length_runSrc])] at hx
      rw [List.getElem?_append_left (by rwa [length_runSrc])]
      obtain ⟨z, hz, hw, hm⟩ := hf.src j x hx hu
      refine ⟨z, hz, hw, ?_⟩
      rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws l f g vb y j h,
        movesPerm_srcMoves_tensor T code act inProgram outP X ws l' f' g' vb' y' j h',
        hm, armMove, armMove, hg.top, hletters, hlift]
    · have h' : ¬ j < inLen ws f' := hin ▸ h
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc] at hx
      rw [List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc, ← hin]
      obtain ⟨z, hz, hw, hm⟩ := hg.src (j - inLen ws f) x hx hu
      refine ⟨z, hz, hw, ?_⟩
      rw [srcMoves, ite_eq_right h, srcMoves, ite_eq_right h', ← hin]
      exact hm
  tgt k x hx hu := by
    rw [runTgt] at hx ⊢
    unfold tensorσ
    by_cases h : k < (runTgt ws f o).length
    · rw [List.getElem?_append_left h] at hx
      simp only [h, ↓reduceIte]
      obtain ⟨z, hz, hw⟩ := hf.tgt k x hx hu
      refine ⟨z, ?_, hw⟩
      have hlt : σf k < (runTgt ws f' o').length := by
        rcases hq : (runTgt ws f' o')[σf k]? with _ | q
        · rw [hq] at hz; simp at hz
        · exact (List.getElem?_eq_some_iff.mp hq).1
      rw [List.getElem?_append_left hlt]
      exact hz
    · rw [List.getElem?_append_right (by omega)] at hx
      simp only [h, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hg.tgt _ x hx hu
  top := by
    have hgT := hg.top
    simp only [nVars] at hgT
    simp only [topCL, nVars, CExpr.varKinds, List.length_append, nodeS_take, nodeS_drop,
      htwist, hf.top, hgT]
  bands := nodeS_bands hf hg
  leaves := nodeS_leaves hf hg


section Transfer

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

local notation "𝐒'" => NodeSimS T code act (inPC T X ws) (outPC T X ws) X ws passes lm U c c' y y'

/-- **The part of `cD` replaced by one with the same letters at its boundary and agreeing data** (`InsAgree`): the
simulation stays, the places of the target compared through `τ` where `σ` read the same letters. -/
theorem NodeSimS.transfer {g'' : CExpr R₀.signature} {oD : ℕ}
    (h : 𝐒' σ f g' o o' vb vb' l l')
    (hs : (runSrc ws g' o').map Prod.fst = (runSrc ws g'' oD).map Prod.fst)
    (ht : ∀ k, ((runTgt ws g' o')[σ k]?).map Prod.fst = ((runTgt ws g'' oD)[τ k]?).map Prod.fst)
    (ha : InsAgree T code act X ws g' g'') : 𝐒' τ f g'' o oD vb vb' l l' where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := h.src j x hx hu
    have hj : j < inLen ws g' := by
      rw [← length_runSrc ws g' o']
      rcases hq : (runSrc ws g' o')[j]? with _ | q
      · rw [hq] at hz; simp at hz
      · exact (List.getElem?_eq_some_iff.mp hq).1
    refine ⟨z, ?_, hw, hm.trans (ha.src l' vb' y' j hj)⟩
    rw [← List.getElem?_map, ← hs, List.getElem?_map]
    exact hz
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := h.tgt k x hx hu
    exact ⟨z, (ht k) ▸ hz, hw⟩
  top := by
    have h1 := h.top
    have h2 := ha.top (y'.drop vb') l'
    simp only [nVars] at h2
    rw [h1, h2]
  bands := h.bands
  leaves := h.leaves

end Transfer

end SymPlGH.Paper.Section14Record

/-! ## The cups placed in a disc -/

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- **The places of a string after a cup of `m` letters is placed at `n`**: the places before `n` stay, the others move
by `m`. -/
def insShift (n m j : ℕ) : ℕ := if j < n then j else j + m

/-- **A disc with cups placed in its front**, and the map of the places of the front of the disc to the places of the
front after the cups. -/
inductive DiscIns : Disc W A → Disc W A → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) : DiscIns d d id
  | cup {d F : Disc W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      DiscIns d F σ → DiscIns d (F.insertCup K n X) (insShift n (2 * X.length) ∘ σ)

/-- **A construction (C1) with cups placed in its front.** -/
inductive BodyIns : Body W A → Body W A → (ℕ → ℕ) → Prop
  | refl (b : Body W A) : BodyIns b b id
  | cup {b B : Body W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      BodyIns b B σ → BodyIns b (B.insertCup K n X) (insShift n (2 * X.length) ∘ σ)


/-- **A disc with cups placed at places of its front where a cup can be placed** (`Disc.Placeable`), with the map of
the places of the front. -/
inductive DiscInsP : Disc W A → Disc W A → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) : DiscInsP d d id
  | cup {d F : Disc W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      DiscInsP d F σ → F.Placeable K n → DiscInsP d (F.insertCup K n X) (insShift n (2 * X.length) ∘ σ)

/-- **A construction (C1) with cups placed at places of its front where a cup can be placed.** -/
inductive BodyInsP : Body W A → Body W A → (ℕ → ℕ) → Prop
  | refl (b : Body W A) : BodyInsP b b id
  | cup {b B : Body W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      BodyInsP b B σ → B.Placeable K n → BodyInsP b (B.insertCup K n X) (insShift n (2 * X.length) ∘ σ)

variable {K}

theorem DiscInsP.toIns {d F : Disc W A} {σ : ℕ → ℕ} (h : DiscInsP K d F σ) : DiscIns K d F σ := by
  induction h with
  | refl => exact .refl _
  | cup n X _ _ ih => exact .cup n X ih

theorem BodyInsP.toIns {b B : Body W A} {σ : ℕ → ℕ} (h : BodyInsP K b B σ) : BodyIns K b B σ := by
  induction h with
  | refl => exact .refl _
  | cup n X _ _ ih => exact .cup n X ih

end SymPlGH.Paper.Section14Composite
