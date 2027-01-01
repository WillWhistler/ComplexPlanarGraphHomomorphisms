module

public import SymPlGH.Paper.Section14PlusDiscRotShape

/-!
# The two halves of the simulation at the map of a rotated form (Section 14.10, Lemma 14.47)

The expansion of the map of a rotated form is `(1_S ⊗ cup_Q) ; ((G ⊗ 1_P) ; ((1_Q ⊗ (x_J ⊗ 1_P)) ; D))`: the identities
of the sources of the sides beside the cups of the dual ports, the sides `G` beside the identities of the ports, the map
of the form between the identities of the dual ports and of the ports, and the caps with the identities of the rest of
the target. Its simulation by its disc splits along the wires:

* **the sides and the seams** (`RotSidesHalf`): the steps of `1_S` and of `G` (the wires of the sides, their transports
  past the dual ports and the ports crossing them), the bands from `1_S` into `G`, the bands from `G` into the source
  of `x_J` (through the adjoints of the inclusions and the simulation of `x_J` at its source), and the source of the
  node;
* **the ports, the wraps and the top label** (`RotPortsHalf`): the steps of `cup_Q`, `1_P`, `1_Q`, `1_P` and `D`, the
  bands from `cup_Q` into `G ⊗ 1_P`, the bands from `G ⊗ 1_P` into `1_Q` and `1_P` (through the crossings and the wraps
  of the disc), the bands from the target of `1_Q ⊗ (x_J ⊗ 1_P)` into `D`, the target of the node and its top label.

Together, with the simulation of `x_J`, they give the simulation of the node (`nodeSim_rotHalves`).

The letters of the expansion are carried to the letters of the disc letter by letter (`LetterPart.ext rotOneTag`, read
by `extMapOne`): an entry `[p, dl, dp]` at the leaf `o` of `D⁺` and the leaf `base` of the disc takes the letter `(o, p)`
to the letter `(base + dl, dp)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letter entries of one letter -/

/-- The tag of the entries of one letter. -/
def rotOneTag : ℕ := 1

/-- **The letter of the disc for an entry of one letter**: the entry `[p, dl, dp]` at the leaf `oT` of `D⁺` and the leaf
`base` of the disc takes the letter `(oT, p)` to `(base + dl, dp)`; other tags and letters have no image here. -/
def extMapOne (base oT tag : ℕ) (args : List ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if tag = rotOneTag ∧ x = (oT, args.getD 0 0) then some (base + args.getD 1 0, args.getD 2 0) else none

theorem extMapOne_eq {base oT p dl dp : ℕ} : extMapOne base oT rotOneTag [p, dl, dp] (oT, p) = some (base + dl, dp) := by
  simp [extMapOne]

theorem extMapOne_ne {base oT p dl dp : ℕ} {x : ℕ × ℕ} (hx : x ≠ (oT, p)) :
    extMapOne base oT rotOneTag [p, dl, dp] x = none := by
  simp [extMapOne, hx]

/-! ## The halves -/

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
  (cT cD : CExpr R₀.signature) (yT yD : List (Fin d))
  (S Cq G P₁ Q J P Dd tD : CExpr R₀.signature) (o vb oD vbD : ℕ) (l lD : H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓" => TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X ws
/-- The expansion of the node. -/
local notation "𝐄" => CExpr.comp (.tensor S Cq) (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd))
/-- The leaf of `G ⊗ 1_P`. -/
local notation "𝐨𝐁" => o + leafCount (CExpr.tensor S Cq)
/-- The leaf of `1_Q ⊗ (x_J ⊗ 1_P)`. -/
local notation "𝐨𝐂" => o + leafCount (CExpr.tensor S Cq) + leafCount (CExpr.tensor G P₁)
/-- The first variable of `1_Q ⊗ (x_J ⊗ 1_P)`. -/
local notation "𝐯𝐂" => vb + nVars (CExpr.tensor S Cq) + nVars (CExpr.tensor G P₁)

/-- **The half of the sides and the seams**: the steps of the identities of the sources of the sides and of the sides,
the bands from those identities into the sides (the places of the sources of the sides), the bands from the sides into
the source of the map of the form, and the source of the node. -/
structure RotSidesHalf : Prop where
  sides : 𝐓 S o vb (permLift (outP Cq) l)
  g : 𝐓 G 𝐨𝐁 (vb + nVars (CExpr.tensor S Cq)) (permLift (outP P₁) l)
  band1 : ∀ (k : ℕ) (a b : ℕ × ℕ), k < (runTgt ws S o).length →
    ((runTgt ws (.tensor S Cq) o).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) 𝐨𝐁).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b)
      (movesPerm (𝐬 l (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) (vb + nVars (CExpr.tensor S Cq)) yT k))
  band2 : ∀ (k : ℕ) (a b : ℕ × ℕ), (runSrc ws Q 𝐨𝐂).length ≤ k →
    k < (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length →
    ((runTgt ws (.tensor G P₁) 𝐨𝐁).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor Q (.tensor J P)) Dd) 𝐨𝐂).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b) (movesPerm (𝐬 l (.comp (.tensor Q (.tensor J P)) Dd) 𝐯𝐂 yT k))
  src : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws 𝐄 o)[j]? = some x → U x.1 →
    ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧ 𝐰 z (lm x.1) 1 ∧
      movesPerm (𝐬 l 𝐄 vb yT j) = movesPerm (𝐬 lD tD vbD yD j)

/-- **The half of the ports, the wraps and the top label**: the steps of the cups of the dual ports, of the identities of
the ports and of the dual ports and of the caps, the bands from the cups into the sides (the places of the dual ports
and the ports), the bands from the sides into the identities of the dual ports and of the ports, the bands into the
caps, the target of the node and its top label. -/
structure RotPortsHalf : Prop where
  cups : 𝐓 Cq (o + leafCount S) (vb + nVars S) l
  ports₁ : 𝐓 P₁ (𝐨𝐁 + leafCount G) (vb + nVars (CExpr.tensor S Cq) + nVars G) l
  q : 𝐓 Q 𝐨𝐂 𝐯𝐂 (permLift (outP (.tensor J P)) l)
  p : 𝐓 P (𝐨𝐂 + leafCount Q + leafCount J) (𝐯𝐂 + nVars Q + nVars J) l
  caps : 𝐓 Dd (𝐨𝐂 + leafCount (CExpr.tensor Q (.tensor J P))) (𝐯𝐂 + nVars (CExpr.tensor Q (.tensor J P))) l
  band1 : ∀ (k : ℕ) (a b : ℕ × ℕ), (runTgt ws S o).length ≤ k →
    ((runTgt ws (.tensor S Cq) o).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) 𝐨𝐁).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b)
      (movesPerm (𝐬 l (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) (vb + nVars (CExpr.tensor S Cq)) yT k))
  band2 : ∀ (k : ℕ) (a b : ℕ × ℕ),
    (k < (runSrc ws Q 𝐨𝐂).length ∨ (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length ≤ k) →
    ((runTgt ws (.tensor G P₁) 𝐨𝐁).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor Q (.tensor J P)) Dd) 𝐨𝐂).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b) (movesPerm (𝐬 l (.comp (.tensor Q (.tensor J P)) Dd) 𝐯𝐂 yT k))
  band3 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt ws (.tensor Q (.tensor J P)) 𝐨𝐂).map Prod.fst)[k]? = some a →
    ((runSrc ws Dd (𝐨𝐂 + leafCount (CExpr.tensor Q (.tensor J P)))).map Prod.fst)[k]? = some b → U a → U b →
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l Dd (𝐯𝐂 + nVars (CExpr.tensor Q (.tensor J P))) yT k))
  tgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws 𝐄 o)[k]? = some x → U x.1 →
    ∃ z, ((runTgt ws tD oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1
  top : topCL code act inProgram outP 𝐄 ((yT.drop vb).take (CExpr.varKinds 𝐄).length) l =
    topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD

variable {T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD}

/-- **The map of a rotated form simulated by its disc, from the two halves** and the simulation of the map of the
form. -/
theorem nodeSim_rotHalves {dJ : CExpr R₀.signature} {oJD vbJD : ℕ} {lJD : H}
    (hJ : 𝐍 J dJ (𝐨𝐂 + leafCount Q) oJD (𝐯𝐂 + nVars Q) vbJD (permLift (outP P) l) lJD)
    (hS : RotSidesHalf T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD)
    (hP : RotPortsHalf T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD) :
    𝐍 𝐄 tD o oD vb vbD l lD := by
  refine nodeSim_rotShape (TSideSim.tensor hS.sides hP.cups) (TSideSim.tensor hS.g hP.ports₁) hP.q hJ hP.p hP.caps
    (fun k a b ha hb hua hub => ?_) (fun k a b ha hb hua hub => ?_) hP.band3 hS.src hP.tgt hP.top
  · by_cases hk : k < (runTgt ws S o).length
    · exact hS.band1 k a b hk ha hb hua hub
    · exact hP.band1 k a b (by omega) ha hb hua hub
  · by_cases hk : (runSrc ws Q 𝐨𝐂).length ≤ k ∧
        k < (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length
    · exact hS.band2 k a b hk.1 hk.2 ha hb hua hub
    · exact hP.band2 k a b (by omega) ha hb hua hub

end SymPlGH.Paper.Section14Record
