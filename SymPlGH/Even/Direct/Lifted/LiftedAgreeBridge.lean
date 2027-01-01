module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveFinal
public import SymPlGH.Even.Direct.RankedCapsMatched

/-!
# The agreement and the read entries at the caps at the lifts, as properties of the states at the caps

Lemmas 14.23 and 14.34, read in the labelled frame.
The paired runs at the caps of the elimination agree at the lifts (`AgreeAllL`), and the read entries hold at the caps
(`LiveAllL`), exactly when the states at the caps have the property of the cap at the lift and the row of the node the
step produces (`CapAllPL`): the two step conditions read the states at the caps of the steps as `CapStepP` does, at the
lift `stepCapLift` and the row `capRowL` of the step (`agreeAllL_iff_capAllPL`, `liveAllL_iff_capAllPL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Bridge

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H) (P : DecoProgram)
  (mr : MemberReading R₀ RT) (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- The row of the node one step of the elimination produces. -/
def capRowL (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) : List (ℕ × Bool) :=
  match fuseSplit nodes with
  | some (p, x, y, _) => (fuseNodesW segs e0 addr ent p.1 p.2 x y).1
  | none =>
      match capSplit nodes with
      | some (p, x, _) => (capLoopW segs e0 addr ent p.1 p.2 x).1
      | none => []

/-- **A property of the states at the caps of the first `k` steps of the elimination at the lifts**: at the lift of the
elimination and the row of the node each step produces. -/
def CapAllPL (Q : H → List (ℕ × Bool) → ℕ × Bool → NodeWG R₀.signature R₀ → Prop) :
    ℕ → List (List (ℕ × Bool) × NodeWG R₀.signature R₀) → Prop
  | 0, _ => True
  | k + 1, nodes =>
      CapStepP segs e0 addr (Q (stepCapLift segs e0 addr ent
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent nodes)) nodes)
        (capRowL segs e0 addr ent nodes)) nodes ∧
      CapAllPL Q k (elimStepW segs e0 addr ent nodes)

/-- The agreement at the cap of one step at the lifts is the property `CapAgreeEL` of the state at the cap, at the lift
and the row of the node the step produces. -/
theorem agreeStepL_iff_capStepP (rd : ℕ × Bool → List Bool) (lam : List (ℕ × Bool) → H)
    (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) :
    AgreeStepL outP P mr Adm pl segs e0 addr ent cl rd lam nodes ↔
      CapStepP segs e0 addr (CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd
        (stepCapLift segs e0 addr ent lam nodes) (capRowL segs e0 addr ent nodes)) nodes := by
  unfold AgreeStepL CapStepP stepCapLift capRowL
  cases h1 : fuseSplit nodes with
  | some v => obtain ⟨p, x, y, r⟩ := v; simp only
  | none =>
      cases h2 : capSplit nodes with
      | none => simp only
      | some v => obtain ⟨p, x, r⟩ := v; simp only

/-- The read entries at the cap of one step at the lifts are the property `CapLiveL` of the state at the cap, at the
lift and the row of the node the step produces. -/
theorem liveStepL_iff_capStepP (lam : List (ℕ × Bool) → H) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)) :
    LiveStepL outP P mr Adm pl segs e0 addr ent Cr lam nodes ↔
      CapStepP segs e0 addr (CapLiveL P mr outP Adm pl segs addr ent Cr (stepCapLift segs e0 addr ent lam nodes)
        (capRowL segs e0 addr ent nodes)) nodes := by
  unfold LiveStepL CapStepP stepCapLift capRowL
  cases h1 : fuseSplit nodes with
  | some v => obtain ⟨p, x, y, r⟩ := v; simp only
  | none =>
      cases h2 : capSplit nodes with
      | none => simp only
      | some v => obtain ⟨p, x, r⟩ := v; simp only

/-- **The agreement at the caps at the lifts is the property `CapAgreeEL` of the states at the caps.** -/
theorem agreeAllL_iff_capAllPL (rd : ℕ × Bool → List Bool) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)),
      AgreeAllL T outP X ws P mr Adm pl segs e0 addr ent cl rd k nodes ↔
        CapAllPL T X ws segs e0 addr ent (CapAgreeEL outP P mr Adm pl segs e0 addr ent cl rd) k nodes
  | 0, _ => Iff.rfl
  | k + 1, nodes => and_congr (agreeStepL_iff_capStepP outP P mr Adm pl segs e0 addr ent cl rd _ nodes)
      (agreeAllL_iff_capAllPL rd k _)

/-- **The read entries at the caps at the lifts are the property `CapLiveL` of the states at the caps.** -/
theorem liveAllL_iff_capAllPL :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG R₀.signature R₀)),
      LiveAllL T outP X ws P mr Adm pl segs e0 addr ent Cr k nodes ↔
        CapAllPL T X ws segs e0 addr ent (CapLiveL P mr outP Adm pl segs addr ent Cr) k nodes
  | 0, _ => Iff.rfl
  | k + 1, nodes => and_congr (liveStepL_iff_capStepP outP P mr Adm pl segs e0 addr ent Cr _ nodes)
      (liveAllL_iff_capAllPL k _)

end Bridge

end SymPlGH.Record.Direct
