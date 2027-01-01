module

public import SymPlGH.Paper.Section14PlusCrossOwnIH
public import SymPlGH.Paper.Section14PlusDetachedNodeShapes
public import SymPlGH.Paper.Section14PlusDiscGeomSeamNodes

/-! # The lifts of crossing entries at a detached node -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐄" => Record.wrapEs' Cat K r leg cands
local notation "𝐃" => Record.DetCrossLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

set_option maxHeartbeats 1000000 in
/-- The tree starts after the inclusion, the colour identity, and the first
equality tensor. Both right identities at its positions act trivially. -/
theorem Record.crossLift_detached_disc
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (htree : ∀ s j oT G, Record.DetTreeLift Cat K r leg T i s t j oT G)
    {iT vbT : ℕ} {lT : H} (hT : PosAtL 𝐎 1 𝐓 (Record.xAt Cat K r i) o iT vbT lT)
    (Δ : Disc Letter 𝐀) (hΔ : (𝐍 i).disc = some Δ) :
    𝐃 (Δ.term 𝐊) (𝐄 i o).1 lT := by
  obtain ⟨m, l, incl, one, tm, two, jt, hsrc, _, hI, hO, htm, _, hx⟩ := Record.xAt_detached hw he
  obtain ⟨incl', one', two', dt, jd, _, _, hdt, _, rfl⟩ := Record.detached_discEq he hsrc hΔ
  have hoff : o + leafCount incl + 1 + leafCount one = o + (Cat.wl m).length + 10 := by
    obtain ⟨_, rfl⟩ := detWrapOcc_eq hI
    obtain ⟨_, rfl⟩ := detWrapOcc_eq hO
    simp only [PlusCatalogue.wrapOcc, leafCount, leafCount_readsAt_rleg, List.length_cons, List.length_nil]
    omega
  rw [hx] at hT
  unfold detachedE at hT
  have hTt := hT.compR.compL.tens_r.tens_l.compR
  have hoB : 𝐎 (.identity (Cat.colourPort r.program (Cat.side m) false)) = 1 :=
    outPC_colW hσc (by rw [(identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).2]; exact colW_single _ _)
  rw [hoB, show permLift (1 : H) lT = lT by simp [permLift]] at hTt
  have ht := (htree (Cat.side m) 2 (o + leafCount incl + 1 + leafCount one)
    (Record.gapPlan Cat K r) tm jt dt jd htm hdt _ _ lT hTt).2
  rw [hoff] at ht
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.wrapEs', dite_eq_left hi, he']
  simp only [hsrc]
  intro e he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  have h₀ : 𝐨 (.ident []) = 1 := (ins_id_empty Cat r.program T).2
  change bandTLift Cat K r T (bandKeyStart Cat K r u.2.2).1 (bandKeyStart Cat K r u.2.2).2
    (tLift 𝐨 (dt.term 𝐊) u.1 (permLift (𝐨 (.ident [])) lT))
  rw [h₀, permLift, inv_one, one_mul]
  exact ht u hu

/-- The outer construction of a detached node is the singleton body of its
disc, so its entries have the same lifts as the entries of the disc. -/
theorem Record.crossLift_detached_of
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (htree : ∀ s j oT G, Record.DetTreeLift Cat K r leg T i s t j oT G) :
    Record.CrossLiftAt Cat K r leg cands T i o := by
  intro iT vbT lT hT
  have hdisc := Record.crossLift_detached_disc Cat K r leg cands T hσc hw he htree hT
  refine ⟨hdisc, ?_⟩
  intro b hb
  obtain ⟨m, _, _, _, _, _, _, hsrc, _⟩ := Record.xAt_detached hw he
  have hdb : ∃ Δ, (𝐍 i).disc = some Δ ∧ b = .disc Δ .nil := by
    rw [Record.partsAt'_detached Cat K r leg cands he, hsrc] at hb ⊢
    dsimp only at hb ⊢
    cases hdx : detachedDisc Cat r.program leg i m t (Record.gapPlan Cat K r) with
    | none => rw [hdx] at hb; cases hb
    | some Δ =>
      rw [hdx] at hb
      exact ⟨Δ, rfl, (Option.some.inj hb).symm⟩
  obtain ⟨Δ,hΔ,rfl⟩ := hdb
  have hbE : (𝐄 i o).2 = prefE [Step.tens_l] (𝐄 i o).1 := by
    obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
    rw [Record.wrapEs', dite_eq_left hi, he']
    simp only [hsrc]
  rw [hbE]
  intro e he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  have h₀ : 𝐨 (.ident []) = 1 := (ins_id_empty Cat r.program T).2
  change bandTLift Cat K r T (bandKeyStart Cat K r u.2.2).1 (bandKeyStart Cat K r u.2.2).2
    (tLift 𝐨 (Δ.term 𝐊) u.1 (permLift (𝐨 (.ident [])) lT))
  rw [h₀, permLift, inv_one, one_mul]
  exact hdisc Δ hΔ u hu


end SymPlGH.Paper.Section14Record
