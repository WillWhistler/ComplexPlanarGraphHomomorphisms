module

public import SymPlGH.Paper.Section14PlusWrapOwnChild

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
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

set_option maxHeartbeats 1500000

variable {i o : ℕ}

/-- The original cup and the single row contributed by a cup node have the same right lift. -/
theorem Record.BandLiftAt.cup {p : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.cup p)) : Record.BandLiftAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨c,hc,-⟩ := hw
  have hx : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc
  have hc' : CExpr.cup (Cat.flatAddr r.program p, false) = c := Option.some.inj hc
  rw [hx, ← hc'] at hp
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts]
  exact BandPartsLift.discParts (BandRowLift.cup (bandTLift.zero hp))

/-- A scalar node reads the same rows as its child at the same right lift. -/
theorem Record.BandLiftAt.scalar {s a : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.scalar s a))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.BandLiftAt Cat K r leg cands T j u) :
    Record.BandLiftAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,haL⟩ := Record.BandLiftAt.child Cat K r leg cands T hw he .scalar ih hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [wireLift] at haL
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha]
  exact haL

/-- A closure keeps the rows of its child under the left arm of a composite. -/
theorem Record.BandLiftAt.close {a n p : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.close a n p))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.BandLiftAt Cat K r leg cands T j u) :
    Record.BandLiftAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,hd,-⟩ := Record.BandLiftAt.child Cat K r leg cands T hw he .close ih hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [bandLift_compL] at hd
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.bandRows, dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha]
  generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = cd
  generalize (Record.partsAt' Cat leg cands K r a).disc = da at hd
  rcases cd with _ | cd <;> rcases da with _ | da <;> dsimp only
  all_goals first | exact BandPartsLift.discParts (BandRowLift.close (hd _ rfl)) | simp

theorem Record.BandLiftAt.empty
    (he : Record.bandRows Cat K r leg cands i o = ([], [])) :
    Record.BandLiftAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  rw [he]
  exact BandPartsLift.empty _

/-- These node constructors introduce no rows in either the disc or the body list. -/
def bandRowless : ENode → Prop
  | .fixed _ _ _ | .fixedMap _ _ _ | .transport _ _ _ | .detached _ _ | .bend _ _ | .ident _ => True
  | _ => False

theorem Record.BandLiftAt.rowless {E : ENode} (he : r.exprs[i]? = some E)
    (h : bandRowless E) : Record.BandLiftAt Cat K r leg cands T i o := by
  apply Record.BandLiftAt.empty
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.bandRows, dite_eq_left hi, he']
  cases E <;> first | rfl | exact False.elim h

theorem Record.BandLiftAt.of_ge (hi : r.exprs.length ≤ i) :
    Record.BandLiftAt Cat K r leg cands T i o := by
  apply Record.BandLiftAt.empty
  rw [Record.bandRows, dite_eq_right (Nat.not_lt.mpr hi)]

end SymPlGH.Paper.Section14Record
