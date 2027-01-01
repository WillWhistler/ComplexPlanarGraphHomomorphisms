module

public import SymPlGH.Paper.Section14PlusCrossOwnChild
public import SymPlGH.Paper.Section14PlusDiscNodeStepKinds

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


local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "𝐈" => Record.CrossEntryAt Cat K r leg cands T
local notation "𝐄" => Record.wrapEs' Cat K r leg cands
local notation "𝐋" => CrossEntryPartsLift Cat K r T
local notation "𝐍" => Record.partsAt' Cat leg cands K r

section
variable {Cat K r T} {Δ : Disc Letter 𝐀} {es : List GeomEntry} {l : H}
  {na nb : NodeParts P} {ca cb : List GeomEntry × List GeomEntry}

private theorem crossEntry_pair {L Y R : Word} {a : 𝐀}
    (hd : Record.CrossEntryLift Cat K r T (Δ.term 𝐊) es l) :
    Record.CrossEntryLift Cat K r T ((Disc.pairing Δ L Y R a).term 𝐊) (prefE [Step.compL] es) l := by
  intro e he hn
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  exact hd u hu hn

private theorem crossEntry_bend {X Z : Word} {a : Term Letter 𝐀}
    (hd : Record.CrossEntryLift Cat K r T (Δ.term 𝐊) es l) :
    Record.CrossEntryLift Cat K r T ((Disc.local Z (some a) (.leg X (.disc Δ .nil))).term 𝐊)
      (prefE [Step.compR, Step.tens_r, Step.tens_l] es) l := by
  intro e he hn
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  exact hd.disc ([Step.tens_l] ++ u.1, u.2) (List.mem_map_of_mem hu) hn

private theorem crossEntry_comp (na : NodeParts P) (hb : 𝐋 nb cb l) :
    𝐋 (compParts Cat r.program na nb)
      (prefE [Step.compR] cb.2, prefE [Step.tens_l] (prefE [Step.compR] cb.2)) l := by
  unfold compParts
  rcases ha : na.port with _ | t <;> rcases hbb : nb.body with _ | b
  any_goals (simp [CrossEntryPartsLift]; done)
  dsimp only
  split_ifs
  · apply CrossEntryPartsLift.discParts
    intro c hc hn
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    exact hb.2 b hbb u hu hn
  · simp [CrossEntryPartsLift]

open Classical in
private theorem crossEntry_regroup (U : Option (List Item)) (ha : 𝐋 na ca l) (hb : 𝐋 nb cb l) :
    let cs := match na.disc, nb.port, U with
      | some Δ, some t, some u => if t.atoms = 0 ∧ GapsOK Cat r.program Δ u then ca.1 else prefE [Step.compR] cb.2
      | _, _, _ => prefE [Step.compR] cb.2
    𝐋 (regroupParts Cat r.program na nb U) (cs, prefE [Step.tens_l] cs) l := by
  unfold regroupParts
  rcases hd : na.disc with _ | d <;> rcases ht : nb.port with _ | t <;> rcases U with _ | u <;> dsimp only
  all_goals try exact crossEntry_comp na hb
  split_ifs
  · exact CrossEntryPartsLift.discParts (ha.1 d hd)
  · exact crossEntry_comp na hb

end

variable {i o : ℕ}

/-- The original cup and the single row contributed by a cup node have the same right lift. -/
theorem Record.CrossEntryAt.cup {p : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.cup p)) : Record.CrossEntryAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨c,hc,-⟩ := hw
  have hx : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc
  have hc' : CExpr.cup (Cat.flatAddr r.program p, false) = c := Option.some.inj hc
  rw [hx, ← hc'] at hp
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts]
  have hcup : Record.CrossEntryLift Cat K r T ((Disc.bend (Cat.flatW (r.program.word p))).term 𝐊)
      [([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o)] l := by
    intro e he _
    obtain rfl := List.mem_singleton.mp he
    simp only [bandKeyStart_ownKey, tLift_nil]
    exact bandTLift.zero hp
  constructor
  · intro d he
    obtain rfl := Option.some.inj he
    exact hcup
  · intro b he
    obtain rfl := Option.some.inj he
    exact hcup.disc

/-- A scalar node reads the same rows as its child at the same right lift. -/
theorem Record.CrossEntryAt.scalar {s a : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.scalar s a))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.CrossEntryAt Cat K r leg cands T j u) :
    Record.CrossEntryAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,haL⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .scalar ih hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [wireLift] at haL
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha]
  exact haL

/-- A closure keeps the rows of its child under the left arm of a composite. -/
theorem Record.CrossEntryAt.close {a n p : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.close a n p))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.CrossEntryAt Cat K r leg cands T j u) :
    Record.CrossEntryAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,hd,-⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .close ih hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [bandLift_compL] at hd
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha]
  generalize (r.exprLegs K a).bind (fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = cd
  generalize (Record.partsAt' Cat leg cands K r a).disc = da at hd
  rcases cd with _ | cd <;> rcases da with _ | da <;> dsimp only
  all_goals first | exact CrossEntryPartsLift.discParts (crossEntry_pair (hd _ rfl)) | simp


/-- At a bend the right child has an empty identity on its right in the body. -/
theorem Record.CrossEntryAt.bend {a n : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.bend a n))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → 𝐈 j u) : 𝐈 i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,hd,-⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .bend ih hp
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨-, c, hc, hx⟩ := Record.xAt_bend hw he
  rw [hx] at hd
  simp only [wireLift] at hd
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha, hc]
  generalize (𝐍 a).disc = da at hd
  rcases da with _ | da <;> dsimp only
  · simp
  · exact CrossEntryPartsLift.discParts (crossEntry_bend (hd _ rfl))

/-- Application takes the entries of the body of the map in the second factor. -/
theorem Record.CrossEntryAt.apply {a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.apply b a))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → 𝐈 j u) : 𝐈 i o := by
  intro iT vbT l hp
  obtain ⟨hb,-,hB⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .applyR ih hp
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [bandLift_compR] at hB
  change 𝐋 (𝐍 i) (𝐄 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left hb, dite_eq_left hb]
  exact crossEntry_comp _ hB

/-- Composition can also keep the first disc when the second factor regroups its front. -/
theorem Record.CrossEntryAt.mcomp {a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.mcomp a b))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → 𝐈 j u) : 𝐈 i o := by
  intro iT vbT l hp
  obtain ⟨ha,-,hA⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .mcompL ih hp
  obtain ⟨hb,-,hB⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .mcompR ih hp
  obtain ⟨hi,he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [bandLift_compL] at hA
  rw [bandLift_compR] at hB
  change 𝐋 (𝐍 i) (𝐄 i o) l
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he']
  simp only [nodePartsWith, nodeParts, Record.envParts', ite_eq_left ha, dite_eq_left ha, ite_eq_left hb, dite_eq_left hb]
  exact crossEntry_regroup ((r.exprLegs K b).map Prod.snd) hA hB

theorem Record.CrossEntryAt.empty
    (he : Record.wrapEs' Cat K r leg cands i o = ([], [])) :
    Record.CrossEntryAt Cat K r leg cands T i o := by
  intro iT vbT l hp
  rw [he]
  simp [Record.CrossEntryLift]

/-- These node constructors introduce no rows in either the disc or the body list. -/
def crossEntryRowless : ENode → Prop
  | .fixed _ _ _ | .fixedMap _ _ _ | .transport _ _ _ | .ident _ => True
  | _ => False

theorem Record.CrossEntryAt.rowless {E : ENode} (he : r.exprs[i]? = some E)
    (h : crossEntryRowless E) : Record.CrossEntryAt Cat K r leg cands T i o := by
  apply Record.CrossEntryAt.empty
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.wrapEs', dite_eq_left hi, he']
  cases E <;> first | rfl | exact False.elim h

theorem Record.CrossEntryAt.of_ge (hi : r.exprs.length ≤ i) :
    Record.CrossEntryAt Cat K r leg cands T i o := by
  apply Record.CrossEntryAt.empty
  rw [Record.wrapEs', dite_eq_right (Nat.not_lt.mpr hi)]

end SymPlGH.Paper.Section14Record
