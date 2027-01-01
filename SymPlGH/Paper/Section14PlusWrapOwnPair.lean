module

public import SymPlGH.Paper.Section14PlusWrapOwnLift
public import SymPlGH.Paper.Section14PlusDiscEntLoc
public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-! # Right lifts at the two parts of a juxtaposition or a tensor of maps -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {F : ℕ → ℕ → H → Prop} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))

theorem bandRow_tLift_right {A W : Type} {K : Kinds W A} {out : Term W A → H} :
    ∀ (b B : Body W A) (q : List Step) (l : H),
      tLift out ((b.append B).term K) (tensRs b.items.length ++ q) l = tLift out (B.term K) q l
  | .nil, _, _, _ => by simp only [Body.append, Body.items, List.length_nil, tensRs, List.nil_append]
  | .leg _ r, b, q, l => by
    simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, Body.term, tLift]
    exact bandRow_tLift_right r b q l
  | .disc _ r, b, q, l => by
    simp only [Body.append, Body.items, List.length_cons, tensRs, List.cons_append, Body.term, tLift]
    exact bandRow_tLift_right r b q l

/-- In a pair of discs, only the first disc sees the permutation of its neighbour. -/
theorem BandRowLift.pair {da db : Disc Letter 𝐀} {ca cb : List CupRow}
    (ha : BandRowLift Cat ws T F (da.term 𝐊) ca (permLift (𝐨 (db.term 𝐊)) l))
    (hb : BandRowLift Cat ws T F (db.term 𝐊) cb l) :
    BandRowLift Cat ws T F
      ((Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).term 𝐊)
      (cupPrefR [Step.tens_l] ca ++ cupPrefR [Step.tens_r, Step.tens_l] cb) l := by
  have he : 𝐨 (.ident []) = 1 := (ins_id_empty Cat ws T).2
  have ho : 𝐨 (.tensor (db.term 𝐊) (.ident [])) = 𝐨 (db.term 𝐊) := by
    rw [show 𝐨 (.tensor (db.term 𝐊) (.ident [])) = 𝐨 (.ident []) * 𝐨 (db.term 𝐊) from outPC_tensor _ _,
      he, one_mul]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    simp only [Disc.term, Body.term, List.cons_append, List.nil_append, tLift, ho]
    exact ha u hu
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    simp only [Disc.term, Body.term, List.cons_append, List.nil_append, tLift, he, permLift, inv_one, one_mul]
    exact hb u hu

/-- The cups in the first body retain their paths and see the new suffix. The
second body's paths are prefixed by one right step for each item of the first. -/
theorem BandRowLift.append {ba bb : Body Letter 𝐀} {ca cb : List CupRow}
    (hcs : ∀ c ∈ ca, ∃ S, BCupB ba c.1 S)
    (ha : BandRowLift Cat ws T F (ba.term 𝐊) ca (permLift (𝐨 (bb.term 𝐊)) l))
    (hb : BandRowLift Cat ws T F (bb.term 𝐊) cb l) :
    BandRowLift Cat ws T F ((ba.append bb).term 𝐊)
      (ca ++ cupPrefR (tensRs ba.items.length) cb) l := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨S,hS⟩ := hcs c hc
    rw [tLift_append (out := 𝐨) (K := 𝐊) (ins_id_empty Cat ws T).2 (fun _ _ => outPC_tensor _ _)
      ba bb c.1 ((𝐊).cup S) l hS.sub]
    exact ha c hc
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    rw [bandRow_tLift_right]
    exact hb u hu

variable {K : RecordKit} {r : Record} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

local notation "𝐊ʳ" => plusKinds Cat r.program
local notation "𝐎" => outPC T P.X (Cat.plusProgram r.program)

variable (T) in
/-- The right sibling shifts the left child's lift equally in the two syntaxes. -/
theorem Record.bandRightOut (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    {i o : ℕ} (hi : i < r.exprs.length) (hw : WrapNodeAt Cat K r i o) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (Δ.term 𝐊ʳ))) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (b.term 𝐊ʳ))) := by
  obtain ⟨c,hc,-⟩ := hw
  exact ⟨fun Δ hΔ => congrArg (wordPerm T.σ) (Record.nodeLetters_disc HD hnc hrot hS hi hc hΔ).2.1,
    fun b hb => congrArg (wordPerm T.σ) (Record.nodeLetters_body HD hnc hrot hS hi hc hb).2.1⟩


end SymPlGH.Paper.Section14Record
